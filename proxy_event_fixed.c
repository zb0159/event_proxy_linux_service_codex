/*
 * proxy_event.c - small HTTP/HTTPS CONNECT forward proxy using libevent.
 *
 * Build (Linux):
 *   cc -std=c11 -Wall -Wextra -Wpedantic -O2 proxy_event.c \
 *      -o proxy_event $(pkg-config --cflags --libs libevent)
 *
 * Usage:
 *   ./proxy_event -l 26356
 *   ./proxy_event -l 26356 -E -D
 *   ./proxy_event -l 26356 -d
 *
 * -D: XOR-decode client->proxy bytes (XOR key 0x01).
 * -E: XOR-encode proxy->client bytes (XOR key 0x01).
 *
 * The XOR options are a simple byte transform, NOT encryption or security.
 * This proxy has no authentication; bind it only to a trusted interface/network.
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <event2/buffer.h>
#include <event2/bufferevent.h>
#include <event2/event.h>
#include <event2/listener.h>
#include <event2/util.h>
#include <netdb.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#define DEFAULT_PORT 26356
#define MAX_HEADER_SIZE (64U * 1024U)
#define HIGH_WATERMARK (512U * 1024U)
#define LOW_WATERMARK  (128U * 1024U)
#define LOG_FILE "./log.log"

struct proxy_conn {
    struct bufferevent *client;
    struct bufferevent *upstream;
    bool request_parsed;
    bool is_connect;
    bool upstream_connected;
    size_t decoded_pending; /* bytes already XOR-decoded in client input */
};

static int decode_client = 0;
static int encode_server = 0;

static void log_msg(const char *fmt, ...)
{
    FILE *fp = fopen(LOG_FILE, "a");
    if (fp != NULL) {
        va_list ap;
        va_start(ap, fmt);
        vfprintf(fp, fmt, ap);
        va_end(ap);
        fputc('\n', fp);
        fclose(fp);
    }
}

static void xor_bytes(unsigned char *data, size_t len)
{
    size_t i;
    for (i = 0; i < len; ++i)
        data[i] ^= 0x01U;
}

static void free_conn(struct proxy_conn *c)
{
    if (c == NULL)
        return;

    /*
     * Freeing either bufferevent closes its socket because
     * BEV_OPT_CLOSE_ON_FREE is used. Clear pointers first to avoid
     * accidental reuse from callbacks.
     */
    if (c->client != NULL) {
        struct bufferevent *bev = c->client;
        c->client = NULL;
        bufferevent_free(bev);
    }
    if (c->upstream != NULL) {
        struct bufferevent *bev = c->upstream;
        c->upstream = NULL;
        bufferevent_free(bev);
    }
    free(c);
}

static void client_read_cb(struct bufferevent *bev, void *arg);
static void upstream_read_cb(struct bufferevent *bev, void *arg);
static void client_event_cb(struct bufferevent *bev, short events, void *arg);
static void upstream_event_cb(struct bufferevent *bev, short events, void *arg);

static int find_header_end(const unsigned char *data, size_t len, size_t *end)
{
    size_t i;
    if (len < 4)
        return 0;

    for (i = 0; i + 3 < len; ++i) {
        if (data[i] == '\r' && data[i + 1] == '\n' &&
            data[i + 2] == '\r' && data[i + 3] == '\n') {
            *end = i + 4;
            return 1;
        }
    }
    return 0;
}

static int parse_authority(const char *authority, char *host, size_t host_cap,
                           int *port, int default_port)
{
    const char *port_text = NULL;
    size_t host_len;
    char *endptr;
    long parsed_port;

    if (authority == NULL || *authority == '\0' ||
        host == NULL || host_cap == 0 || port == NULL)
        return -1;

    if (authority[0] == '[') {
        const char *close = strchr(authority, ']');
        if (close == NULL)
            return -1;
        host_len = (size_t)(close - authority - 1);
        if (close[1] == ':')
            port_text = close + 2;
        else if (close[1] == '\0')
            port_text = NULL;
        else
            return -1;
        if (host_len == 0 || host_len >= host_cap)
            return -1;
        memcpy(host, authority + 1, host_len);
    } else {
        const char *colon = strrchr(authority, ':');
        if (colon != NULL && strchr(authority, ':') == colon) {
            host_len = (size_t)(colon - authority);
            port_text = colon + 1;
        } else {
            host_len = strlen(authority);
        }
        if (host_len == 0 || host_len >= host_cap)
            return -1;
        memcpy(host, authority, host_len);
    }
    host[host_len] = '\0';

    *port = default_port;
    if (port_text != NULL) {
        if (*port_text == '\0')
            return -1;
        errno = 0;
        parsed_port = strtol(port_text, &endptr, 10);
        if (errno != 0 || *endptr != '\0' ||
            parsed_port < 1 || parsed_port > 65535)
            return -1;
        *port = (int)parsed_port;
    }
    return 0;
}

static int extract_target(const char *header, size_t header_len,
                          char *host, size_t host_cap, int *port,
                          bool *is_connect)
{
    char *copy, *line_end, *saveptr = NULL, *line;
    char method[32], target[4096], version[32];
    int default_port = 80;
    int found_host = 0;

    if (header_len == 0 || header_len > MAX_HEADER_SIZE)
        return -1;

    copy = malloc(header_len + 1);
    if (copy == NULL)
        return -1;
    memcpy(copy, header, header_len);
    copy[header_len] = '\0';

    line_end = strstr(copy, "\r\n");
    if (line_end == NULL) {
        free(copy);
        return -1;
    }
    *line_end = '\0';

    if (sscanf(copy, "%31s %4095s %31s", method, target, version) != 3) {
        free(copy);
        return -1;
    }

    *is_connect = (strcasecmp(method, "CONNECT") == 0);
    if (*is_connect) {
        if (parse_authority(target, host, host_cap, port, 443) != 0) {
            free(copy);
            return -1;
        }
        free(copy);
        return 0;
    }

    /* Absolute-form request target: http://host[:port]/path */
    if (strncasecmp(target, "http://", 7) == 0) {
        const char *authority = target + 7;
        const char *path = strpbrk(authority, "/?#");
        size_t authority_len = path ? (size_t)(path - authority) : strlen(authority);
        char authority_copy[4096];

        if (authority_len == 0 || authority_len >= sizeof(authority_copy)) {
            free(copy);
            return -1;
        }
        memcpy(authority_copy, authority, authority_len);
        authority_copy[authority_len] = '\0';
        if (parse_authority(authority_copy, host, host_cap, port, 80) != 0) {
            free(copy);
            return -1;
        }
        free(copy);
        return 0;
    }

    /* Origin-form requests use the Host header. */
    *port = default_port;
    line = strtok_r(line_end + 2, "\r\n", &saveptr);
    while (line != NULL) {
        if (strncasecmp(line, "Host:", 5) == 0) {
            const char *value = line + 5;
            while (*value == ' ' || *value == '\t')
                ++value;
            if (parse_authority(value, host, host_cap, port, 80) != 0) {
                free(copy);
                return -1;
            }
            found_host = 1;
            break;
        }
        line = strtok_r(NULL, "\r\n", &saveptr);
    }

    free(copy);
    return found_host ? 0 : -1;
}

/* Convert an absolute http:// URL in the request line to origin-form. */
static int rewrite_absolute_uri(unsigned char *header, size_t header_len)
{
    char *copy, *line_end, *first_space, *second_space;
    char *target, *path, *authority_end;
    size_t prefix_len, suffix_len, path_len, new_len;
    unsigned char *rewritten;

    copy = malloc(header_len + 1);
    if (copy == NULL)
        return -1;
    memcpy(copy, header, header_len);
    copy[header_len] = '\0';

    line_end = strstr(copy, "\r\n");
    if (line_end == NULL) {
        free(copy);
        return -1;
    }
    first_space = strchr(copy, ' ');
    if (first_space == NULL || first_space >= line_end) {
        free(copy);
        return -1;
    }
    second_space = strchr(first_space + 1, ' ');
    if (second_space == NULL || second_space >= line_end) {
        free(copy);
        return -1;
    }

    target = first_space + 1;
    if ((size_t)(second_space - target) < 7 ||
        strncasecmp(target, "http://", 7) != 0) {
        free(copy);
        return 0; /* Already origin-form or another supported form. */
    }

    authority_end = strpbrk(target + 7, "/?#");
    if (authority_end == NULL) {
        path = "/";
        path_len = 1;
    } else if (*authority_end == '/') {
        path = authority_end;
        path_len = (size_t)(second_space - authority_end);
    } else {
        /* A query or fragment without a path must be prefixed by '/'. */
        path = authority_end;
        path_len = (size_t)(second_space - authority_end) + 1;
    }

    prefix_len = (size_t)(target - copy);
    suffix_len = header_len - (size_t)(second_space - copy);
    new_len = prefix_len + path_len + suffix_len;
    rewritten = malloc(new_len);
    if (rewritten == NULL) {
        free(copy);
        return -1;
    }

    memcpy(rewritten, header, prefix_len);
    if (authority_end == NULL) {
        rewritten[prefix_len] = '/';
    } else if (*authority_end == '/') {
        memcpy(rewritten + prefix_len, path, path_len);
    } else {
        rewritten[prefix_len] = '/';
        memcpy(rewritten + prefix_len + 1, path, path_len - 1);
    }
    memcpy(rewritten + prefix_len + path_len,
           header + (size_t)(second_space - copy), suffix_len);

    /* Caller allocates two spare bytes, allowing a missing '/' before '?'. */
    memcpy(header, rewritten, new_len);
    if (new_len < header_len)
        memset(header + new_len, 0, header_len - new_len);

    free(rewritten);
    free(copy);
    return (int)new_len;
}

static void pause_read_if_needed(struct proxy_conn *c)
{
    if (c->client == NULL || c->upstream == NULL)
        return;

    if (evbuffer_get_length(bufferevent_get_output(c->upstream)) >= HIGH_WATERMARK)
        bufferevent_disable(c->client, EV_READ);
    if (evbuffer_get_length(bufferevent_get_output(c->client)) >= HIGH_WATERMARK)
        bufferevent_disable(c->upstream, EV_READ);
}

static void resume_reads(struct proxy_conn *c)
{
    if (c->client == NULL || c->upstream == NULL)
        return;

    if (evbuffer_get_length(bufferevent_get_output(c->upstream)) <= LOW_WATERMARK)
        bufferevent_enable(c->client, EV_READ);
    if (evbuffer_get_length(bufferevent_get_output(c->client)) <= LOW_WATERMARK)
        bufferevent_enable(c->upstream, EV_READ);
}

static void client_write_cb(struct bufferevent *bev, void *arg)
{
    struct proxy_conn *c = arg;
    (void)bev;
    resume_reads(c);
}

static void upstream_write_cb(struct bufferevent *bev, void *arg)
{
    struct proxy_conn *c = arg;
    (void)bev;
    resume_reads(c);
}

static void upstream_read_cb(struct bufferevent *bev, void *arg)
{
    struct proxy_conn *c = arg;
    struct evbuffer *src = bufferevent_get_input(bev);
    struct evbuffer *dst;
    size_t n = evbuffer_get_length(src);

    if (c->client == NULL)
        return;
    dst = bufferevent_get_output(c->client);

    if (encode_server && n > 0) {
        unsigned char *p = evbuffer_pullup(src, -1);
        if (p == NULL) {
            free_conn(c);
            return;
        }
        xor_bytes(p, n);
    }

    if (evbuffer_add_buffer(dst, src) != 0) {
        free_conn(c);
        return;
    }
    pause_read_if_needed(c);
}

static void client_read_cb(struct bufferevent *bev, void *arg)
{
    struct proxy_conn *c = arg;
    struct evbuffer *src = bufferevent_get_input(bev);
    size_t n = evbuffer_get_length(src);

    if (n == 0 || c->upstream == NULL)
        return;

    if (decode_client) {
        unsigned char *p;
        if (c->decoded_pending > n)
            c->decoded_pending = 0;
        if (n > c->decoded_pending) {
            p = evbuffer_pullup(src, -1);
            if (p == NULL) {
                free_conn(c);
                return;
            }
            xor_bytes(p + c->decoded_pending, n - c->decoded_pending);
            c->decoded_pending = n;
        }
    }

    if (!c->request_parsed) {
        unsigned char *data;
        size_t header_end = 0;
        char host[1024];
        int port = 0;
        bool is_connect = false;
        struct evbuffer *out;

        if (n > MAX_HEADER_SIZE) {
            log_msg("HTTP header exceeds %u bytes", (unsigned)MAX_HEADER_SIZE);
            free_conn(c);
            return;
        }

        data = evbuffer_pullup(src, -1);
        if (data == NULL) {
            free_conn(c);
            return;
        }
        if (!find_header_end(data, n, &header_end))
            return; /* Wait for the rest of the HTTP header. */

        if (extract_target((const char *)data, header_end,
                           host, sizeof(host), &port, &is_connect) != 0) {
            log_msg("Invalid or unsupported HTTP request header");
            free_conn(c);
            return;
        }

        c->is_connect = is_connect;
        c->request_parsed = true;
        log_msg("CONNECT TO [%s:%d]", host, port);

        if (bufferevent_socket_connect_hostname(c->upstream, NULL,
                                                AF_UNSPEC, host, port) < 0) {
            log_msg("Could not start upstream connection to %s:%d", host, port);
            free_conn(c);
            return;
        }

        /*
         * Keep the complete request (including any body already received)
         * in the client input buffer until the upstream connection succeeds.
         */
        out = bufferevent_get_output(c->upstream);
        (void)out;
        return;
    }

    if (c->upstream_connected) {
        /* The initial HTTP header was handled on upstream connect.
           Forward all later bytes (body, pipelining, or tunnel payload) verbatim. */
        struct evbuffer *dst = bufferevent_get_output(c->upstream);
        if (evbuffer_add_buffer(dst, src) != 0) {
            free_conn(c);
            return;
        }
        pause_read_if_needed(c);
    }
}

static void client_event_cb(struct bufferevent *bev, short events, void *arg)
{
    struct proxy_conn *c = arg;
    (void)bev;

    if (events & BEV_EVENT_CONNECTED)
        return;

    if (events & (BEV_EVENT_EOF | BEV_EVENT_ERROR | BEV_EVENT_TIMEOUT)) {
        if (c->upstream != NULL) {
            struct evbuffer *pending = bufferevent_get_output(c->upstream);
            if (evbuffer_get_length(pending) == 0) {
                free_conn(c);
                return;
            }
            bufferevent_disable(c->client, EV_READ);
            bufferevent_disable(c->upstream, EV_READ);
            bufferevent_setcb(c->upstream, upstream_read_cb,
                              NULL, upstream_event_cb, c);
        } else {
            free_conn(c);
        }
    }
}

static void upstream_event_cb(struct bufferevent *bev, short events, void *arg)
{
    struct proxy_conn *c = arg;

    if (events & BEV_EVENT_CONNECTED) {
        struct evbuffer *pending = bufferevent_get_input(c->client);
        struct evbuffer *out = bufferevent_get_output(c->upstream);

        c->upstream_connected = true;
        if (c->is_connect) {
            static const char response[] =
                "HTTP/1.1 200 Connection Established\r\n\r\n";
            unsigned char response_copy[sizeof(response) - 1];
            memcpy(response_copy, response, sizeof(response) - 1);
            if (encode_server)
                xor_bytes(response_copy, sizeof(response_copy));
            if (evbuffer_add(bufferevent_get_output(c->client),
                             response_copy, sizeof(response_copy)) != 0) {
                free_conn(c);
                return;
            }
        } else {
            size_t n = evbuffer_get_length(pending);
            if (n > 0) {
                unsigned char *data = evbuffer_pullup(pending, -1);
                size_t header_end = 0;
                if (data == NULL || !find_header_end(data, n, &header_end)) {
                    free_conn(c);
                    return;
                }
                unsigned char *header = malloc(header_end + 2);
                if (header == NULL) {
                    free_conn(c);
                    return;
                }
                memcpy(header, data, header_end);
                header[header_end] = '\0';
                int rewritten_len = rewrite_absolute_uri(header, header_end);
                if (rewritten_len < 0 ||
                    evbuffer_add(out, header, (size_t)rewritten_len) != 0) {
                    free(header);
                    free_conn(c);
                    return;
                }
                free(header);
                evbuffer_drain(pending, header_end);
            }
        }

        if (evbuffer_add_buffer(out, pending) != 0) {
            free_conn(c);
            return;
        }
        c->decoded_pending = 0;

        bufferevent_setcb(c->client, client_read_cb, client_write_cb,
                          client_event_cb, c);
        bufferevent_setcb(c->upstream, upstream_read_cb, upstream_write_cb,
                          upstream_event_cb, c);
        bufferevent_enable(c->client, EV_READ | EV_WRITE);
        bufferevent_enable(c->upstream, EV_READ | EV_WRITE);
        pause_read_if_needed(c);
        return;
    }

    if (events & (BEV_EVENT_EOF | BEV_EVENT_ERROR | BEV_EVENT_TIMEOUT)) {
        if (c->client != NULL) {
            struct evbuffer *pending = bufferevent_get_output(c->client);
            if (evbuffer_get_length(pending) == 0) {
                free_conn(c);
                return;
            }
            bufferevent_disable(c->client, EV_READ);
            if (c->upstream != NULL)
                bufferevent_disable(c->upstream, EV_READ);
        } else {
            free_conn(c);
        }
    }
}

static void accept_cb(struct evconnlistener *listener, evutil_socket_t fd,
                      struct sockaddr *addr, int socklen, void *arg)
{
    struct event_base *base = arg;
    struct proxy_conn *c;
    (void)listener;
    (void)addr;
    (void)socklen;

    c = calloc(1, sizeof(*c));
    if (c == NULL) {
        evutil_closesocket(fd);
        return;
    }

    c->client = bufferevent_socket_new(base, fd,
                    BEV_OPT_CLOSE_ON_FREE | BEV_OPT_DEFER_CALLBACKS);
    c->upstream = bufferevent_socket_new(base, -1,
                    BEV_OPT_CLOSE_ON_FREE | BEV_OPT_DEFER_CALLBACKS);

    if (c->client == NULL) {
        evutil_closesocket(fd);
        free(c);
        return;
    }
    if (c->upstream == NULL) {
        free_conn(c);
        return;
    }

    bufferevent_setcb(c->client, client_read_cb, client_write_cb,
                      client_event_cb, c);
    bufferevent_setcb(c->upstream, upstream_read_cb, upstream_write_cb,
                      upstream_event_cb, c);

    bufferevent_setwatermark(c->client, EV_READ, 0, HIGH_WATERMARK);
    bufferevent_setwatermark(c->upstream, EV_READ, 0, HIGH_WATERMARK);
    bufferevent_enable(c->client, EV_READ | EV_WRITE);
    bufferevent_enable(c->upstream, EV_READ | EV_WRITE);
}

static int run_server(int port)
{
    struct event_base *base;
    struct evconnlistener *listener;
    struct sockaddr_in sin;

    base = event_base_new();
    if (base == NULL) {
        log_msg("event_base_new failed");
        return 1;
    }

    memset(&sin, 0, sizeof(sin));
    sin.sin_family = AF_INET;
    sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK); /* safer default: localhost only */
    sin.sin_port = htons((unsigned short)port);

    listener = evconnlistener_new_bind(base, accept_cb, base,
                 LEV_OPT_REUSEABLE | LEV_OPT_CLOSE_ON_FREE,
                 -1, (struct sockaddr *)&sin, sizeof(sin));
    if (listener == NULL) {
        log_msg("Could not create listener on 127.0.0.1:%d: %s",
                port, strerror(errno));
        event_base_free(base);
        return 1;
    }

    log_msg("Listening on 127.0.0.1:%d", port);
    if (event_base_dispatch(base) < 0) {
        log_msg("event_base_dispatch failed");
        evconnlistener_free(listener);
        event_base_free(base);
        return 1;
    }

    evconnlistener_free(listener);
    event_base_free(base);
    return 0;
}

static int daemonize_process(void)
{
    pid_t pid = fork();
    if (pid < 0)
        return -1;
    if (pid > 0)
        _exit(EXIT_SUCCESS);

    if (setsid() < 0)
        return -1;

    pid = fork();
    if (pid < 0)
        return -1;
    if (pid > 0)
        _exit(EXIT_SUCCESS);

    umask(027);
    /* Keep stdin/out/err attached to /dev/null. */
    {
        int fd = open("/dev/null", O_RDWR);
        if (fd >= 0) {
            (void)dup2(fd, STDIN_FILENO);
            (void)dup2(fd, STDOUT_FILENO);
            (void)dup2(fd, STDERR_FILENO);
            if (fd > STDERR_FILENO)
                close(fd);
        }
    }
    return 0;
}

static void usage(const char *program)
{
    fprintf(stderr,
        "Usage: %s [-l port] [-d] [-E] [-D]\n"
        "  -l port  Local listening port (default %d)\n"
        "  -d       Run as daemon\n"
        "  -E       XOR-encode server->client data (key 0x01)\n"
        "  -D       XOR-decode client->server data (key 0x01)\n",
        program, DEFAULT_PORT);
}

int main(int argc, char **argv)
{
    int port = DEFAULT_PORT;
    int daemon_mode = 0;
    int opt;

    signal(SIGPIPE, SIG_IGN);

    while ((opt = getopt(argc, argv, "l:dEDh:")) != -1) {
        switch (opt) {
        case 'l': {
            char *endptr;
            long value;
            errno = 0;
            value = strtol(optarg, &endptr, 10);
            if (errno != 0 || *endptr != '\0' || value < 1 || value > 65535) {
                fprintf(stderr, "Invalid port: %s\n", optarg);
                return EXIT_FAILURE;
            }
            port = (int)value;
            break;
        }
        case 'd':
            daemon_mode = 1;
            break;
        case 'E':
            encode_server = 1;
            break;
        case 'D':
            decode_client = 1;
            break;
        case 'h':
            fprintf(stderr, "-h (upstream proxy) was not implemented in the original program; "
                            "this repaired version does not support proxy chaining.\n");
            usage(argv[0]);
            return EXIT_FAILURE;
        default:
            usage(argv[0]);
            return EXIT_FAILURE;
        }
    }

    if (optind != argc) {
        usage(argv[0]);
        return EXIT_FAILURE;
    }

    if (daemon_mode && daemonize_process() != 0) {
        perror("daemonize");
        return EXIT_FAILURE;
    }

    return run_server(port) == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
