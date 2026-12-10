/*
 * Corrected version of proxy_event_server_linux.c.
 *
 * Main fixes:
 *   - Removed variable-length arrays (VLAs) that could overflow the stack.
 *   - Added bounds checks and safe HTTP header parsing.
 *   - Fixed NULL/negative return handling around evbuffer operations.
 *   - Fixed the backpressure callback being installed in the wrong direction.
 *   - Delayed the CONNECT success response until the upstream is connected.
 *   - Added connection cleanup and daemon startup error handling.
 *
 * Build example:
 *   cc -std=c99 -O2 -Wall -Wextra proxy_event_server_linux_fixed.c \
 *      -levent -o proxy_event_server_linux_fixed
 */

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "event2/buffer.h"
#include "event2/bufferevent.h"
#include "event2/event.h"
#include "event2/listener.h"
#include "event2/util.h"

#define COMMLIB_DBG_FILE "./log.log"
#define MAX_OUTPUT (512 * 1024)
#define MAX_HEADER_SIZE (64 * 1024)
#define MAX_PENDING_SIZE (1024 * 1024)
#define READ_CHUNK 16384

enum connection_state {
    CONN_READING_HEADER = 0,
    CONN_CONNECTING,
    CONN_FORWARDING
};

struct proxy_conn {
    struct event_base *base;
    struct bufferevent *client;
    struct bufferevent *upstream;
    struct evbuffer *pending;
    enum connection_state state;
    size_t header_len;
    int tunnel;
    int closing;
    int destroy_scheduled;
    int error_sent;
    int client_read_paused;
    int upstream_read_paused;
    int client_eof;
    int upstream_eof;
};

static void client_read_cb(struct bufferevent *bev, void *ctx);
static void upstream_read_cb(struct bufferevent *bev, void *ctx);
static void client_eventcb(struct bufferevent *bev, short what, void *ctx);
static void upstream_eventcb(struct bufferevent *bev, short what, void *ctx);
static void drain_client_output_cb(struct bufferevent *bev, void *ctx);
static void drain_upstream_output_cb(struct bufferevent *bev, void *ctx);
static void close_on_finished_writecb(struct bufferevent *bev, void *ctx);
static void closing_eventcb(struct bufferevent *bev, short what, void *ctx);
static void proxy_conn_destroy(struct proxy_conn *conn);

static void log_message(const char *fmt, ...)
{
    va_list ap;
    FILE *fh = fopen(COMMLIB_DBG_FILE, "a");

    if (!fh)
        return;

    va_start(ap, fmt);
    vfprintf(fh, fmt, ap);
    va_end(ap);
    fputc('\n', fh);
    fclose(fh);
}

/* The XOR transform is symmetric and intentionally applied in both directions. */
static void pass(char *msg, size_t len)
{
    size_t i;

    for (i = 0; i < len; ++i)
        msg[i] = (char)(msg[i] ^ 1);
}

static const char *find_bytes(const char *haystack, size_t haystack_len,
                              const char *needle, size_t needle_len)
{
    size_t i;

    if (needle_len == 0)
        return haystack;
    if (haystack_len < needle_len)
        return NULL;

    for (i = 0; i + needle_len <= haystack_len; ++i) {
        if (memcmp(haystack + i, needle, needle_len) == 0)
            return haystack + i;
    }
    return NULL;
}

static const char *find_crlf(const char *data, const char *end)
{
    return find_bytes(data, (size_t)(end - data), "\r\n", 2);
}

static int starts_with_case(const char *data, size_t len, const char *prefix)
{
    size_t prefix_len = strlen(prefix);

    return len >= prefix_len && strncasecmp(data, prefix, prefix_len) == 0;
}

static int get_header_end(struct evbuffer *buf, size_t *header_len)
{
    size_t len = evbuffer_get_length(buf);
    const char *data;
    const char *end;

    if (len < 4)
        return 0;

    data = (const char *)evbuffer_pullup(buf, -1);
    if (!data)
        return -1;

    end = find_bytes(data, len, "\r\n\r\n", 4);
    if (!end)
        return 0;

    *header_len = (size_t)(end - data) + 4;
    return 1;
}

static int copy_trimmed(char *dst, size_t dst_size,
                        const char *begin, const char *end)
{
    size_t len;

    while (begin < end && (*begin == ' ' || *begin == '\t'))
        ++begin;
    while (end > begin && (end[-1] == ' ' || end[-1] == '\t'))
        --end;

    len = (size_t)(end - begin);
    if (len == 0 || len >= dst_size)
        return -1;

    memcpy(dst, begin, len);
    dst[len] = '\0';
    return 0;
}

static int extract_host_port(const char *value, char *host, size_t host_size,
                             int *port, int default_port)
{
    const char *port_text = NULL;
    char *endptr = NULL;
    long parsed_port;

    if (!value || !*value || !host || host_size == 0 || !port)
        return -1;

    if (value[0] == '[') {
        const char *close = strchr(value, ']');

        if (!close)
            return -1;
        if (copy_trimmed(host, host_size, value + 1, close) != 0)
            return -1;
        if (close[1] == ':')
            port_text = close + 2;
        else if (close[1] != '\0')
            return -1;
    } else {
        const char *colon = strrchr(value, ':');

        if (colon && strchr(value, ':') == colon) {
            if (copy_trimmed(host, host_size, value, colon) != 0)
                return -1;
            port_text = colon + 1;
        } else {
            if (copy_trimmed(host, host_size, value,
                             value + strlen(value)) != 0)
                return -1;
        }
    }

    if (port_text && *port_text) {
        errno = 0;
        parsed_port = strtol(port_text, &endptr, 10);
        if (errno != 0 || endptr == port_text || *endptr != '\0' ||
            parsed_port <= 0 || parsed_port > 65535) {
            return -1;
        }
        *port = (int)parsed_port;
    } else {
        *port = default_port;
    }

    return 0;
}

/*
 * Convert an absolute request target:
 *   GET http://example.com/path HTTP/1.1
 * into:
 *   GET /path HTTP/1.1
 *
 * The returned length is the new logical length. "buf" keeps its capacity and
 * is not required to contain a trailing NUL.
 */
static size_t rewrite_header(char *buf, size_t len, size_t capacity)
{
    const char *line_end;
    const char *method_end;
    const char *url_start;
    const char *url_end;
    const char *path;
    size_t prefix_len;
    size_t suffix_len;
    size_t new_url_len;
    size_t new_len;

    if (!buf || len == 0)
        return len;

    line_end = find_crlf(buf, buf + len);
    if (!line_end)
        return len;

    method_end = memchr(buf, ' ', (size_t)(line_end - buf));
    if (!method_end)
        return len;

    url_start = method_end;
    while (url_start < line_end && *url_start == ' ')
        ++url_start;
    url_end = memchr(url_start, ' ', (size_t)(line_end - url_start));
    if (!url_end)
        return len;

    if (!starts_with_case(url_start, (size_t)(url_end - url_start), "http://"))
        return len;

    path = memchr(url_start + 7, '/', (size_t)(url_end - (url_start + 7)));
    prefix_len = (size_t)(url_start - buf);
    suffix_len = len - (size_t)(url_end - buf);
    new_url_len = path ? (size_t)(url_end - path) : 1;
    new_len = prefix_len + new_url_len + suffix_len;

    if (new_len > capacity)
        return len;

    /* Move the path before moving the suffix so the source stays intact. */
    if (path)
        memmove(buf + prefix_len, path, new_url_len);
    else
        buf[prefix_len] = '/';

    memmove(buf + prefix_len + new_url_len, url_end, suffix_len);
    return new_len;
}

static int header_lookup(const char *data, size_t header_len,
                         const char *name, char *value, size_t value_size)
{
    const char *end = data + header_len;
    const char *line;
    size_t name_len = strlen(name);

    line = find_crlf(data, end);
    if (!line)
        return -1;
    line += 2;

    while (line < end) {
        const char *line_end = find_crlf(line, end);

        if (!line_end)
            break;
        if (line_end == line)
            break;

        if ((size_t)(line_end - line) > name_len &&
            strncasecmp(line, name, name_len) == 0 &&
            line[name_len] == ':') {
            return copy_trimmed(value, value_size,
                                line + name_len + 1, line_end);
        }
        line = line_end + 2;
    }

    return -1;
}

static int connect_target_from_header(const char *data, size_t header_len,
                                      char *target, size_t target_size,
                                      int *tunnel)
{
    const char *line_end;

    line_end = find_crlf(data, data + header_len);
    if (!line_end)
        return -1;

    if ((size_t)(line_end - data) > 8 &&
        strncasecmp(data, "CONNECT ", 8) == 0) {
        const char *begin = data + 8;
        const char *end = memchr(begin, ' ', (size_t)(line_end - begin));

        if (!end)
            end = line_end;
        if (copy_trimmed(target, target_size, begin, end) != 0)
            return -1;
        *tunnel = 1;
        return 0;
    }

    if (header_lookup(data, header_len, "Host", target, target_size) == 0) {
        *tunnel = 0;
        return 0;
    }

    /* Fall back to the authority in an absolute URI. */
    {
        const char *method_end = memchr(data, ' ', (size_t)(line_end - data));
        const char *url_start;
        const char *url_end;
        const char *authority_end;

        if (!method_end)
            return -1;
        url_start = method_end;
        while (url_start < line_end && *url_start == ' ')
            ++url_start;
        url_end = memchr(url_start, ' ', (size_t)(line_end - url_start));
        if (!url_end)
            return -1;
        if (!starts_with_case(url_start, (size_t)(url_end - url_start),
                              "http://")) {
            return -1;
        }

        authority_end = memchr(url_start + 7, '/',
                               (size_t)(url_end - (url_start + 7)));
        if (!authority_end)
            authority_end = url_end;
        if (copy_trimmed(target, target_size, url_start + 7, authority_end) != 0)
            return -1;
        *tunnel = 0;
        return 0;
    }
}

static int encode_client_data(struct proxy_conn *conn,
                              const char *data, size_t len)
{
    char *copy;
    int result;

    if (!conn->client || len == 0)
        return 0;

    copy = (char *)malloc(len);
    if (!copy)
        return -1;

    memcpy(copy, data, len);
    pass(copy, len);
    result = evbuffer_add(bufferevent_get_output(conn->client), copy, len);
    free(copy);
    return result;
}

static void send_client_error(struct proxy_conn *conn, const char *status)
{
    char response[256];
    int n;

    if (!conn->client || conn->error_sent)
        return;
    conn->error_sent = 1;

    n = snprintf(response, sizeof(response),
                 "HTTP/1.1 %s\r\n"
                 "Content-Length: 0\r\n"
                 "Connection: close\r\n"
                 "\r\n",
                 status);
    if (n > 0 && (size_t)n < sizeof(response))
        (void)encode_client_data(conn, response, (size_t)n);
}

static void proxy_conn_destroy(struct proxy_conn *conn)
{
    struct bufferevent *client;
    struct bufferevent *upstream;

    if (!conn)
        return;

    conn->closing = 1;
    client = conn->client;
    upstream = conn->upstream;
    conn->client = NULL;
    conn->upstream = NULL;

    if (client) {
        bufferevent_setcb(client, NULL, NULL, NULL, NULL);
        bufferevent_free(client);
    }
    if (upstream) {
        bufferevent_setcb(upstream, NULL, NULL, NULL, NULL);
        bufferevent_free(upstream);
    }
    if (conn->pending)
        evbuffer_free(conn->pending);

    free(conn);
}

static void deferred_free_cb(evutil_socket_t fd, short what, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    (void)fd;
    (void)what;
    proxy_conn_destroy(conn);
}

static void proxy_conn_close(struct proxy_conn *conn)
{
    struct timeval zero = { 0, 0 };

    if (!conn || conn->destroy_scheduled)
        return;

    conn->closing = 1;
    conn->destroy_scheduled = 1;

    /*
     * Do not free the context from inside a libevent callback. The event loop
     * may still return through the callback that scheduled the close.
     */
    if (conn->client) {
        bufferevent_disable(conn->client, EV_READ | EV_WRITE);
        bufferevent_setcb(conn->client, NULL, NULL, NULL, NULL);
    }
    if (conn->upstream) {
        bufferevent_disable(conn->upstream, EV_READ | EV_WRITE);
        bufferevent_setcb(conn->upstream, NULL, NULL, NULL, NULL);
    }

    if (conn->base &&
        event_base_once(conn->base, -1, EV_TIMEOUT, deferred_free_cb,
                        conn, &zero) == 0) {
        return;
    }

    proxy_conn_destroy(conn);
}

static size_t output_length(struct bufferevent *bev)
{
    return bev ? evbuffer_get_length(bufferevent_get_output(bev)) : 0;
}

static void close_on_finished_writecb(struct bufferevent *bev, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    (void)bev;
    if (!conn || !conn->closing)
        return;

    if (output_length(conn->client) == 0 &&
        output_length(conn->upstream) == 0) {
        proxy_conn_close(conn);
    }
}

static void closing_eventcb(struct bufferevent *bev, short what, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    (void)bev;
    if (!conn || !conn->closing)
        return;
    if (what & (BEV_EVENT_ERROR | BEV_EVENT_TIMEOUT))
        proxy_conn_close(conn);
}

static void schedule_close(struct proxy_conn *conn)
{
    if (!conn || conn->closing)
        return;

    conn->closing = 1;

    if (conn->client) {
        bufferevent_disable(conn->client, EV_READ);
        bufferevent_setcb(conn->client, NULL, close_on_finished_writecb,
                          closing_eventcb, conn);
    }
    if (conn->upstream) {
        bufferevent_disable(conn->upstream, EV_READ);
        bufferevent_setcb(conn->upstream, NULL, close_on_finished_writecb,
                          closing_eventcb, conn);
    }

    if (output_length(conn->client) == 0 &&
        output_length(conn->upstream) == 0) {
        proxy_conn_close(conn);
    }
}

static void pause_client_read(struct proxy_conn *conn)
{
    if (!conn || conn->closing || conn->client_eof ||
        conn->client_read_paused || !conn->client || !conn->upstream) {
        return;
    }

    conn->client_read_paused = 1;
    bufferevent_disable(conn->client, EV_READ);
    bufferevent_setwatermark(conn->upstream, EV_WRITE,
                             MAX_OUTPUT / 2, MAX_OUTPUT);
    bufferevent_setcb(conn->upstream, upstream_read_cb,
                      drain_upstream_output_cb, upstream_eventcb, conn);
}

static void pause_upstream_read(struct proxy_conn *conn)
{
    if (!conn || conn->closing || conn->upstream_eof ||
        conn->upstream_read_paused || !conn->client || !conn->upstream) {
        return;
    }

    conn->upstream_read_paused = 1;
    bufferevent_disable(conn->upstream, EV_READ);
    bufferevent_setwatermark(conn->client, EV_WRITE,
                             MAX_OUTPUT / 2, MAX_OUTPUT);
    bufferevent_setcb(conn->client, client_read_cb,
                      drain_client_output_cb, client_eventcb, conn);
}

static void drain_upstream_output_cb(struct bufferevent *bev, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    if (!conn || conn->closing || !conn->client)
        return;
    if (evbuffer_get_length(bufferevent_get_output(bev)) > MAX_OUTPUT / 2)
        return;

    conn->client_read_paused = 0;
    bufferevent_setwatermark(bev, EV_WRITE, 0, 0);
    bufferevent_setcb(bev, upstream_read_cb, NULL, upstream_eventcb, conn);
    if (!conn->client_eof)
        bufferevent_enable(conn->client, EV_READ);
}

static void drain_client_output_cb(struct bufferevent *bev, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    if (!conn || conn->closing || !conn->upstream)
        return;
    if (evbuffer_get_length(bufferevent_get_output(bev)) > MAX_OUTPUT / 2)
        return;

    conn->upstream_read_paused = 0;
    bufferevent_setwatermark(bev, EV_WRITE, 0, 0);
    bufferevent_setcb(bev, client_read_cb, NULL, client_eventcb, conn);
    if (!conn->upstream_eof)
        bufferevent_enable(conn->upstream, EV_READ);
}

static int start_upstream(struct proxy_conn *conn)
{
    const char *data;
    char target[512];
    char host[256];
    int port = 0;
    int tunnel = 0;
    size_t pending_len;
    size_t header_len;
    size_t rewritten_len;

    header_len = conn->header_len;
    if (header_len < 4 || header_len > evbuffer_get_length(conn->pending)) {
        schedule_close(conn);
        return -1;
    }

    pending_len = evbuffer_get_length(conn->pending);
    data = (const char *)evbuffer_pullup(conn->pending, -1);
    if (!data) {
        schedule_close(conn);
        return -1;
    }

    if (connect_target_from_header(data, header_len, target, sizeof(target),
                                   &tunnel) != 0) {
        send_client_error(conn, "400 Bad Request");
        schedule_close(conn);
        return -1;
    }
    if (extract_host_port(target, host, sizeof(host), &port,
                          tunnel ? 443 : 80) != 0) {
        send_client_error(conn, "400 Bad Request");
        schedule_close(conn);
        return -1;
    }

    conn->tunnel = tunnel;
    conn->header_len = header_len;

    if (!tunnel) {
        char *request = (char *)malloc(pending_len + 1);

        if (!request) {
            schedule_close(conn);
            return -1;
        }
        memcpy(request, data, pending_len);
        request[pending_len] = '\0';
        rewritten_len = rewrite_header(request, pending_len, pending_len);
        evbuffer_drain(conn->pending, pending_len);
        if (rewritten_len > 0) {
            if (evbuffer_add(conn->pending, request, rewritten_len) < 0) {
                free(request);
                schedule_close(conn);
                return -1;
            }
        }
        free(request);
    }

    if (bufferevent_socket_connect_hostname(conn->upstream, NULL, AF_INET,
                                             host, port) < 0) {
        log_message("could not start connection to %s:%d", host, port);
        send_client_error(conn, "502 Bad Gateway");
        schedule_close(conn);
        return -1;
    }

    conn->state = CONN_CONNECTING;
    log_message("connecting to %s:%d (tunnel=%d)", host, port, tunnel);
    return 1;
}

static void start_forwarding(struct proxy_conn *conn)
{
    static const char response[] =
        "HTTP/1.1 200 Connection Established\r\n\r\n";
    size_t pending_len;

    if (!conn || conn->closing || conn->state != CONN_CONNECTING)
        return;

    conn->state = CONN_FORWARDING;

    if (conn->tunnel) {
        if (encode_client_data(conn, response, sizeof(response) - 1) < 0) {
            schedule_close(conn);
            return;
        }
        pending_len = evbuffer_get_length(conn->pending);
        if (pending_len > conn->header_len) {
            evbuffer_drain(conn->pending, conn->header_len);
        } else {
            evbuffer_drain(conn->pending, pending_len);
        }
    }

    if (evbuffer_get_length(conn->pending) > 0) {
        if (evbuffer_add_buffer(bufferevent_get_output(conn->upstream),
                                conn->pending) < 0) {
            schedule_close(conn);
            return;
        }
    }

    bufferevent_enable(conn->upstream, EV_READ);
    if (output_length(conn->upstream) >= MAX_OUTPUT)
        pause_client_read(conn);
}

static void client_read_cb(struct bufferevent *bev, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;
    struct evbuffer *input;
    char chunk[READ_CHUNK];

    if (!conn || conn->closing || !conn->upstream)
        return;

    input = bufferevent_get_input(bev);

    while (evbuffer_get_length(input) > 0) {
        size_t available = evbuffer_get_length(input);
        size_t take = available > sizeof(chunk) ? sizeof(chunk) : available;
        ev_ssize_t n = evbuffer_remove(input, chunk, take);

        if (n < 0) {
            schedule_close(conn);
            return;
        }
        if (n == 0)
            return;
        pass(chunk, (size_t)n);

        if (conn->state == CONN_FORWARDING) {
            if (evbuffer_add(bufferevent_get_output(conn->upstream),
                             chunk, (size_t)n) < 0) {
                schedule_close(conn);
                return;
            }
            if (output_length(conn->upstream) >= MAX_OUTPUT)
                pause_client_read(conn);
            if (conn->client_read_paused)
                return;
            continue;
        }

        if (evbuffer_add(conn->pending, chunk, (size_t)n) < 0) {
            schedule_close(conn);
            return;
        }

        if (conn->state == CONN_READING_HEADER) {
            int header_result = get_header_end(conn->pending,
                                               &conn->header_len);

            if (header_result < 0) {
                schedule_close(conn);
                return;
            }
            if (header_result == 0) {
                if (evbuffer_get_length(conn->pending) > MAX_HEADER_SIZE) {
                    send_client_error(conn,
                                      "431 Request Header Fields Too Large");
                    schedule_close(conn);
                    return;
                }
                continue;
            }
            if (evbuffer_get_length(conn->pending) > MAX_PENDING_SIZE) {
                send_client_error(conn, "413 Payload Too Large");
                schedule_close(conn);
                return;
            }
            if (start_upstream(conn) < 0)
                return;
        }

        if (evbuffer_get_length(conn->pending) > MAX_PENDING_SIZE) {
            send_client_error(conn, "413 Payload Too Large");
            schedule_close(conn);
            return;
        }
    }
}

static void upstream_read_cb(struct bufferevent *bev, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;
    struct evbuffer *input;
    char chunk[READ_CHUNK];

    if (!conn || conn->closing || !conn->client)
        return;

    input = bufferevent_get_input(bev);

    while (evbuffer_get_length(input) > 0) {
        size_t available = evbuffer_get_length(input);
        size_t take = available > sizeof(chunk) ? sizeof(chunk) : available;
        ev_ssize_t n = evbuffer_remove(input, chunk, take);

        if (n < 0) {
            schedule_close(conn);
            return;
        }
        if (n == 0)
            return;
        pass(chunk, (size_t)n);

        if (evbuffer_add(bufferevent_get_output(conn->client),
                         chunk, (size_t)n) < 0) {
            schedule_close(conn);
            return;
        }
        if (output_length(conn->client) >= MAX_OUTPUT)
            pause_upstream_read(conn);
        if (conn->upstream_read_paused)
            return;
    }
}

static void client_eventcb(struct bufferevent *bev, short what, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    if (!conn || conn->closing)
        return;

    if (what & BEV_EVENT_EOF) {
        client_read_cb(bev, conn);
        if (conn->closing)
            return;
        conn->client_eof = 1;
        bufferevent_disable(bev, EV_READ);
        if (conn->state == CONN_READING_HEADER) {
            size_t header_len = 0;
            if (get_header_end(conn->pending, &header_len) != 1)
                schedule_close(conn);
        }
        return;
    }

    if (what & (BEV_EVENT_ERROR | BEV_EVENT_TIMEOUT)) {
        client_read_cb(bev, conn);
        if (conn->closing)
            return;
        schedule_close(conn);
    }
}

static void upstream_eventcb(struct bufferevent *bev, short what, void *ctx)
{
    struct proxy_conn *conn = (struct proxy_conn *)ctx;

    if (!conn || conn->closing)
        return;

    if (what & BEV_EVENT_CONNECTED) {
        start_forwarding(conn);
        return;
    }

    if (what & BEV_EVENT_EOF) {
        upstream_read_cb(bev, conn);
        if (conn->closing)
            return;
        conn->upstream_eof = 1;
        bufferevent_disable(bev, EV_READ);
        schedule_close(conn);
        return;
    }

    if (what & (BEV_EVENT_ERROR | BEV_EVENT_TIMEOUT)) {
        upstream_read_cb(bev, conn);
        if (conn->closing)
            return;
        if (conn->state == CONN_CONNECTING)
            send_client_error(conn, "502 Bad Gateway");
        schedule_close(conn);
    }
}

static void accept_cb(struct evconnlistener *listener, evutil_socket_t fd,
                      struct sockaddr *addr, int socklen, void *arg)
{
    struct event_base *base = (struct event_base *)arg;
    struct proxy_conn *conn;

    (void)listener;
    (void)addr;
    (void)socklen;

    conn = (struct proxy_conn *)calloc(1, sizeof(*conn));
    if (!conn) {
        evutil_closesocket(fd);
        return;
    }
    conn->base = base;

    conn->pending = evbuffer_new();
    if (!conn->pending) {
        free(conn);
        evutil_closesocket(fd);
        return;
    }

    conn->client = bufferevent_socket_new(
        base, fd, BEV_OPT_CLOSE_ON_FREE | BEV_OPT_DEFER_CALLBACKS);
    if (!conn->client) {
        evbuffer_free(conn->pending);
        free(conn);
        evutil_closesocket(fd);
        return;
    }

    conn->upstream = bufferevent_socket_new(
        base, -1, BEV_OPT_CLOSE_ON_FREE | BEV_OPT_DEFER_CALLBACKS);
    if (!conn->upstream) {
        proxy_conn_close(conn);
        return;
    }

    conn->state = CONN_READING_HEADER;
    bufferevent_setcb(conn->client, client_read_cb, NULL, client_eventcb, conn);
    bufferevent_setcb(conn->upstream, upstream_read_cb, NULL,
                      upstream_eventcb, conn);
    bufferevent_enable(conn->client, EV_READ | EV_WRITE);
    bufferevent_enable(conn->upstream, EV_WRITE);
}

static int start(int local_port)
{
    struct event_base *base;
    struct sockaddr_in sin;
    struct evconnlistener *listener;
    int result;

    signal(SIGPIPE, SIG_IGN);

    base = event_base_new();
    if (!base) {
        log_message("Could not initialize libevent");
        return 1;
    }

    memset(&sin, 0, sizeof(sin));
    sin.sin_family = AF_INET;
    sin.sin_addr.s_addr = htonl(INADDR_ANY);
    sin.sin_port = htons((uint16_t)local_port);

    listener = evconnlistener_new_bind(
        base, accept_cb, base, LEV_OPT_REUSEABLE | LEV_OPT_CLOSE_ON_FREE,
        128, (struct sockaddr *)&sin, sizeof(sin));
    if (!listener) {
        log_message("Could not create listener on port %d", local_port);
        event_base_free(base);
        return 1;
    }

    log_message("listening on port %d", local_port);
    result = event_base_dispatch(base);
    evconnlistener_free(listener);
    event_base_free(base);
    log_message("server stopped (event_base_dispatch=%d)", result);
    return result < 0 ? 1 : 0;
}

static void usage(const char *program)
{
    fprintf(stderr,
            "Usage: %s [-d] [-l <port>]\n"
            "  -l <port>  local listen port (default: 26356)\n"
            "  -d         run as a daemon\n",
            program);
}

static int start_server(int daemonize, int local_port)
{
    if (daemonize) {
        pid_t pid = fork();
        int nullfd;

        if (pid < 0) {
            perror("fork");
            return 1;
        }
        if (pid > 0)
            return 0;

        if (setsid() < 0) {
            perror("setsid");
            return 1;
        }

        pid = fork();
        if (pid < 0) {
            perror("fork");
            return 1;
        }
        if (pid > 0)
            return 0;

        umask(027);
        nullfd = open("/dev/null", O_RDWR);
        if (nullfd >= 0) {
            (void)dup2(nullfd, STDIN_FILENO);
            (void)dup2(nullfd, STDOUT_FILENO);
            (void)dup2(nullfd, STDERR_FILENO);
            if (nullfd > STDERR_FILENO)
                close(nullfd);
        }
    }

    return start(local_port);
}

static int parse_port(const char *text, int *port)
{
    char *endptr = NULL;
    long value;

    if (!text || !*text || !port)
        return -1;

    errno = 0;
    value = strtol(text, &endptr, 10);
    if (errno != 0 || endptr == text || *endptr != '\0' ||
        value <= 0 || value > 65535) {
        return -1;
    }

    *port = (int)value;
    return 0;
}

int main(int argc, char *argv[])
{
    int daemonize = 0;
    int local_port = 26356;
    int opt;

    while ((opt = getopt(argc, argv, "dl:")) != -1) {
        switch (opt) {
        case 'd':
            daemonize = 1;
            break;
        case 'l':
            if (parse_port(optarg, &local_port) != 0) {
                fprintf(stderr, "invalid port: %s\n", optarg);
                return 2;
            }
            break;
        default:
            usage(argv[0]);
            return 2;
        }
    }

    if (local_port <= 0 || local_port > 65535) {
        fprintf(stderr, "invalid port: %d\n", local_port);
        return 2;
    }

    return start_server(daemonize, local_port);
}
