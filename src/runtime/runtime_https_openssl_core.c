#include "runtime.h"

#include <stdint.h>

#if !defined(SIMPLE_CORE_HAS_OPENSSL) && defined(__has_include)
/* On Debian/Ubuntu multiarch hosts, arch-independent ssl.h/x509v3.h live in
 * /usr/include/openssl while opensslconf.h lives in /usr/include/<triple>/openssl.
 * Require opensslconf.h so cross-compiles without target libssl-dev fall back
 * to the fail-closed stub (matching runtime_compiler.spl:1477) instead of
 * failing inside <openssl/macros.h>. */
#if __has_include(<openssl/ssl.h>) && __has_include(<openssl/x509v3.h>) && \
    __has_include(<openssl/opensslconf.h>)
#define SIMPLE_CORE_HAS_OPENSSL 1
#endif
#endif

#ifndef SIMPLE_CORE_HAS_OPENSSL
#define SIMPLE_CORE_HAS_OPENSSL 0
#endif

#if SIMPLE_CORE_HAS_OPENSSL && !defined(_WIN32)
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <openssl/err.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#define SIMPLE_TLS_MAX_CONNECTIONS 256
#define SIMPLE_TLS_HOST_MAX 253
#define SIMPLE_TLS_READ_MAX 65536
#define SIMPLE_TLS_WRITE_MAX (50 * 1024 * 1024)
#define SIMPLE_TLS_TIMEOUT_MS 5000

typedef struct SimpleTlsConnection {
    int64_t handle;
    int fd;
    int broken;
    int closing;
    int refs;
    SSL *ssl;
    pthread_mutex_t lock;
    pthread_cond_t drained;
} SimpleTlsConnection;

typedef struct SimpleTlsSigpipeMask {
    sigset_t previous;
    int active;
    int was_pending;
} SimpleTlsSigpipeMask;

static SSL_CTX *simple_tls_client_ctx = NULL;
static pthread_once_t simple_tls_ctx_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t simple_tls_table_lock = PTHREAD_MUTEX_INITIALIZER;
static SimpleTlsConnection *simple_tls_connections[SIMPLE_TLS_MAX_CONNECTIONS];
static int64_t simple_tls_next_handle = 1;

static int simple_tls_sigpipe_begin(SimpleTlsSigpipeMask *mask) {
    sigset_t blocked;
    sigset_t pending;
    memset(mask, 0, sizeof(*mask));
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGPIPE);
    if (pthread_sigmask(SIG_BLOCK, &blocked, &mask->previous) != 0) return 0;
    mask->active = 1;
    if (sigpending(&pending) == 0) {
        mask->was_pending = sigismember(&pending, SIGPIPE) == 1;
    }
    return 1;
}

static void simple_tls_sigpipe_end(SimpleTlsSigpipeMask *mask) {
    sigset_t pending;
    if (!mask->active) return;
    if (!mask->was_pending && sigpending(&pending) == 0 &&
        sigismember(&pending, SIGPIPE) == 1) {
        sigset_t only_sigpipe;
        sigemptyset(&only_sigpipe);
        sigaddset(&only_sigpipe, SIGPIPE);
#if defined(__APPLE__)
        int caught_sig = 0;
        (void)sigwait(&only_sigpipe, &caught_sig);
#else
        struct timespec no_wait;
        no_wait.tv_sec = 0;
        no_wait.tv_nsec = 0;
        (void)sigtimedwait(&only_sigpipe, NULL, &no_wait);
#endif
    }
    (void)pthread_sigmask(SIG_SETMASK, &mask->previous, NULL);
}

static void simple_tls_init_ctx(void) {
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    if (!ctx) return;
    if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1 ||
        SSL_CTX_set_default_verify_paths(ctx) != 1) {
        SSL_CTX_free(ctx);
        return;
    }
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    simple_tls_client_ctx = ctx;
}

static char *simple_tls_copy_text(int64_t value, int64_t max_len) {
    int64_t len = rt_string_len(value);
    const uint8_t *data = rt_string_data(value);
    if (!data || len <= 0 || len > max_len || memchr(data, 0, (size_t)len)) {
        return NULL;
    }
    char *copy = (char *)malloc((size_t)len + 1);
    if (!copy) return NULL;
    memcpy(copy, data, (size_t)len);
    copy[len] = '\0';
    return copy;
}

static int64_t simple_tls_now_ms(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return -1;
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static int simple_tls_set_socket_timeouts(int fd, int64_t timeout_ms) {
    struct timeval timeout;
    if (timeout_ms < 1) timeout_ms = 1;
    timeout.tv_sec = (time_t)(timeout_ms / 1000);
    timeout.tv_usec = (suseconds_t)((timeout_ms % 1000) * 1000);
    if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof(timeout)) != 0 ||
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof(timeout)) != 0) {
        return 0;
    }
#ifdef SO_NOSIGPIPE
    {
        int enabled = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof(enabled));
    }
#endif
    return 1;
}

static int simple_tls_wait_for_ssl(
    int fd, int ssl_error, int64_t deadline_ms
) {
    short events;
    if (ssl_error == SSL_ERROR_WANT_READ) {
        events = POLLIN;
    } else if (ssl_error == SSL_ERROR_WANT_WRITE) {
        events = POLLOUT;
    } else {
        return 0;
    }
    while (1) {
        struct pollfd poll_fd;
        int64_t now_ms = simple_tls_now_ms();
        int64_t remaining_ms;
        int result;
        if (now_ms < 0) return 0;
        remaining_ms = deadline_ms - now_ms;
        if (remaining_ms <= 0) return 0;
        poll_fd.fd = fd;
        poll_fd.events = events;
        poll_fd.revents = 0;
        result = poll(&poll_fd, 1, (int)remaining_ms);
        if (result > 0) {
            return (poll_fd.revents & POLLNVAL) == 0;
        }
        if (result == 0) return 0;
        if (errno != EINTR) return 0;
    }
}

static int simple_tls_connect_socket(
    const char *host, int64_t port, int64_t deadline_ms, int numeric_only
) {
    char port_text[6];
    struct addrinfo hints;
    struct addrinfo *addresses = NULL;
    struct addrinfo *address;
    int fd = -1;
    int port_len = snprintf(port_text, sizeof(port_text), "%lld", (long long)port);
    if (port_len <= 0 || (size_t)port_len >= sizeof(port_text)) return -1;

    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_protocol = IPPROTO_TCP;
    if (numeric_only) hints.ai_flags = AI_NUMERICHOST;
    if (getaddrinfo(host, port_text, &hints, &addresses) != 0) return -1;

    for (address = addresses; address; address = address->ai_next) {
        int flags;
        int connected = 0;
        /* Close-on-exec: a child started during the request must not hold it. */
#if defined(SOCK_CLOEXEC)
        fd = socket(address->ai_family, address->ai_socktype | SOCK_CLOEXEC, address->ai_protocol);
#else
        fd = socket(address->ai_family, address->ai_socktype, address->ai_protocol);
        if (fd >= 0) (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif
        if (fd < 0) continue;
        flags = fcntl(fd, F_GETFL, 0);
        if (flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0) {
            int result = connect(fd, address->ai_addr, address->ai_addrlen);
            if (result == 0) {
                connected = 1;
            } else if (errno == EINPROGRESS) {
                struct pollfd poll_fd;
                int socket_error = 0;
                int64_t now_ms = simple_tls_now_ms();
                int64_t remaining_ms;
                socklen_t socket_error_len = sizeof(socket_error);
                if (now_ms < 0) {
                    close(fd);
                    fd = -1;
                    break;
                }
                remaining_ms = deadline_ms - now_ms;
                if (remaining_ms <= 0) {
                    close(fd);
                    fd = -1;
                    break;
                }
                poll_fd.fd = fd;
                poll_fd.events = POLLOUT;
                poll_fd.revents = 0;
                result = poll(&poll_fd, 1, (int)remaining_ms);
                if (result > 0 && (poll_fd.revents & POLLOUT) &&
                    getsockopt(fd, SOL_SOCKET, SO_ERROR, &socket_error,
                               &socket_error_len) == 0 && socket_error == 0) {
                    connected = 1;
                }
            }
        }
        if (connected) break;
        close(fd);
        fd = -1;
    }
    freeaddrinfo(addresses);
    return fd;
}

static void simple_tls_connection_free(SimpleTlsConnection *connection) {
    if (!connection) return;
    if (connection->ssl) {
        if (!connection->broken) {
            SimpleTlsSigpipeMask sigpipe;
            if (simple_tls_sigpipe_begin(&sigpipe)) {
                ERR_clear_error();
                (void)SSL_shutdown(connection->ssl);
                simple_tls_sigpipe_end(&sigpipe);
            }
        }
        SSL_free(connection->ssl);
    }
    if (connection->fd >= 0) {
        (void)shutdown(connection->fd, SHUT_RDWR);
        close(connection->fd);
    }
    pthread_cond_destroy(&connection->drained);
    pthread_mutex_destroy(&connection->lock);
    free(connection);
}

static SimpleTlsConnection *simple_tls_acquire(int64_t handle) {
    SimpleTlsConnection *connection = NULL;
    int i;
    pthread_mutex_lock(&simple_tls_table_lock);
    for (i = 0; i < SIMPLE_TLS_MAX_CONNECTIONS; ++i) {
        if (simple_tls_connections[i] &&
            simple_tls_connections[i]->handle == handle &&
            !simple_tls_connections[i]->closing) {
            connection = simple_tls_connections[i];
            connection->refs++;
            break;
        }
    }
    pthread_mutex_unlock(&simple_tls_table_lock);
    if (connection) pthread_mutex_lock(&connection->lock);
    return connection;
}

static void simple_tls_release(SimpleTlsConnection *connection) {
    pthread_mutex_unlock(&connection->lock);
    pthread_mutex_lock(&simple_tls_table_lock);
    connection->refs--;
    if (connection->closing && connection->refs == 0) {
        pthread_cond_signal(&connection->drained);
    }
    pthread_mutex_unlock(&simple_tls_table_lock);
}

static int64_t simple_tls_insert(SimpleTlsConnection *connection) {
    int i;
    int64_t handle = -1;
    pthread_mutex_lock(&simple_tls_table_lock);
    for (i = 0; i < SIMPLE_TLS_MAX_CONNECTIONS; ++i) {
        if (!simple_tls_connections[i]) {
            if (simple_tls_next_handle <= 0 ||
                simple_tls_next_handle >= INT64_MAX) break;
            handle = simple_tls_next_handle++;
            connection->handle = handle;
            simple_tls_connections[i] = connection;
            break;
        }
    }
    pthread_mutex_unlock(&simple_tls_table_lock);
    return handle;
}

static int simple_tls_identity(SSL *ssl, const char *server_name) {
    struct in_addr ipv4;
    struct in6_addr ipv6;
    X509_VERIFY_PARAM *params = SSL_get0_param(ssl);
    if (!params) return 0;
    X509_VERIFY_PARAM_set_hostflags(params, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    if (inet_pton(AF_INET, server_name, &ipv4) == 1 ||
        inet_pton(AF_INET6, server_name, &ipv6) == 1) {
        return X509_VERIFY_PARAM_set1_ip_asc(params, server_name) == 1;
    }
    if (SSL_set_tlsext_host_name(ssl, server_name) != 1) return 0;
    return SSL_set1_host(ssl, server_name) == 1;
}

static int64_t simple_tls_connect_impl(
    int64_t host_value, int64_t port, int64_t server_name_value,
    int64_t timeout_ms, int numeric_only, int existing_fd
) {
    /* existing_fd >= 0: wrap that already-connected socket (STARTTLS) instead
     * of connecting. Ownership moves to the TLS handle only on success; on
     * failure the caller still owns and must close existing_fd. */
    char *host = NULL;
    char *server_name = NULL;
    SimpleTlsConnection *connection = NULL;
    int64_t handle = -1;
    int64_t deadline_ms;
    int64_t started_ms;

    if (timeout_ms <= 0) return -1;
    if (existing_fd < 0 && (port <= 0 || port > 65535)) return -1;
    if (timeout_ms > SIMPLE_TLS_TIMEOUT_MS) timeout_ms = SIMPLE_TLS_TIMEOUT_MS;
    if (existing_fd < 0) {
        host = simple_tls_copy_text(host_value, SIMPLE_TLS_HOST_MAX);
        if (!host) goto cleanup;
    }
    server_name = simple_tls_copy_text(server_name_value, SIMPLE_TLS_HOST_MAX);
    if (!server_name) goto cleanup;
    pthread_once(&simple_tls_ctx_once, simple_tls_init_ctx);
    if (!simple_tls_client_ctx) goto cleanup;
    started_ms = simple_tls_now_ms();
    if (started_ms < 0) goto cleanup;
    deadline_ms = started_ms + timeout_ms;

    connection = (SimpleTlsConnection *)calloc(1, sizeof(*connection));
    if (!connection) goto cleanup;
    connection->fd = -1;
    connection->broken = 1;
    if (pthread_mutex_init(&connection->lock, NULL) != 0) {
        free(connection);
        connection = NULL;
        goto cleanup;
    }
    if (pthread_cond_init(&connection->drained, NULL) != 0) {
        pthread_mutex_destroy(&connection->lock);
        free(connection);
        connection = NULL;
        goto cleanup;
    }
    connection->fd = existing_fd >= 0
        ? existing_fd
        : simple_tls_connect_socket(host, port, deadline_ms, numeric_only);
    if (connection->fd < 0) goto cleanup;
#ifdef SO_NOSIGPIPE
    {
        int nosigpipe_enabled = 1;
        (void)setsockopt(
            connection->fd, SOL_SOCKET, SO_NOSIGPIPE,
            &nosigpipe_enabled, sizeof(nosigpipe_enabled)
        );
    }
#endif
    connection->ssl = SSL_new(simple_tls_client_ctx);
    if (!connection->ssl ||
        simple_tls_identity(connection->ssl, server_name) == 0 ||
        SSL_set_fd(connection->ssl, connection->fd) != 1) {
        goto cleanup;
    }
    {
        SimpleTlsSigpipeMask sigpipe;
        X509 *peer;
        if (!simple_tls_sigpipe_begin(&sigpipe)) goto cleanup;
        int connected = 0;
        while (!connected) {
            /* SSL_get_error in OpenSSL 3.x requires an empty thread queue. */
            ERR_clear_error();
            int result = SSL_connect(connection->ssl);
            int ssl_error;
            if (result == 1) {
                connected = 1;
                break;
            }
            ssl_error = SSL_get_error(connection->ssl, result);
            if (!simple_tls_wait_for_ssl(
                connection->fd, ssl_error, deadline_ms
            )) {
                simple_tls_sigpipe_end(&sigpipe);
                goto cleanup;
            }
        }
        if (!connected) {
            simple_tls_sigpipe_end(&sigpipe);
            goto cleanup;
        }
        simple_tls_sigpipe_end(&sigpipe);
#if OPENSSL_VERSION_NUMBER >= 0x30000000L
        peer = SSL_get1_peer_certificate(connection->ssl);
#else
        peer = SSL_get_peer_certificate(connection->ssl);
#endif
        if (SSL_get_verify_result(connection->ssl) != X509_V_OK || !peer) {
            if (peer) X509_free(peer);
            goto cleanup;
        }
        X509_free(peer);
    }
    connection->broken = 0;
    handle = simple_tls_insert(connection);
    if (handle >= 0) connection = NULL;

cleanup:
    free(host);
    free(server_name);
    /* A failed upgrade leaves the caller's socket open and caller-owned. */
    if (connection && existing_fd >= 0) connection->fd = -1;
    simple_tls_connection_free(connection);
    return handle;
}

int64_t rt_tls_client_connect(int64_t host, int64_t port) {
    return simple_tls_connect_impl(
        host, port, host, SIMPLE_TLS_TIMEOUT_MS, 0, -1
    );
}

int64_t rt_tls_client_connect_with_sni(
    int64_t host, int64_t port, int64_t server_name
) {
    return simple_tls_connect_impl(
        host, port, server_name, SIMPLE_TLS_TIMEOUT_MS, 0, -1
    );
}

int64_t rt_tls_client_connect_address_with_sni_timeout(
    int64_t address, int64_t port, int64_t server_name, int64_t timeout_ms
) {
    return simple_tls_connect_impl(
        address, port, server_name, timeout_ms, 1, -1
    );
}

int64_t rt_tls_client_upgrade_tcp(int64_t tcp_fd, int64_t server_name) {
    int flags;
    int64_t handle;
    if (tcp_fd < 0 || tcp_fd > INT_MAX) return -1;
    /* TLS I/O here is deadline-polled on non-blocking sockets, exactly like
     * the sockets simple_tls_connect_socket creates. Restore the caller's
     * mode if the upgrade fails, since the socket stays theirs. */
    flags = fcntl((int)tcp_fd, F_GETFL, 0);
    if (flags < 0) return -1;
    if (fcntl((int)tcp_fd, F_SETFL, flags | O_NONBLOCK) != 0) return -1;
    handle = simple_tls_connect_impl(
        0, 0, server_name, SIMPLE_TLS_TIMEOUT_MS, 0, (int)tcp_fd
    );
    if (handle < 0) (void)fcntl((int)tcp_fd, F_SETFL, flags);
    return handle;
}

static int64_t simple_tls_write(
    int64_t handle, int64_t data, int64_t timeout_ms
) {
    SimpleTlsConnection *connection;
    const uint8_t *bytes = rt_string_data(data);
    int64_t length = rt_string_len(data);
    int64_t offset = 0;
    int64_t deadline_ms;
    int64_t started_ms;
    if (!bytes || length < 0 || length > SIMPLE_TLS_WRITE_MAX ||
        timeout_ms <= 0) return -1;
    if (timeout_ms > SIMPLE_TLS_TIMEOUT_MS) timeout_ms = SIMPLE_TLS_TIMEOUT_MS;
    started_ms = simple_tls_now_ms();
    if (started_ms < 0) return -1;
    deadline_ms = started_ms + timeout_ms;
    connection = simple_tls_acquire(handle);
    if (!connection) return -1;
    if (connection->broken) {
        simple_tls_release(connection);
        return -1;
    }
    {
        SimpleTlsSigpipeMask sigpipe;
        if (!simple_tls_sigpipe_begin(&sigpipe)) {
            connection->broken = 1;
            simple_tls_release(connection);
            return -1;
        }
        while (offset < length) {
            int64_t now_ms = simple_tls_now_ms();
            if (now_ms < 0 || now_ms >= deadline_ms) {
                connection->broken = 1;
                offset = -1;
                break;
            }
            ERR_clear_error();
            int written = SSL_write(connection->ssl, bytes + offset,
                                    (int)(length - offset));
            if (written <= 0) {
                int ssl_error = SSL_get_error(connection->ssl, written);
                if (simple_tls_wait_for_ssl(
                    connection->fd, ssl_error, deadline_ms
                )) continue;
                connection->broken = 1;
                offset = -1;
                break;
            }
            offset += written;
        }
        simple_tls_sigpipe_end(&sigpipe);
    }
    simple_tls_release(connection);
    return offset;
}

int64_t rt_tls_client_write(int64_t handle, int64_t data) {
    return simple_tls_write(handle, data, SIMPLE_TLS_TIMEOUT_MS);
}

int64_t rt_tls_client_write_timeout(
    int64_t handle, int64_t data, int64_t timeout_ms
) {
    return simple_tls_write(handle, data, timeout_ms);
}

/* One TLS client read shared by the text and byte entry points.
 * Returns the byte count (> 0) with the bytes in *out_buffer (caller frees),
 * SIMPLE_TLS_READ_EOF (0) on a clean close_notify, or SIMPLE_TLS_READ_FAILED
 * (-1) on a contract error, unknown/broken handle, timeout, or I/O error.
 * Parity with the Rust lane (`tls_client_read_bytes_timeout`, net_tls.rs):
 * same 65536-byte and 5000 ms clamps and the same failure-vs-EOF split; the
 * Rust lane drops a failed connection from its table where this lane marks it
 * broken, so on both every later read on that handle fails. */
#define SIMPLE_TLS_READ_EOF 0
#define SIMPLE_TLS_READ_FAILED (-1)
static int64_t simple_tls_read_core(
    int64_t handle, int64_t max_bytes, int64_t timeout_ms, uint8_t **out_buffer
) {
    SimpleTlsConnection *connection;
    uint8_t *buffer;
    int read_count = -1;
    int ssl_error = SSL_ERROR_SYSCALL;
    int64_t result;
    int64_t deadline_ms;
    int64_t started_ms;
    *out_buffer = NULL;
    if (max_bytes <= 0 || timeout_ms <= 0) return SIMPLE_TLS_READ_FAILED;
    if (max_bytes > SIMPLE_TLS_READ_MAX) max_bytes = SIMPLE_TLS_READ_MAX;
    if (timeout_ms > SIMPLE_TLS_TIMEOUT_MS) timeout_ms = SIMPLE_TLS_TIMEOUT_MS;
    started_ms = simple_tls_now_ms();
    if (started_ms < 0) return SIMPLE_TLS_READ_FAILED;
    deadline_ms = started_ms + timeout_ms;
    connection = simple_tls_acquire(handle);
    if (!connection) return SIMPLE_TLS_READ_FAILED;
    if (connection->broken) {
        simple_tls_release(connection);
        return SIMPLE_TLS_READ_FAILED;
    }
    buffer = (uint8_t *)malloc((size_t)max_bytes);
    if (!buffer) {
        connection->broken = 1;
        simple_tls_release(connection);
        return SIMPLE_TLS_READ_FAILED;
    }
    {
        SimpleTlsSigpipeMask sigpipe;
        if (!simple_tls_sigpipe_begin(&sigpipe)) {
            free(buffer);
            connection->broken = 1;
            simple_tls_release(connection);
            return SIMPLE_TLS_READ_FAILED;
        }
        while (1) {
            int64_t now_ms = simple_tls_now_ms();
            if (now_ms < 0 || now_ms >= deadline_ms) break;
            ERR_clear_error();
            read_count = SSL_read(connection->ssl, buffer, (int)max_bytes);
            if (read_count > 0) break;
            ssl_error = SSL_get_error(connection->ssl, read_count);
            if (!simple_tls_wait_for_ssl(
                connection->fd, ssl_error, deadline_ms
            )) break;
        }
        simple_tls_sigpipe_end(&sigpipe);
    }
    if (read_count > 0) {
        *out_buffer = buffer;
        result = (int64_t)read_count;
    } else {
        if (ssl_error != SSL_ERROR_ZERO_RETURN) connection->broken = 1;
        free(buffer);
        result = ssl_error == SSL_ERROR_ZERO_RETURN
            ? SIMPLE_TLS_READ_EOF : SIMPLE_TLS_READ_FAILED;
    }
    simple_tls_release(connection);
    return result;
}

/* Text read (legacy contract, unchanged): failure and EOF are both empty
 * text; the bytes are copied into the runtime string as received. */
static int64_t simple_tls_read(
    int64_t handle, int64_t max_bytes, int64_t timeout_ms
) {
    uint8_t *buffer = NULL;
    int64_t count = simple_tls_read_core(handle, max_bytes, timeout_ms, &buffer);
    int64_t result;
    if (count <= 0) return rt_string_new(NULL, 0);
    result = rt_string_new(buffer, (uint64_t)count);
    free(buffer);
    return result;
}

/* Binary-safe checked read: nil on failure, empty [u8] on clean EOF,
 * otherwise the bytes exactly as received. */
int64_t rt_tls_client_read_bytes_timeout_checked(
    int64_t handle, int64_t max_bytes, int64_t timeout_ms
) {
    uint8_t *buffer = NULL;
    int64_t count = simple_tls_read_core(handle, max_bytes, timeout_ms, &buffer);
    int64_t result;
    if (count == SIMPLE_TLS_READ_FAILED) return rt_value_nil();
    if (count == SIMPLE_TLS_READ_EOF) return rt_bytes_from_raw(0, 0);
    result = rt_bytes_from_raw((int64_t)(uintptr_t)buffer, count);
    free(buffer);
    return result;
}

/* Checked text read: nil on failure, empty text on clean EOF, otherwise the
 * bytes as received (the Rust net_tls.rs contract). */
int64_t rt_tls_client_read_timeout_checked(
    int64_t handle, int64_t max_bytes, int64_t timeout_ms
) {
    uint8_t *buffer = NULL;
    int64_t count = simple_tls_read_core(handle, max_bytes, timeout_ms, &buffer);
    int64_t result;
    if (count == SIMPLE_TLS_READ_FAILED) return rt_value_nil();
    if (count == SIMPLE_TLS_READ_EOF) return rt_string_new(NULL, 0);
    result = rt_string_new(buffer, (uint64_t)count);
    free(buffer);
    return result;
}

int64_t rt_tls_client_read_checked(int64_t handle, int64_t max_bytes) {
    return rt_tls_client_read_timeout_checked(handle, max_bytes, SIMPLE_TLS_TIMEOUT_MS);
}

int64_t rt_tls_client_read(int64_t handle, int64_t max_bytes) {
    return simple_tls_read(handle, max_bytes, SIMPLE_TLS_TIMEOUT_MS);
}

int64_t rt_tls_client_read_timeout(
    int64_t handle, int64_t max_bytes, int64_t timeout_ms
) {
    return simple_tls_read(handle, max_bytes, timeout_ms);
}

int64_t rt_tls_get_protocol_version(int64_t handle) {
    SimpleTlsConnection *connection = simple_tls_acquire(handle);
    const char *version;
    int64_t result;
    if (!connection) return rt_string_new(NULL, 0);
    version = SSL_get_version(connection->ssl);
    if (strcmp(version, "TLSv1.3") == 0 || strcmp(version, "TLSv1.2") == 0) {
        result = rt_string_new((const uint8_t *)version, 7);
    } else {
        result = rt_string_new(NULL, 0);
    }
    simple_tls_release(connection);
    return result;
}

int64_t rt_tls_get_cipher_suite(int64_t handle) {
    SimpleTlsConnection *connection = simple_tls_acquire(handle);
    const char *cipher;
    int64_t result;
    if (!connection) return rt_value_nil();
    cipher = SSL_get_cipher_name(connection->ssl);
    if (cipher && cipher[0] != '\0' && strcmp(cipher, "(NONE)") != 0) {
        result = rt_string_new((const uint8_t *)cipher, (uint64_t)strlen(cipher));
    } else {
        result = rt_value_nil();
    }
    simple_tls_release(connection);
    return result;
}

int64_t rt_tls_get_negotiated_alpn(int64_t handle) {
    SimpleTlsConnection *connection = simple_tls_acquire(handle);
    const unsigned char *alpn = NULL;
    unsigned int alpn_len = 0;
    int64_t result;
    if (!connection) return rt_value_nil();
    SSL_get0_alpn_selected(connection->ssl, &alpn, &alpn_len);
    if (alpn && alpn_len > 0) {
        result = rt_string_new((const uint8_t *)alpn, (uint64_t)alpn_len);
    } else {
        result = rt_string_new(NULL, 0);
    }
    simple_tls_release(connection);
    return result;
}

int64_t rt_tls_is_handshake_complete(int64_t handle) {
    SimpleTlsConnection *connection = simple_tls_acquire(handle);
    int64_t result;
    if (!connection) return rt_value_nil();
    result = rt_value_bool(SSL_is_init_finished(connection->ssl) ? 1 : 0);
    simple_tls_release(connection);
    return result;
}

int8_t rt_tls_client_close(int64_t handle) {
    SimpleTlsConnection *connection = NULL;
    int success = 0;
    int i;
    pthread_mutex_lock(&simple_tls_table_lock);
    for (i = 0; i < SIMPLE_TLS_MAX_CONNECTIONS; ++i) {
        if (simple_tls_connections[i] &&
            simple_tls_connections[i]->handle == handle) {
            connection = simple_tls_connections[i];
            connection->closing = 1;
            simple_tls_connections[i] = NULL;
            break;
        }
    }
    while (connection && connection->refs > 0) {
        pthread_cond_wait(&connection->drained, &simple_tls_table_lock);
    }
    pthread_mutex_unlock(&simple_tls_table_lock);
    if (!connection) return 0;
    if (!simple_tls_set_socket_timeouts(connection->fd, 100)) {
        connection->broken = 1;
    }
    success = !connection->broken;
    simple_tls_connection_free(connection);
    return (int8_t)success;
}

int64_t rt_net_https_openssl_local_probe(void) {
    pthread_once(&simple_tls_ctx_once, simple_tls_init_ctx);
    return simple_tls_client_ctx ? 0 : -1;
}

/* ---- TLS engine: bytes in, bytes out -------------------------------------
 * The runtime side of src/lib/nogc_sync_mut/tls_engine/engine.spl, where the
 * contract is written. No socket and no clock; the peer's bytes go through two
 * memory BIOs. Everything that arrives is decrypted at once into a bounded
 * buffer, so an alert, a close_notify or a cut stream is known when it arrives
 * and not only when the owner reads.
 *
 * Configurations and engines share one table. A handle holds its slot and the
 * slot's generation, so it is never used again. The table lock covers only the
 * lookup; an engine belongs to one thread at a time, and a call that finds it
 * in use by another one fails. */

#define TLS_ENGINE_MAX_FEED (64 * 1024)
#define TLS_ENGINE_MAX_HANDSHAKE (64 * 1024)
#define TLS_ENGINE_MAX_PLAIN (128 * 1024)
#define TLS_ENGINE_MAX_OUT (256 * 1024)
/* More than a TLS record adds to its plain bytes. */
#define TLS_ENGINE_RECORD_ROOM 256
#define TLS_ENGINE_RECORD_BYTES (16 * 1024)
/* A peer may renew its keys, but not keep the engine busy with nothing else. */
#define TLS_ENGINE_MAX_IDLE_MESSAGES 32
#define TLS_ENGINE_MAX_KEY_FILE (64 * 1024)
#define TLS_ENGINE_SLOT_BITS 20

enum { TLS_KIND_NONE = 0, TLS_KIND_CONFIG = 1, TLS_KIND_ENGINE = 2 };
enum { TLS_HANDSHAKING = 0, TLS_OPEN = 1, TLS_CLOSING = 2, TLS_CLOSED = 3, TLS_FAILED = 4 };
/* Codes of config_failure in engine.spl. */
enum { TLS_BAD_CERT = -2, TLS_BAD_KEY = -3, TLS_BAD_TRUST = -4, TLS_BAD_NAME = -5,
       TLS_BAD_ALPN = -6, TLS_NO_MEMORY = -7, TLS_KEY_MISMATCH = -8 };

typedef struct TlsEngineConfig {
    int refs; /* under the table lock: its handle and its engines */
    SSL_CTX *ctx;
    int is_server;
    char *server_name;
    uint8_t *alpn;
    size_t alpn_len;
} TlsEngineConfig;

typedef struct TlsEngine {
    TlsEngineConfig *config;
    SSL *ssl;
    BIO *in; /* both owned by ssl */
    BIO *out;
    int state;
    int opened;
    int closed_by_us;
    int peer_closed;
    int input_ended;
    int alert;
    size_t handshake_bytes;
    int idle_messages; /* handshake messages since the last data, once open */
    uint8_t *plain;
    size_t plain_at, plain_end, plain_cap;
    char reason[160]; /* of the last call when that failed, else empty */
} TlsEngine;

typedef struct TlsSlot {
    int64_t generation;
    int kind;
    int busy;
    int doomed;
    int64_t next_free;
    void *object;
} TlsSlot;

static pthread_mutex_t tls_slot_lock = PTHREAD_MUTEX_INITIALIZER;
static TlsSlot *tls_slots = NULL;
static int64_t tls_slot_count = 0;
static int64_t tls_slot_free = -1;

static int64_t tls_slot_insert(int kind, void *object) {
    int64_t handle = -1;
    pthread_mutex_lock(&tls_slot_lock);
    if (tls_slot_free < 0 && tls_slot_count < ((int64_t)1 << TLS_ENGINE_SLOT_BITS)) {
        int64_t count = tls_slot_count ? tls_slot_count * 2 : 64;
        TlsSlot *grown = (TlsSlot *)realloc(tls_slots, (size_t)count * sizeof(TlsSlot));
        if (grown) {
            memset(grown + tls_slot_count, 0, (size_t)(count - tls_slot_count) * sizeof(TlsSlot));
            for (int64_t i = count - 1; i >= tls_slot_count; --i) {
                grown[i].next_free = tls_slot_free;
                tls_slot_free = i;
            }
            tls_slots = grown;
            tls_slot_count = count;
        }
    }
    if (tls_slot_free >= 0) {
        int64_t index = tls_slot_free;
        TlsSlot *slot = &tls_slots[index];
        tls_slot_free = slot->next_free;
        slot->generation++;
        slot->kind = kind;
        slot->busy = 0;
        slot->doomed = 0;
        slot->object = object;
        handle = (slot->generation << TLS_ENGINE_SLOT_BITS) | index;
    }
    pthread_mutex_unlock(&tls_slot_lock);
    return handle;
}

/* Under the table lock. */
static TlsSlot *tls_slot_find(int64_t handle, int kind) {
    int64_t index = handle & (((int64_t)1 << TLS_ENGINE_SLOT_BITS) - 1);
    if (handle <= 0 || index >= tls_slot_count) return NULL;
    TlsSlot *slot = &tls_slots[index];
    if (slot->kind != kind || slot->generation != handle >> TLS_ENGINE_SLOT_BITS || slot->doomed) return NULL;
    return slot;
}

/* Under the table lock. */
static void tls_slot_clear(TlsSlot *slot) {
    slot->kind = TLS_KIND_NONE;
    slot->object = NULL;
    slot->next_free = tls_slot_free;
    tls_slot_free = slot - tls_slots;
}

static void tls_config_unref(TlsEngineConfig *config) {
    pthread_mutex_lock(&tls_slot_lock);
    int left = --config->refs;
    pthread_mutex_unlock(&tls_slot_lock);
    if (left > 0) return;
    SSL_CTX_free(config->ctx); /* wipes the private key */
    free(config->server_name);
    free(config->alpn);
    free(config);
}

static void tls_plain_drop(TlsEngine *engine) {
    if (engine->plain) OPENSSL_clear_free(engine->plain, engine->plain_cap);
    engine->plain = NULL;
    engine->plain_at = engine->plain_end = engine->plain_cap = 0;
}

static void tls_engine_destroy(TlsEngine *engine) {
    tls_plain_drop(engine);
    SSL_free(engine->ssl);
    tls_config_unref(engine->config);
    free(engine);
}

static TlsEngine *tls_engine_acquire(int64_t handle) {
    TlsEngine *engine = NULL;
    pthread_mutex_lock(&tls_slot_lock);
    TlsSlot *slot = tls_slot_find(handle, TLS_KIND_ENGINE);
    if (slot && !slot->busy) {
        slot->busy = 1;
        engine = (TlsEngine *)slot->object;
    }
    pthread_mutex_unlock(&tls_slot_lock);
    return engine;
}

static void tls_engine_release(int64_t handle, TlsEngine *engine) {
    pthread_mutex_lock(&tls_slot_lock);
    TlsSlot *slot = &tls_slots[handle & (((int64_t)1 << TLS_ENGINE_SLOT_BITS) - 1)];
    int doomed = slot->doomed;
    slot->busy = 0;
    if (doomed) tls_slot_clear(slot);
    pthread_mutex_unlock(&tls_slot_lock);
    if (doomed) tls_engine_destroy(engine);
}

/* An engine for a call that can fail; forgets why an earlier one did. */
static TlsEngine *tls_engine_begin(int64_t handle) {
    TlsEngine *engine = tls_engine_acquire(handle);
    if (engine && engine->state != TLS_FAILED) engine->reason[0] = '\0';
    ERR_clear_error();
    return engine;
}

static void tls_engine_because(TlsEngine *engine, const char *reason) {
    snprintf(engine->reason, sizeof(engine->reason), "%s", reason);
}

static void tls_engine_fail(TlsEngine *engine, const char *reason) {
    engine->state = TLS_FAILED;
    tls_engine_because(engine, reason);
    tls_plain_drop(engine);
}

/* After an OpenSSL call failed. The texts are OpenSSL's own constants. */
static void tls_engine_fail_ssl(TlsEngine *engine) {
    unsigned long code = ERR_peek_last_error();
    long verified = SSL_get_verify_result(engine->ssl);
    const char *text = verified != X509_V_OK ? X509_verify_cert_error_string(verified)
                                             : (code ? ERR_reason_error_string(code) : NULL);
    ERR_clear_error();
    tls_engine_fail(engine, text ? text : "TLS protocol error");
}

static void tls_engine_info(const SSL *ssl, int where, int value) {
    TlsEngine *engine = (TlsEngine *)SSL_get_app_data(ssl);
    if (!engine || !(where & SSL_CB_ALERT)) return;
    /* Only a fatal alert explains a failure. */
    if ((value >> 8) == SSL3_AL_FATAL) engine->alert = value & 0xff;
}

static void tls_engine_message(int writing, int version, int type, const void *bytes, size_t len, SSL *ssl, void *arg) {
    TlsEngine *engine = (TlsEngine *)SSL_get_app_data(ssl);
    (void)version; (void)bytes; (void)len; (void)arg;
    if (engine && engine->opened && !writing && type == SSL3_RT_HANDSHAKE) engine->idle_messages++;
}

static int tls_engine_choose_alpn(SSL *ssl, const unsigned char **out, unsigned char *out_len,
                                  const unsigned char *offered, unsigned int offered_len, void *arg) {
    TlsEngineConfig *config = (TlsEngineConfig *)arg;
    unsigned char *chosen = NULL;
    (void)ssl;
    if (SSL_select_next_proto(&chosen, out_len, config->alpn, (unsigned int)config->alpn_len,
                              offered, offered_len) != OPENSSL_NPN_NEGOTIATED) {
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    }
    *out = chosen;
    return SSL_TLSEXT_ERR_OK;
}

static int tls_host_name_ok(const char *name, size_t len) {
    if (len == 0 || len > 253) return 0;
    for (size_t i = 0; i < len; ++i) {
        char c = name[i];
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
              c == '.' || c == '-' || c == '_')) return 0;
    }
    return 1;
}

/* A name that is no host name at all is refused here, so sni() has no control
 * bytes and is valid text. */
static int tls_engine_check_sni(SSL *ssl, int *alert, void *arg) {
    const char *name = SSL_get_servername(ssl, TLSEXT_NAMETYPE_host_name);
    (void)arg;
    if (!name) return SSL_TLSEXT_ERR_NOACK;
    if (tls_host_name_ok(name, strlen(name))) return SSL_TLSEXT_ERR_OK;
    *alert = SSL_AD_UNRECOGNIZED_NAME;
    return SSL_TLSEXT_ERR_ALERT_FATAL;
}

/* An encrypted key file fails; OpenSSL would otherwise ask the terminal. */
static int tls_no_passphrase(char *buffer, int size, int writing, void *arg) {
    (void)buffer; (void)size; (void)writing; (void)arg;
    return -1;
}

static uint8_t *tls_copy_bytes(int64_t value, int64_t len) {
    uint8_t *copy = (uint8_t *)malloc(len > 0 ? (size_t)len : 1);
    /* ponytail: one call per byte, right for both layouts of a [u8]; a packed
     * copy belongs in runtime_native.c when this shows in a profile. */
    for (int64_t i = 0; copy && i < len; ++i) {
        copy[i] = (uint8_t)rt_bytes_u8_at((SplArray *)(uintptr_t)value, i);
    }
    return copy;
}

static int tls_alpn_ok(const uint8_t *wire, int64_t len) {
    int64_t at = 0;
    while (at < len) {
        if (wire[at] == 0) return 0;
        at += 1 + wire[at];
    }
    return at == len;
}

static EVP_PKEY *tls_read_private_key(const char *path) {
    struct stat info;
    EVP_PKEY *key = NULL;
    uint8_t *bytes = NULL;
    size_t size = 0, got = 0;
    /* O_NONBLOCK: a FIFO must not hang the open. */
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return NULL;
    if (fstat(fd, &info) == 0 && S_ISREG(info.st_mode) &&
        (info.st_uid == geteuid() || info.st_uid == 0) && (info.st_mode & 077) == 0 &&
        info.st_size > 0 && info.st_size <= TLS_ENGINE_MAX_KEY_FILE) {
        size = (size_t)info.st_size;
        bytes = (uint8_t *)OPENSSL_malloc(size);
    }
    while (bytes && got < size) {
        ssize_t n = read(fd, bytes + got, size - got);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        got += (size_t)n;
    }
    close(fd);
    if (bytes && got == size) {
        BIO *memory = BIO_new_mem_buf(bytes, (int)size);
        if (memory) key = PEM_read_bio_PrivateKey(memory, NULL, tls_no_passphrase, NULL);
        BIO_free(memory);
    }
    if (bytes) OPENSSL_clear_free(bytes, size);
    return key;
}

/* Takes over `ctx`, `server_name` and `alpn`, also when it fails. */
static int64_t tls_config_insert(SSL_CTX *ctx, int is_server, char *server_name,
                                 uint8_t *alpn, int64_t alpn_len, int64_t code) {
    TlsEngineConfig *config = code == 0 ? (TlsEngineConfig *)calloc(1, sizeof(*config)) : NULL;
    ERR_clear_error();
    if (!config) {
        SSL_CTX_free(ctx);
        free(server_name);
        free(alpn);
        return code ? code : TLS_NO_MEMORY;
    }
    config->refs = 1;
    config->ctx = ctx;
    config->is_server = is_server;
    config->server_name = server_name;
    config->alpn = alpn;
    config->alpn_len = (size_t)alpn_len;
    if (is_server) SSL_CTX_set_alpn_select_cb(ctx, tls_engine_choose_alpn, config);
    int64_t handle = tls_slot_insert(TLS_KIND_CONFIG, config);
    if (handle > 0) return handle;
    tls_config_unref(config);
    return TLS_NO_MEMORY;
}

static SSL_CTX *tls_engine_ctx(const SSL_METHOD *method) {
    SSL_CTX *ctx = SSL_CTX_new(method);
    if (!ctx) return NULL;
    SSL_CTX_set_security_level(ctx, 2);
    SSL_CTX_set_options(ctx, SSL_OP_NO_RENEGOTIATION | SSL_OP_NO_COMPRESSION | SSL_OP_NO_TICKET);
    SSL_CTX_set_session_cache_mode(ctx, SSL_SESS_CACHE_OFF);
    SSL_CTX_set_mode(ctx, SSL_MODE_RELEASE_BUFFERS);
    SSL_CTX_set_info_callback(ctx, tls_engine_info);
    SSL_CTX_set_msg_callback(ctx, tls_engine_message);
    SSL_CTX_set_default_passwd_cb(ctx, tls_no_passphrase);
    if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_num_tickets(ctx, 0) != 1 ||
        SSL_CTX_set_cipher_list(ctx, "ECDHE+AESGCM:ECDHE+CHACHA20") != 1) {
        SSL_CTX_free(ctx);
        return NULL;
    }
    return ctx;
}

/* The ALPN list as a C copy; -6 when it is not one. */
static int64_t tls_copy_alpn(int64_t alpn, uint8_t **copy, int64_t *len) {
    *len = rt_array_len((SplArray *)(uintptr_t)alpn);
    if (*len < 0 || *len > 65535) return TLS_BAD_ALPN;
    *copy = tls_copy_bytes(alpn, *len);
    if (!*copy) return TLS_NO_MEMORY;
    return tls_alpn_ok(*copy, *len) ? 0 : TLS_BAD_ALPN;
}

int64_t rt_tls_engine_config_server(int64_t cert_path, int64_t key_path, int64_t alpn) {
    char *cert_file = simple_tls_copy_text(cert_path, PATH_MAX);
    char *key_file = simple_tls_copy_text(key_path, PATH_MAX);
    uint8_t *protocols = NULL;
    int64_t protocols_len = 0;
    EVP_PKEY *key = NULL;
    int64_t code = tls_copy_alpn(alpn, &protocols, &protocols_len);
    SSL_CTX *ctx = tls_engine_ctx(TLS_server_method());
    if (code == 0 && protocols_len == 0) code = TLS_BAD_ALPN;
    if (code == 0 && !ctx) code = TLS_NO_MEMORY;
    if (code == 0 && (!cert_file || SSL_CTX_use_certificate_chain_file(ctx, cert_file) != 1)) code = TLS_BAD_CERT;
    if (code == 0 && (!key_file || !(key = tls_read_private_key(key_file)))) code = TLS_BAD_KEY;
    if (code == 0 && (SSL_CTX_use_PrivateKey(ctx, key) != 1 || SSL_CTX_check_private_key(ctx) != 1)) {
        code = TLS_KEY_MISMATCH;
    }
    EVP_PKEY_free(key);
    free(cert_file);
    free(key_file);
    if (code == 0) SSL_CTX_set_tlsext_servername_callback(ctx, tls_engine_check_sni);
    return tls_config_insert(ctx, 1, NULL, protocols, protocols_len, code);
}

int64_t rt_tls_engine_config_client(int64_t trust_path, int64_t server_name, int64_t alpn) {
    char *trust_file = simple_tls_copy_text(trust_path, PATH_MAX);
    char *name = simple_tls_copy_text(server_name, 253);
    uint8_t *protocols = NULL;
    int64_t protocols_len = 0;
    struct in6_addr ipv6;
    int64_t code = tls_copy_alpn(alpn, &protocols, &protocols_len);
    SSL_CTX *ctx = tls_engine_ctx(TLS_client_method());
    if (code == 0 && !ctx) code = TLS_NO_MEMORY;
    if (code == 0 && (!trust_file || SSL_CTX_load_verify_locations(ctx, trust_file, NULL) != 1)) code = TLS_BAD_TRUST;
    if (code == 0 && (!name || (!tls_host_name_ok(name, strlen(name)) && inet_pton(AF_INET6, name, &ipv6) != 1))) {
        code = TLS_BAD_NAME;
    }
    /* This one returns 0 for success. */
    if (code == 0 && protocols_len > 0 &&
        SSL_CTX_set_alpn_protos(ctx, protocols, (unsigned int)protocols_len) != 0) code = TLS_NO_MEMORY;
    if (code == 0) SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    free(trust_file);
    return tls_config_insert(ctx, 0, name, protocols, protocols_len, code);
}

int8_t rt_tls_engine_config_free(int64_t handle) {
    TlsEngineConfig *config = NULL;
    pthread_mutex_lock(&tls_slot_lock);
    TlsSlot *slot = tls_slot_find(handle, TLS_KIND_CONFIG);
    if (slot) {
        config = (TlsEngineConfig *)slot->object;
        tls_slot_clear(slot);
    }
    pthread_mutex_unlock(&tls_slot_lock);
    if (config) tls_config_unref(config);
    return config != NULL;
}

static void tls_engine_handshake(TlsEngine *engine) {
    int done = SSL_do_handshake(engine->ssl);
    if (done == 1) {
        engine->state = TLS_OPEN;
        engine->opened = 1;
    } else if (SSL_get_error(engine->ssl, done) != SSL_ERROR_WANT_READ) {
        tls_engine_fail_ssl(engine);
    }
}

/* The peer has closed: Closing while its bytes wait, then Closed. */
static void tls_engine_finish_peer(TlsEngine *engine) {
    if (engine->state == TLS_CLOSING && engine->peer_closed && engine->plain_at == engine->plain_end) {
        engine->state = TLS_CLOSED;
    }
}

static int tls_plain_append(TlsEngine *engine, const uint8_t *bytes, size_t len) {
    size_t held = engine->plain_end - engine->plain_at;
    if (held + len > TLS_ENGINE_MAX_PLAIN) {
        tls_engine_fail(engine, "too much input that nobody reads");
        return 0;
    }
    if (engine->plain_end + len > engine->plain_cap) {
        size_t cap = 16 * 1024;
        while (cap < held + len) cap *= 2;
        uint8_t *grown = (uint8_t *)OPENSSL_malloc(cap);
        if (!grown) {
            tls_engine_fail(engine, "no memory");
            return 0;
        }
        if (held) memcpy(grown, engine->plain + engine->plain_at, held);
        tls_plain_drop(engine);
        engine->plain = grown;
        engine->plain_cap = cap;
        engine->plain_end = held;
    }
    memcpy(engine->plain + engine->plain_end, bytes, len);
    engine->plain_end += len;
    return 1;
}

/* Works off everything that OpenSSL can work off now. */
static void tls_engine_advance(TlsEngine *engine) {
    uint8_t record[TLS_ENGINE_RECORD_BYTES];
    size_t used = 0;
    if (engine->state == TLS_HANDSHAKING) tls_engine_handshake(engine);
    while ((engine->state == TLS_OPEN || engine->state == TLS_CLOSING) && !engine->peer_closed) {
        size_t got = 0;
        int read = SSL_read_ex(engine->ssl, record, sizeof(record), &got);
        if (engine->idle_messages > TLS_ENGINE_MAX_IDLE_MESSAGES) {
            tls_engine_fail(engine, "too many handshake messages without data");
            break;
        }
        if (read == 1) {
            engine->idle_messages = 0;
            if (got > used) used = got;
            /* After our close the peer's bytes no longer count. */
            if (engine->state == TLS_OPEN) tls_plain_append(engine, record, got);
            continue;
        }
        int error = SSL_get_error(engine->ssl, 0);
        if (error == SSL_ERROR_WANT_READ) break;
        if (error != SSL_ERROR_ZERO_RETURN) {
            tls_engine_fail_ssl(engine);
            break;
        }
        engine->peer_closed = 1;
        if (engine->state == TLS_OPEN) {
            /* TLS 1.2 demands the answer at once. */
            (void)SSL_shutdown(engine->ssl);
            engine->state = TLS_CLOSING;
        }
    }
    OPENSSL_cleanse(record, used);
    tls_engine_finish_peer(engine);
    if (engine->state != TLS_FAILED && BIO_ctrl_pending(engine->out) > TLS_ENGINE_MAX_OUT) {
        (void)BIO_reset(engine->out);
        tls_engine_fail(engine, "too much output that nobody takes");
    }
}

int64_t rt_tls_engine_new(int64_t config_handle) {
    TlsEngineConfig *config = NULL;
    pthread_mutex_lock(&tls_slot_lock);
    TlsSlot *slot = tls_slot_find(config_handle, TLS_KIND_CONFIG);
    if (slot) {
        config = (TlsEngineConfig *)slot->object;
        config->refs++;
    }
    pthread_mutex_unlock(&tls_slot_lock);
    if (!config) return -1;
    ERR_clear_error();
    TlsEngine *engine = (TlsEngine *)calloc(1, sizeof(*engine));
    SSL *ssl = SSL_new(config->ctx);
    BIO *in = BIO_new(BIO_s_mem());
    BIO *out = BIO_new(BIO_s_mem());
    if (!engine || !ssl || !in || !out ||
        (!config->is_server && !simple_tls_identity(ssl, config->server_name))) {
        free(engine);
        SSL_free(ssl);
        BIO_free(in);
        BIO_free(out);
        tls_config_unref(config);
        ERR_clear_error();
        return -1;
    }
    SSL_set_bio(ssl, in, out);
    SSL_set_app_data(ssl, engine);
    engine->config = config;
    engine->ssl = ssl;
    engine->in = in;
    engine->out = out;
    engine->alert = -1;
    if (config->is_server) {
        SSL_set_accept_state(ssl);
    } else {
        SSL_set_connect_state(ssl);
        tls_engine_handshake(engine); /* writes the ClientHello */
    }
    int64_t handle = engine->state == TLS_FAILED ? -1 : tls_slot_insert(TLS_KIND_ENGINE, engine);
    if (handle <= 0) {
        tls_engine_destroy(engine);
        return -1;
    }
    return handle;
}

int8_t rt_tls_engine_free(int64_t handle) {
    TlsEngine *engine = NULL;
    pthread_mutex_lock(&tls_slot_lock);
    TlsSlot *slot = tls_slot_find(handle, TLS_KIND_ENGINE);
    if (slot && slot->busy) {
        slot->doomed = 1; /* the call that uses it now frees it */
    } else if (slot) {
        engine = (TlsEngine *)slot->object;
        tls_slot_clear(slot);
    }
    pthread_mutex_unlock(&tls_slot_lock);
    if (engine) tls_engine_destroy(engine);
    return slot != NULL;
}

int64_t rt_tls_engine_feed(int64_t handle, int64_t cipher) {
    int64_t len = rt_array_len((SplArray *)(uintptr_t)cipher);
    TlsEngine *engine = tls_engine_begin(handle);
    int64_t result = -1;
    if (!engine) return -1;
    if (engine->state == TLS_FAILED) {
        /* the reason stands */
    } else if (len < 0 || len > TLS_ENGINE_MAX_FEED) {
        tls_engine_fail(engine, "more than 64 KiB in one feed");
    } else if (engine->input_ended) {
        tls_engine_because(engine, "input after the end of input");
    } else {
        uint8_t *bytes = tls_copy_bytes(cipher, len);
        int64_t at = 0;
        if (!bytes) tls_engine_fail(engine, "no memory");
        /* In pieces: the part of the input that belongs to the handshake is
         * counted, and OpenSSL never holds more than a record. */
        while (at < len && engine->state != TLS_FAILED && engine->state != TLS_CLOSED && !engine->peer_closed) {
            int piece = (int)(len - at > 4096 ? 4096 : len - at);
            if (BIO_write(engine->in, bytes + at, piece) != piece) {
                tls_engine_fail(engine, "no memory");
                break;
            }
            at += piece;
            tls_engine_advance(engine);
            if (engine->state == TLS_HANDSHAKING) {
                engine->handshake_bytes += (size_t)piece;
                if (engine->handshake_bytes > TLS_ENGINE_MAX_HANDSHAKE) {
                    tls_engine_fail(engine, "handshake longer than 64 KiB");
                }
            }
        }
        free(bytes);
        if (engine->state != TLS_FAILED) result = len;
    }
    tls_engine_release(handle, engine);
    return result;
}

int64_t rt_tls_engine_take(int64_t handle) {
    TlsEngine *engine = tls_engine_acquire(handle);
    BUF_MEM *pending = NULL;
    if (!engine) return rt_value_nil();
    BIO_get_mem_ptr(engine->out, &pending);
    /* A memory BIO reads by moving data and length, so these are the rest. */
    int64_t result = pending && pending->length > 0
        ? rt_bytes_from_raw((int64_t)(uintptr_t)pending->data, (int64_t)pending->length)
        : rt_bytes_from_raw(0, 0);
    /* An idle connection must not keep the room of its largest answer. */
    BIO *fresh = pending && pending->max > 32 * 1024 ? BIO_new(BIO_s_mem()) : NULL;
    if (fresh) {
        SSL_set0_wbio(engine->ssl, fresh);
        engine->out = fresh;
    } else {
        (void)BIO_reset(engine->out);
    }
    tls_engine_release(handle, engine);
    return result;
}

int64_t rt_tls_engine_read(int64_t handle, int64_t max_bytes) {
    TlsEngine *engine = tls_engine_begin(handle);
    int64_t result = rt_value_nil();
    if (!engine) return result;
    if (engine->state == TLS_FAILED) {
        /* the reason stands */
    } else if (max_bytes <= 0) {
        tls_engine_because(engine, "reading needs room for at least one byte");
    } else if (engine->closed_by_us) {
        tls_engine_because(engine, "closed by this side");
    } else {
        size_t held = engine->plain_end - engine->plain_at;
        size_t count = (uint64_t)max_bytes < held ? (size_t)max_bytes : held;
        result = count ? rt_bytes_from_raw((int64_t)(uintptr_t)(engine->plain + engine->plain_at), (int64_t)count)
                       : rt_bytes_from_raw(0, 0);
        engine->plain_at += count;
        if (engine->plain_at == engine->plain_end) tls_plain_drop(engine);
        tls_engine_finish_peer(engine);
    }
    tls_engine_release(handle, engine);
    return result;
}

int64_t rt_tls_engine_write(int64_t handle, int64_t plain) {
    int64_t len = rt_array_len((SplArray *)(uintptr_t)plain);
    TlsEngine *engine = tls_engine_begin(handle);
    int64_t taken = -1;
    if (!engine) return -1;
    if (engine->state == TLS_FAILED) {
        /* the reason stands */
    } else if (len < 0) {
        tls_engine_because(engine, "nothing to write");
    } else if (engine->state == TLS_HANDSHAKING) {
        taken = 0;
    } else if (engine->state != TLS_OPEN) {
        tls_engine_because(engine, engine->closed_by_us ? "closed by this side" : "closed by the peer");
    } else {
        int64_t want = len > TLS_ENGINE_MAX_OUT ? TLS_ENGINE_MAX_OUT : len;
        uint8_t *bytes = tls_copy_bytes(plain, want);
        taken = 0;
        if (!bytes) tls_engine_fail(engine, "no memory");
        while (bytes && taken < want) {
            int64_t room = TLS_ENGINE_MAX_OUT - TLS_ENGINE_RECORD_ROOM - (int64_t)BIO_ctrl_pending(engine->out);
            int64_t piece = want - taken;
            if (piece > TLS_ENGINE_RECORD_BYTES) piece = TLS_ENGINE_RECORD_BYTES;
            if (piece > room) piece = room;
            if (piece <= 0) break;
            if (SSL_write(engine->ssl, bytes + taken, (int)piece) != (int)piece) {
                tls_engine_fail_ssl(engine);
                break;
            }
            taken += piece;
        }
        if (bytes) {
            OPENSSL_cleanse(bytes, (size_t)want);
            free(bytes);
        }
        if (engine->state == TLS_FAILED) taken = -1;
    }
    tls_engine_release(handle, engine);
    return taken;
}

int8_t rt_tls_engine_finish(int64_t handle, int64_t what) {
    TlsEngine *engine = tls_engine_begin(handle);
    if (!engine) return 0;
    if (engine->state == TLS_FAILED) {
        /* the reason stands */
    } else if (what == 0) {
        if (engine->state == TLS_HANDSHAKING) {
            engine->closed_by_us = 1;
            engine->state = TLS_CLOSED;
        } else if (engine->state == TLS_OPEN) {
            engine->closed_by_us = 1;
            tls_plain_drop(engine);
            if (SSL_shutdown(engine->ssl) < 0) {
                tls_engine_fail_ssl(engine);
            } else {
                engine->state = TLS_CLOSING;
            }
        } else if (engine->state == TLS_CLOSING && engine->peer_closed) {
            /* The owner does not want what the peer sent before its close. */
            engine->closed_by_us = 1;
            tls_plain_drop(engine);
            engine->state = TLS_CLOSED;
        }
    } else if (what == 1) {
        engine->input_ended = 1;
        if (engine->state == TLS_CLOSING && !engine->peer_closed) engine->state = TLS_CLOSED;
        if (engine->state != TLS_CLOSED && !engine->peer_closed) {
            tls_engine_fail(engine, "the stream ended without close_notify");
        }
    } else {
        tls_engine_because(engine, "unknown request");
        tls_engine_release(handle, engine);
        return 0;
    }
    int8_t result = engine->state != TLS_FAILED;
    tls_engine_release(handle, engine);
    return result;
}

int64_t rt_tls_engine_number(int64_t handle, int64_t what) {
    TlsEngine *engine = tls_engine_acquire(handle);
    int64_t result = -1;
    if (!engine) return -1;
    int unread = engine->plain_end > engine->plain_at;
    switch (what) {
    case 0: result = engine->state; break;
    case 1: result = engine->state == TLS_FAILED ? engine->alert : -1; break;
    case 2:
        if (BIO_ctrl_pending(engine->out) > 0) result = 1;
        else if (unread || engine->state == TLS_CLOSED || engine->state == TLS_FAILED) result = 0;
        else result = 2;
        break;
    case 3: result = engine->opened ? SSL_version(engine->ssl) : -1; break;
    /* Stays true once it is: it is read after the call that saw the end. */
    case 4: result = engine->state == TLS_CLOSED && !engine->closed_by_us; break;
    default: break;
    }
    tls_engine_release(handle, engine);
    return result;
}

int64_t rt_tls_engine_name(int64_t handle, int64_t what) {
    TlsEngine *engine = tls_engine_acquire(handle);
    const char *text = "";
    size_t len = 0;
    if (!engine) return rt_value_nil();
    if (what == 0 && engine->opened) {
        const unsigned char *alpn = NULL;
        unsigned int alpn_len = 0;
        SSL_get0_alpn_selected(engine->ssl, &alpn, &alpn_len);
        if (alpn) {
            text = (const char *)alpn;
            len = alpn_len;
        }
    } else if (what != 0) {
        if (what == 1) text = SSL_get_servername(engine->ssl, TLSEXT_NAMETYPE_host_name);
        if (what == 2 && engine->opened) text = SSL_get_cipher_name(engine->ssl);
        if (what == 3) text = engine->reason;
        if (!text || (what == 1 && !tls_host_name_ok(text, strlen(text)))) text = "";
        len = strlen(text);
    }
    int64_t result = what < 0 || what > 3 ? rt_value_nil() : rt_string_new((const uint8_t *)text, (uint64_t)len);
    tls_engine_release(handle, engine);
    return result;
}


#else

int64_t rt_tls_client_connect(int64_t host, int64_t port) {
    (void)host; (void)port; return -1;
}
int64_t rt_tls_client_connect_with_sni(int64_t host, int64_t port, int64_t server_name) {
    (void)host; (void)port; (void)server_name; return -1;
}
int64_t rt_tls_client_connect_address_with_sni_timeout(int64_t address, int64_t port, int64_t server_name, int64_t timeout_ms) {
    (void)address; (void)port; (void)server_name; (void)timeout_ms; return -1;
}
int64_t rt_tls_client_upgrade_tcp(int64_t tcp_fd, int64_t server_name) {
    (void)tcp_fd; (void)server_name; return -1;
}
int64_t rt_tls_client_write(int64_t handle, int64_t data) {
    (void)handle; (void)data; return -1;
}
int64_t rt_tls_client_write_timeout(int64_t handle, int64_t data, int64_t timeout_ms) {
    (void)handle; (void)data; (void)timeout_ms; return -1;
}
int64_t rt_tls_client_read(int64_t handle, int64_t max_bytes) {
    (void)handle; (void)max_bytes; return rt_string_new(NULL, 0);
}
int64_t rt_tls_client_read_timeout(int64_t handle, int64_t max_bytes, int64_t timeout_ms) {
    (void)handle; (void)max_bytes; (void)timeout_ms; return rt_string_new(NULL, 0);
}
int64_t rt_tls_client_read_checked(int64_t handle, int64_t max_bytes) {
    (void)handle; (void)max_bytes; return rt_value_nil();
}
int64_t rt_tls_client_read_timeout_checked(int64_t handle, int64_t max_bytes, int64_t timeout_ms) {
    (void)handle; (void)max_bytes; (void)timeout_ms; return rt_value_nil();
}
int64_t rt_tls_client_read_bytes_timeout_checked(int64_t handle, int64_t max_bytes, int64_t timeout_ms) {
    (void)handle; (void)max_bytes; (void)timeout_ms; return rt_value_nil();
}
int64_t rt_tls_get_protocol_version(int64_t handle) {
    (void)handle; return rt_string_new(NULL, 0);
}
int64_t rt_tls_get_cipher_suite(int64_t handle) {
    (void)handle; return rt_value_nil();
}
int64_t rt_tls_get_negotiated_alpn(int64_t handle) {
    (void)handle; return rt_value_nil();
}
int64_t rt_tls_is_handshake_complete(int64_t handle) {
    (void)handle; return rt_value_nil();
}
int8_t rt_tls_client_close(int64_t handle) {
    (void)handle; return 0;
}
int64_t rt_net_https_openssl_local_probe(void) { return -1; }

/* TLS engine: not available. Every call is a failure, never an empty success. */
int64_t rt_tls_engine_config_server(int64_t cert_path, int64_t key_path, int64_t alpn) {
    (void)cert_path; (void)key_path; (void)alpn; return -1;
}
int64_t rt_tls_engine_config_client(int64_t trust_path, int64_t server_name, int64_t alpn) {
    (void)trust_path; (void)server_name; (void)alpn; return -1;
}
int8_t rt_tls_engine_config_free(int64_t handle) { (void)handle; return 0; }
int64_t rt_tls_engine_new(int64_t config_handle) { (void)config_handle; return -1; }
int8_t rt_tls_engine_free(int64_t handle) { (void)handle; return 0; }
int64_t rt_tls_engine_feed(int64_t handle, int64_t cipher) { (void)handle; (void)cipher; return -1; }
int64_t rt_tls_engine_take(int64_t handle) { (void)handle; return rt_value_nil(); }
int64_t rt_tls_engine_read(int64_t handle, int64_t max_bytes) { (void)handle; (void)max_bytes; return rt_value_nil(); }
int64_t rt_tls_engine_write(int64_t handle, int64_t plain) { (void)handle; (void)plain; return -1; }
int8_t rt_tls_engine_finish(int64_t handle, int64_t what) { (void)handle; (void)what; return 0; }
int64_t rt_tls_engine_number(int64_t handle, int64_t what) { (void)handle; (void)what; return -1; }
int64_t rt_tls_engine_name(int64_t handle, int64_t what) { (void)handle; (void)what; return rt_value_nil(); }

#endif

/* Core bootstrap OpenSSL TLS supplement supports client connections only;
 * fail-closed server ABI stubs preserve link compatibility on native targets. */
int64_t rt_tls_server_create(int64_t port, int64_t cert_path, int64_t key_path) {
    (void)port; (void)cert_path; (void)key_path; return -1;
}
int64_t rt_tls_server_create_on(int64_t bind_host, int64_t port, int64_t cert_path, int64_t key_path) {
    (void)bind_host; (void)port; (void)cert_path; (void)key_path; return -1;
}
int64_t rt_tls_server_create_from_der(int64_t port, int64_t cert_der, int64_t key_der) {
    (void)port; (void)cert_der; (void)key_der; return -1;
}
int64_t rt_tls_server_accept(int64_t server) {
    (void)server; return -1;
}
int64_t rt_tls_server_upgrade_tcp(int64_t server, int64_t tcp_fd) {
    (void)server; (void)tcp_fd; return -1;
}
int64_t rt_tls_server_write(int64_t conn, int64_t data) {
    (void)conn; (void)data; return -1;
}
int64_t rt_tls_server_write_bytes(int64_t conn, int64_t data) {
    (void)conn; (void)data; return -1;
}
int64_t rt_tls_server_read_checked(int64_t conn, int64_t max_bytes) {
    (void)conn; (void)max_bytes; return rt_value_nil();
}
int8_t rt_tls_server_close_connection(int64_t conn) {
    (void)conn; return 0;
}
int8_t rt_tls_server_shutdown(int64_t server) {
    (void)server; return 0;
}
