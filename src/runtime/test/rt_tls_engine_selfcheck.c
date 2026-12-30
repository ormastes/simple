/* The TLS engine (runtime_https_openssl_core.c) against hostile input.
 *
 *   selfcheck memory <cert> <key> [engines]   in memory, no socket
 *   selfcheck serve <cert> <key>              echo server for `openssl s_client`;
 *                                             prints its port, ends with stdin
 *
 * Driver: scripts/check/check-runtime-tls-engine.shs (ASan, UBSan, LSan). */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_tls_engine_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
#include "runtime.h"

#include <arpa/inet.h>
#include <fcntl.h>
#if defined(__linux__)
#include <malloc.h>
#endif
#include <netinet/in.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/ssl.h>
#include <poll.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

/* A sanitizer replaces malloc, and mallinfo2 then counts nothing. */
#if defined(__GLIBC__) && __GLIBC_PREREQ(2, 33) && !__has_feature(address_sanitizer)
#define MEASURE 1
#else
#define MEASURE 0
#endif
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

/* ---- stand-ins for the runtime's values ---- */

typedef struct { int64_t len; uint8_t data[]; } Value;
static _Atomic int64_t live_values = 0;
static int nil_marker;

static int64_t value_new(const void *bytes, int64_t len) {
    Value *value = (Value *)malloc(sizeof(*value) + (size_t)len + 1);
    value->len = len;
    if (len) memcpy(value->data, bytes, (size_t)len);
    value->data[len] = 0;
    live_values++;
    return (int64_t)(intptr_t)value;
}
int64_t rt_string_new(const uint8_t *bytes, uint64_t len) { return value_new(bytes, (int64_t)len); }
int64_t rt_string_len(int64_t value) { return ((Value *)(intptr_t)value)->len; }
const uint8_t *rt_string_data(int64_t value) { return ((Value *)(intptr_t)value)->data; }
int64_t rt_value_nil(void) { return (int64_t)(intptr_t)&nil_marker; }
int64_t rt_value_bool(int64_t value) { return value; }
int64_t rt_bytes_from_raw(int64_t ptr, int64_t len) { return value_new((const void *)(intptr_t)ptr, len); }
int64_t rt_array_len(SplArray *array) { return ((Value *)(void *)array)->len; }
int64_t rt_bytes_u8_at(SplArray *array, int64_t index) { return ((Value *)(void *)array)->data[index]; }

static void drop(int64_t value) {
    if (value == rt_value_nil()) return;
    free((void *)(intptr_t)value);
    live_values--;
}

/* ---- helpers ---- */

static int failures = 0;
#define CHECK(condition) do { if (!(condition)) { failures++; \
    fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #condition); } } while (0)

typedef struct { uint8_t data[1 << 20]; int64_t len; } Wire;

static int64_t feed(int64_t engine, const void *bytes, int64_t len) {
    int64_t value = value_new(bytes, len);
    int64_t result = rt_tls_engine_feed(engine, value);
    drop(value);
    return result;
}
static int64_t put(int64_t engine, const void *bytes, int64_t len) {
    int64_t value = value_new(bytes, len);
    int64_t result = rt_tls_engine_write(engine, value);
    drop(value);
    return result;
}
static void take(int64_t engine, Wire *wire) {
    int64_t value = rt_tls_engine_take(engine);
    wire->len = 0;
    if (value == rt_value_nil()) return;
    wire->len = rt_string_len(value);
    memcpy(wire->data, rt_string_data(value), (size_t)wire->len);
    drop(value);
}
/* Bytes read, -1 for nil. */
static int64_t get(int64_t engine, void *out, int64_t max) {
    int64_t value = rt_tls_engine_read(engine, max);
    if (value == rt_value_nil()) return -1;
    int64_t len = rt_string_len(value);
    if (out) memcpy(out, rt_string_data(value), (size_t)len);
    drop(value);
    return len;
}
static int64_t state(int64_t engine) { return rt_tls_engine_number(engine, 0); }
static int64_t alert(int64_t engine) { return rt_tls_engine_number(engine, 1); }
static int64_t clean_end(int64_t engine) { return rt_tls_engine_number(engine, 4); }
static const char *name(int64_t engine, int64_t what) {
    static char text[200];
    int64_t value = rt_tls_engine_name(engine, what);
    snprintf(text, sizeof(text), "%s", value == rt_value_nil() ? "(nil)" : (const char *)rt_string_data(value));
    drop(value);
    return text;
}
static int64_t now_ms(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static const uint8_t PROTOCOLS[] = "\x02h2\x08http/1.1";
static int64_t server_config(const char *cert, const char *key) {
    int64_t a = value_new(cert, (int64_t)strlen(cert)), b = value_new(key, (int64_t)strlen(key));
    int64_t c = value_new(PROTOCOLS, sizeof(PROTOCOLS) - 1);
    int64_t config = rt_tls_engine_config_server(a, b, c);
    drop(a); drop(b); drop(c);
    return config;
}
static int64_t client_config(const char *trust, const char *host) {
    int64_t a = value_new(trust, (int64_t)strlen(trust)), b = value_new(host, (int64_t)strlen(host));
    int64_t c = value_new("", 0);
    int64_t config = rt_tls_engine_config_client(a, b, c);
    drop(a); drop(b); drop(c);
    return config;
}

static Wire wire;
static void carry(int64_t from, int64_t to) {
    take(from, &wire);
    for (int64_t at = 0; at < wire.len; at += 60000) {
        feed(to, wire.data + at, wire.len - at > 60000 ? 60000 : wire.len - at);
    }
}
static void shake(int64_t client, int64_t server) {
    for (int i = 0; i < 4; ++i) { carry(client, server); carry(server, client); }
}

/* ---- a raw OpenSSL client, which can do what an engine never does ---- */

typedef struct { SSL *ssl; BIO *in, *out; char secret[200]; } Raw;
static Raw *keyed;
static void keylog(const SSL *ssl, const char *line) {
    (void)ssl;
    if (keyed && strncmp(line, "CLIENT_TRAFFIC_SECRET_0 ", 24) == 0) {
        snprintf(keyed->secret, sizeof(keyed->secret), "%s", strrchr(line, ' ') + 1);
    }
}
static void raw_open(Raw *raw, SSL_CTX *ctx, int64_t server) {
    memset(raw, 0, sizeof(*raw));
    keyed = raw;
    raw->ssl = SSL_new(ctx);
    raw->in = BIO_new(BIO_s_mem());
    raw->out = BIO_new(BIO_s_mem());
    SSL_set_bio(raw->ssl, raw->in, raw->out);
    SSL_set_connect_state(raw->ssl);
    for (int i = 0; i < 4; ++i) {
        SSL_do_handshake(raw->ssl);
        int n = BIO_read(raw->out, wire.data, sizeof(wire.data));
        if (n > 0) feed(server, wire.data, n);
        take(server, &wire);
        if (wire.len) BIO_write(raw->in, wire.data, (int)wire.len);
    }
}

/* One TLS 1.3 application record with an empty content, number `sequence`. */
static int empty_record(const Raw *raw, uint64_t sequence, uint8_t out[22]) {
    uint8_t secret[32], key[16], iv[12];
    size_t secret_len = 0;
    int n = 0;
    if (!OPENSSL_hexstr2buf_ex(secret, sizeof(secret), &secret_len, raw->secret, '\0') || secret_len != 32) return 0;
    for (int part = 0; part < 2; ++part) {
        const char *label = part ? "tls13 iv" : "tls13 key";
        size_t want = part ? 12 : 16;
        uint8_t info[32] = {0, (uint8_t)want, (uint8_t)strlen(label)};
        memcpy(info + 3, label, strlen(label));
        EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_id(EVP_PKEY_HKDF, NULL);
        EVP_PKEY_derive_init(ctx);
        EVP_PKEY_CTX_hkdf_mode(ctx, EVP_PKEY_HKDEF_MODE_EXPAND_ONLY);
        EVP_PKEY_CTX_set_hkdf_md(ctx, EVP_sha256());
        EVP_PKEY_CTX_set1_hkdf_key(ctx, secret, 32);
        EVP_PKEY_CTX_add1_hkdf_info(ctx, info, (int)(4 + strlen(label)));
        EVP_PKEY_derive(ctx, part ? iv : key, &want);
        EVP_PKEY_CTX_free(ctx);
    }
    for (int i = 0; i < 8; ++i) iv[11 - i] ^= (uint8_t)(sequence >> (8 * i));
    const uint8_t header[5] = {23, 3, 3, 0, 17}, type = 23;
    memcpy(out, header, 5);
    EVP_CIPHER_CTX *aead = EVP_CIPHER_CTX_new();
    EVP_EncryptInit_ex(aead, EVP_aes_128_gcm(), NULL, key, iv);
    EVP_EncryptUpdate(aead, NULL, &n, header, 5);
    EVP_EncryptUpdate(aead, out + 5, &n, &type, 1);
    EVP_EncryptFinal_ex(aead, out + 6, &n);
    EVP_CIPHER_CTX_ctrl(aead, EVP_CTRL_AEAD_GET_TAG, 16, out + 6);
    EVP_CIPHER_CTX_free(aead);
    return 1;
}

static void floods(int64_t config) {
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
    SSL_CTX_set_keylog_callback(ctx, keylog);
    SSL_CTX_set_ciphersuites(ctx, "TLS_AES_128_GCM_SHA256");
    Raw raw;

    /* KeyUpdate, each asking for one in return: 32 in a row, no more. Data
     * starts the count again. From `taking` 2
     * on a byte comes after every tenth; then only the output has a limit. */
    for (int taking = 0; taking < 4; ++taking) {
        int64_t server = rt_tls_engine_new(config);
        raw_open(&raw, ctx, server);
        CHECK(state(server) == 1);
        int64_t begin = now_ms(), in = 0, out = 0;
        int sent = 0;
        while (sent < (taking >= 2 ? 100000 : 33) && state(server) == 1) {
            for (int i = 0; i < (taking >= 2 ? 1000 : 1); ++i, ++sent) {
                SSL_key_update(raw.ssl, SSL_KEY_UPDATE_REQUESTED);
                SSL_do_handshake(raw.ssl);
                if (taking >= 2 && i % 10 == 0) SSL_write(raw.ssl, "x", 1);
            }
            int n = BIO_read(raw.out, wire.data, sizeof(wire.data));
            in += n;
            if (taking < 2) CHECK(state(server) == 1);
            feed(server, wire.data, n);
            if (taking >= 2) while (get(server, NULL, 1000) > 0) {}
            if (taking == 1 || taking == 2) {
                take(server, &wire);
                out += wire.len;
            }
        }
        printf("  %d KeyUpdates, output %s: %lld bytes in, %lld out, %lld ms, state %lld \"%s\"\n", sent,
               taking == 1 || taking == 2 ? "taken" : "never taken", (long long)in, (long long)out, (long long)(now_ms() - begin),
               (long long)state(server), name(server, 3));
        CHECK(taking == 2 ? sent == 100000 && state(server) == 1 : state(server) == 4);
        CHECK(taking >= 2 || sent == 33);
        CHECK(taking != 3 || strstr(name(server, 3), "too much output"));
        SSL_free(raw.ssl);
        rt_tls_engine_free(server);
    }

    /* Empty records. */
    int64_t server = rt_tls_engine_new(config);
    raw_open(&raw, ctx, server);
    uint8_t record[22];
    int64_t begin = now_ms();
    uint64_t sent = 0;
    /* A few are allowed, which also shows that these are valid records. */
    for (; sent < 20; ++sent) {
        CHECK(empty_record(&raw, sent, record));
        CHECK(feed(server, record, 22) == 22);
    }
    CHECK(state(server) == 1);
    while (sent < 100000 && state(server) == 1) {
        for (int i = 0; i < 1000; ++i) {
            CHECK(empty_record(&raw, sent + (uint64_t)i, record));
            memcpy(wire.data + i * 22, record, 22);
        }
        feed(server, wire.data, 22000);
        sent += 1000;
    }
    printf("  %llu empty records: %lld ms, state %lld \"%s\"\n", (unsigned long long)sent,
           (long long)(now_ms() - begin), (long long)state(server), name(server, 3));
    CHECK(get(server, NULL, 10) == (state(server) == 1 ? 0 : -1));
    SSL_free(raw.ssl);
    rt_tls_engine_free(server);

    /* A renegotiation in TLS 1.2 is refused; the connection lives. */
    SSL_CTX_set_max_proto_version(ctx, TLS1_2_VERSION);
    server = rt_tls_engine_new(config);
    raw_open(&raw, ctx, server);
    CHECK(state(server) == 1 && rt_tls_engine_number(server, 3) == TLS1_2_VERSION);
    CHECK(strncmp(name(server, 2), "ECDHE-", 6) == 0);
    CHECK(SSL_renegotiate(raw.ssl) == 1);
    SSL_do_handshake(raw.ssl);
    int n = BIO_read(raw.out, wire.data, sizeof(wire.data));
    CHECK(n > 0);
    feed(server, wire.data, n);
    take(server, &wire);
    CHECK(state(server) == 1 && wire.len > 0 && wire.len < 60);
    CHECK(SSL_get_session(raw.ssl) && !SSL_SESSION_has_ticket(SSL_get0_session(raw.ssl)));
    SSL_free(raw.ssl);
    rt_tls_engine_free(server);
    SSL_CTX_free(ctx);
}

/* ---- random, cut, reordered ---- */

static uint64_t seed = 88172645463325252ull;
static uint64_t dice(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }

static void hostile(int64_t server_cfg, int64_t client_cfg, int rounds) {
    int64_t reached[5] = {0};
    int wrong = 0;
    for (int round = 0; round < rounds; ++round) {
        int64_t server = rt_tls_engine_new(server_cfg), client = rt_tls_engine_new(client_cfg);
        int64_t sides[2] = {client, server};
        int spoil = (int)(dice() % 8), touched = 0;
        for (int step = 0; step < 10; ++step) {
            int64_t from = sides[step & 1], to = sides[1 - (step & 1)];
            if (step >= 6) put(from, "hello, this is data", 19);
            take(from, &wire);
            if (step == spoil && wire.len > 0) {
                size_t at = dice() % (size_t)wire.len;
                touched = 1;
                switch (dice() % 6) {
                case 0: wire.data[at] ^= (uint8_t)(1 + dice() % 255); break;
                case 1: wire.len = (int64_t)at; break;
                case 2: for (int64_t i = (int64_t)at; i < wire.len; ++i) wire.data[i] = (uint8_t)dice(); break;
                case 3: memmove(wire.data + at, wire.data + at + 1, (size_t)wire.len - at - 1); wire.len--; break;
                case 4: { /* two halves in the wrong order */
                    static uint8_t half[sizeof(wire.data)];
                    memcpy(half, wire.data, at);
                    memmove(wire.data, wire.data + at, (size_t)wire.len - at);
                    memcpy(wire.data + wire.len - (int64_t)at, half, at);
                    break; }
                default: memmove(wire.data + wire.len, wire.data, (size_t)wire.len); wire.len *= 2; break; /* sent twice */
                }
            }
            for (int64_t at = 0; at < wire.len;) {
                int64_t piece = 1 + (int64_t)(dice() % 3000);
                if (piece > wire.len - at) piece = wire.len - at;
                feed(to, wire.data + at, piece);
                at += piece;
            }
            char got[64];
            int64_t n = get(to, got, sizeof(got));
            /* What comes out is only ever what went in. */
            if (n > 0 && (n % 19 != 0 || memcmp(got, "hello, this is data", 19) != 0)) wrong++;
        }
        rt_tls_engine_finish(server, 1);
        /* No close_notify was ever sent. */
        if (state(server) != 4 || clean_end(server) != 0) wrong++;
        if (touched) reached[state(client)]++;
        rt_tls_engine_free(server);
        rt_tls_engine_free(client);
    }
    printf("  %d spoiled connections: client open after it %lld, failed %lld, handshaking %lld; wrong results %d\n", rounds,
           (long long)reached[1], (long long)reached[4], (long long)reached[0], wrong);
    CHECK(wrong == 0);

    for (int round = 0; round < rounds; ++round) {
        int64_t engine = rt_tls_engine_new(round & 1 ? server_cfg : client_cfg);
        int64_t len = (int64_t)(dice() % 2000);
        for (int64_t i = 0; i < len; ++i) wire.data[i] = (uint8_t)dice();
        if (len > 5 && dice() % 2) memcpy(wire.data, "\x16\x03\x03\x01\x00", 5);
        feed(engine, wire.data, len);
        CHECK(state(engine) != 1 && get(engine, NULL, 9) <= 0);
        rt_tls_engine_free(engine);
    }
}

/* ---- one engine, several threads ---- */

static int64_t shared;
static void *pull(void *arg) {
    for (int i = 0; i < 20000; ++i) {
        rt_tls_engine_number(shared, 0);
        drop(rt_tls_engine_take(shared));
        drop(rt_tls_engine_read(shared, 10));
        if (arg && i == 10000) rt_tls_engine_free(shared);
    }
    return NULL;
}

static void in_memory(const char *cert, const char *key, int engines) {
    int64_t server_cfg = server_config(cert, key), client_cfg = client_config(cert, "localhost");
    CHECK(server_cfg > 0 && client_cfg > 0);
    if (failures) return;

    /* Handles of the wrong kind, numbers that are none, unknown requests. */
    const int64_t none[] = {0, -1, 1, 1 << 20, INT64_MAX, INT64_MIN, server_cfg, server_cfg + 1, server_cfg + (1 << 20)};
    for (size_t i = 0; i < sizeof(none) / sizeof(none[0]); ++i) {
        CHECK(state(none[i]) == -1 && feed(none[i], "x", 1) == -1 && put(none[i], "x", 1) == -1);
        CHECK(get(none[i], NULL, 1) == -1 && !rt_tls_engine_finish(none[i], 0) && !rt_tls_engine_free(none[i]));
        CHECK(strcmp(name(none[i], 3), "(nil)") == 0);
    }
    int64_t client = rt_tls_engine_new(client_cfg), server = rt_tls_engine_new(server_cfg);
    CHECK(rt_tls_engine_new(client) == -1 && !rt_tls_engine_config_free(client));
    CHECK(rt_tls_engine_number(client, 99) == -1 && !rt_tls_engine_finish(client, 7));
    CHECK(strcmp(name(client, 3), "unknown request") == 0 && strcmp(name(client, 9), "(nil)") == 0);
    shake(client, server);
    CHECK(state(client) == 1 && state(server) == 1);
    CHECK(strcmp(name(client, 3), "") == 0);

    /* The reason is that of the last call. */
    CHECK(get(server, NULL, 0) == -1 && strstr(name(server, 3), "at least one byte"));
    CHECK(put(server, "abc", 3) == 3 && strcmp(name(server, 3), "") == 0);
    carry(server, client);

    /* Data, close_notify and end of input at once, before anything is read. */
    CHECK(rt_tls_engine_finish(server, 0) == 1);
    carry(server, client);
    take(client, &wire); /* the answer, before anything is read */
    CHECK(wire.len > 0 && state(client) == 2 && put(client, "x", 1) == -1);
    CHECK(rt_tls_engine_finish(client, 1) == 1 && state(client) == 2);
    char got[10];
    CHECK(get(client, got, 10) == 3 && memcmp(got, "abc", 3) == 0);
    for (int i = 0; i < 3; ++i) CHECK(get(client, NULL, 10) == 0 && clean_end(client) == 1 && state(client) == 3);
    CHECK(put(client, "x", 1) == -1 && strcmp(name(client, 3), "closed by the peer") == 0);
    CHECK(get(server, NULL, 1) == -1 && clean_end(server) == 0 && strcmp(name(server, 3), "closed by this side") == 0);
    CHECK(rt_tls_engine_free(client) && rt_tls_engine_free(server) && !rt_tls_engine_free(server));

    puts("hostile:");
    hostile(server_cfg, client_cfg, engines / 5);
    puts("floods:");
    floods(server_cfg);

    /* One engine used and freed by several threads. */
    shared = rt_tls_engine_new(server_cfg);
    pthread_t threads[4];
    for (int i = 0; i < 4; ++i) pthread_create(&threads[i], NULL, pull, i ? NULL : &shared);
    for (int i = 0; i < 4; ++i) pthread_join(threads[i], NULL);
    CHECK(state(shared) == -1);

    /* What an open connection holds, and what stays after many. */
    enum { OPEN = 500 };
    static int64_t open_clients[OPEN], open_servers[OPEN];
    static uint8_t body[200000];
#if MEASURE
    size_t before = mallinfo2().uordblks + mallinfo2().hblkhd;
#endif
    for (int i = 0; i < OPEN; ++i) {
        open_clients[i] = rt_tls_engine_new(client_cfg);
        open_servers[i] = rt_tls_engine_new(server_cfg);
        shake(open_clients[i], open_servers[i]);
        CHECK(put(open_servers[i], body, sizeof(body)) == sizeof(body));
        take(open_servers[i], &wire);
    }
#if MEASURE
    printf("open and idle after a 200000 byte answer: %zu bytes for a client and a server engine\n",
           (mallinfo2().uordblks + mallinfo2().hblkhd - before) / OPEN);
#endif
    for (int i = 0; i < OPEN; ++i) { rt_tls_engine_free(open_clients[i]); rt_tls_engine_free(open_servers[i]); }

#if MEASURE
    size_t early = 0;
    int64_t begin = now_ms();
#endif
    for (int i = 0; i < engines; ++i) {
        client = rt_tls_engine_new(client_cfg);
        server = rt_tls_engine_new(server_cfg);
        /* Every way out: before, in and after the handshake, closed, failed. */
        if (i % 5 > 0) carry(client, server);
        if (i % 5 > 1) shake(client, server);
        if (i % 5 == 3) { rt_tls_engine_finish(client, 0); carry(client, server); }
        if (i % 5 == 4) feed(server, "garbage", 7);
        rt_tls_engine_free(client);
        rt_tls_engine_free(server);
#if MEASURE
        if (i == engines / 10) early = mallinfo2().uordblks + mallinfo2().hblkhd;
#endif
    }
#if MEASURE
    long long grown = (long long)(mallinfo2().uordblks + mallinfo2().hblkhd) - (long long)early;
    printf("%d connections in %lld ms: %lld bytes more in use at the end than after the first tenth\n", engines,
           (long long)(now_ms() - begin), grown);
    CHECK(grown < 4096);
#endif
    CHECK(rt_tls_engine_config_free(server_cfg) && !rt_tls_engine_config_free(server_cfg));
    CHECK(rt_tls_engine_config_free(client_cfg));
    CHECK(live_values == 0);
}

/* ---- echo server for s_client ---- */

typedef struct { int fd; int64_t engine; Wire *rest; int64_t sent; } Peer;

static int serve(const char *cert, const char *key) {
    int64_t config = server_config(cert, key);
    if (config <= 0) { fprintf(stderr, "configuration: %lld\n", (long long)config); return 1; }
    int listener = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in address = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    socklen_t size = sizeof(address);
    if (bind(listener, (struct sockaddr *)&address, sizeof(address)) || listen(listener, 64) ||
        getsockname(listener, (struct sockaddr *)&address, &size)) return 1;
    printf("%d\n", ntohs(address.sin_port));
    fflush(stdout);
    static Peer peers[64];
    int count = 0;
    for (;;) {
        struct pollfd fds[66] = {{.fd = 0, .events = POLLIN}, {.fd = listener, .events = count < 64 ? POLLIN : 0}};
        for (int i = 0; i < count; ++i) {
            fds[2 + i].fd = peers[i].fd;
            fds[2 + i].events = peers[i].rest->len > peers[i].sent ? POLLOUT : POLLIN;
        }
        if (poll(fds, (nfds_t)(2 + count), -1) < 0) return 1;
        if (fds[0].revents) break;
        for (int i = count - 1; i >= 0; --i) {
            Peer *peer = &peers[i];
            if (!fds[2 + i].revents) continue;
            uint8_t bytes[16384];
            int done = 0;
            if (fds[2 + i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = recv(peer->fd, bytes, sizeof(bytes), 0);
                if (n > 0) feed(peer->engine, bytes, n);
                else { rt_tls_engine_finish(peer->engine, 1); done = 1; }
                int64_t got;
                while ((got = get(peer->engine, bytes, sizeof(bytes))) > 0) put(peer->engine, bytes, got);
            }
            if (peer->rest->len == peer->sent) { take(peer->engine, peer->rest); peer->sent = 0; }
            if (peer->rest->len > peer->sent) {
                ssize_t n = send(peer->fd, peer->rest->data + peer->sent, (size_t)(peer->rest->len - peer->sent), MSG_NOSIGNAL);
                if (n > 0) peer->sent += n; else done = 1;
            }
            if (state(peer->engine) >= 3 && peer->sent == peer->rest->len) done = 1;
            if (!done) continue;
            fprintf(stderr, "end: state %lld alert %lld clean %lld sni \"%s\"", (long long)state(peer->engine),
                    (long long)alert(peer->engine), (long long)clean_end(peer->engine), name(peer->engine, 1));
            fprintf(stderr, " reason \"%s\"\n", name(peer->engine, 3));
            rt_tls_engine_free(peer->engine);
            close(peer->fd);
            free(peer->rest);
            peers[i] = peers[--count];
        }
        if (fds[1].revents) {
            Peer peer = {.fd = accept(listener, NULL, NULL), .engine = rt_tls_engine_new(config), .rest = calloc(1, sizeof(Wire))};
            peers[count++] = peer;
        }
    }
    for (int i = 0; i < count; ++i) { rt_tls_engine_free(peers[i].engine); close(peers[i].fd); free(peers[i].rest); }
    close(listener);
    rt_tls_engine_config_free(config);
    return live_values != 0;
}

int main(int argc, char **argv) {
    if (argc >= 4 && strcmp(argv[1], "serve") == 0) return serve(argv[2], argv[3]);
    if (argc < 4 || strcmp(argv[1], "memory") != 0) return 2;
    in_memory(argv[2], argv[3], argc > 4 ? atoi(argv[4]) : 10000);
    printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
    return failures != 0;
}
#endif
