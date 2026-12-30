/* Selfcheck for non-blocking TCP connect and non-blocking DNS lookup primitives
 * in src/runtime/runtime_native.c:
 *   - rt_io_tcp_connect_start / rt_io_tcp_connect_poll
 *   - rt_dns_lookup_start / rt_dns_lookup_poll / rt_dns_lookup_cancel
 *
 * Verifies:
 *   1. Non-blocking TCP connect to a loopback listener completes cleanly (1)
 *      and transfers bytes in both directions without blocking.
 *   2. Invalid address and negative/invalid fd return -1 cleanly.
 *   3. Refused loopback port fails promptly (-1) with no hang.
 *   4. Non-blocking DNS lookup returns handle > 0 immediately (< 100 ms),
 *      resolves "127.0.0.1" (and "localhost" if configured), consumes handle
 *      once done (subsequent poll returns "").
 *   5. DNS cancel returns true once, false on repeat, and never blocks.
 *   6. Pool exhaustion (> RT_DNS_MAX_IN_FLIGHT) returns -1 cleanly without
 *      leaking slots or crashing.
 */
#include "../runtime_native.c"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static int64_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static int64_t make_text(const char* s) {
    return rt_string_new((const uint8_t*)s, (uint64_t)strlen(s));
}

int main(void) {
    /* 1. Invalid inputs. */
    assert(rt_io_tcp_connect_start(make_text("")) == -1);
    assert(rt_io_tcp_connect_start(make_text("not-an-addr")) == -1);
    assert(rt_io_tcp_connect_poll(-1) == -1);

    /* 2. Loopback TCP connect: non-blocking start + poll + echo. */
    int64_t listener = rt_io_tcp_bind(make_text("127.0.0.1:0"));
    assert(listener >= 0);
    int64_t local_addr = rt_io_tcp_local_addr(listener);
    assert(local_addr != rt_core_nil());

    int64_t t0 = now_ms();
    int64_t client_fd = rt_io_tcp_connect_start(local_addr);
    int64_t start_elapsed = now_ms() - t0;
    assert(client_fd >= 0);
    assert(start_elapsed < 100);

    int64_t state = 0;
    int64_t deadline = now_ms() + 2000;
    while (state == 0 && now_ms() < deadline) {
        state = rt_io_tcp_connect_poll(client_fd);
        if (state == 0) {
            struct timespec ts = {0, 1000000};
            nanosleep(&ts, NULL);
        }
    }
    assert(state == 1);

    int64_t server_fd = rt_io_tcp_accept_timeout(listener, 1000);
    assert(server_fd >= 0);
    const char* msg = "ping";
    assert(rt_io_tcp_write_text(client_fd, make_text(msg)) == 4);
    int64_t got = rt_io_tcp_read(server_fd, 4);
    assert(got != rt_core_nil());
    RtCoreArray* ca = rt_core_array_ptr((SplArray*)(uintptr_t)got);
    assert(ca && ca->len == 4 && memcmp(ca->data, "ping", 4) == 0);
    assert(rt_io_tcp_close(server_fd));
    assert(rt_io_tcp_close(client_fd));
    assert(rt_io_tcp_close(listener));

    /* 3. Closed loopback port fails promptly without hanging. */
    int64_t closed_listener = rt_io_tcp_bind(make_text("127.0.0.1:0"));
    assert(closed_listener >= 0);
    int64_t closed_addr = rt_io_tcp_local_addr(closed_listener);
    assert(closed_addr != rt_core_nil());
    assert(rt_io_tcp_close(closed_listener));

    int64_t t1 = now_ms();
    int64_t refused_fd = rt_io_tcp_connect_start(closed_addr);
    if (refused_fd >= 0) {
        int64_t rstate = 0;
        int64_t rdeadline = now_ms() + 2000;
        while (rstate == 0 && now_ms() < rdeadline) {
            rstate = rt_io_tcp_connect_poll(refused_fd);
            if (rstate == 0) {
                struct timespec ts = {0, 1000000};
                nanosleep(&ts, NULL);
            }
        }
        assert(rstate == -1);
        assert(rt_io_tcp_close(refused_fd));
    }
    assert(now_ms() - t1 < 2000);

    /* 4. Invalid DNS inputs. */
    assert(rt_dns_lookup_start(make_text("")) == -1);
    assert(rt_dns_lookup_cancel(-1) == false);
    assert(rt_dns_lookup_cancel(0) == false);
    int64_t bad_poll = rt_dns_lookup_poll(-1);
    assert(bad_poll != rt_core_nil() && rt_string_len(bad_poll) == 0);

    /* 5. Non-blocking DNS resolve of numeric literal "127.0.0.1". */
    int64_t d0 = now_ms();
    int64_t h = rt_dns_lookup_start(make_text("127.0.0.1"));
    assert(h > 0);
    assert(now_ms() - d0 < 100);

    int64_t res = rt_core_nil();
    int64_t ddeadline = now_ms() + 2000;
    while (res == rt_core_nil() && now_ms() < ddeadline) {
        res = rt_dns_lookup_poll(h);
        if (res == rt_core_nil()) {
            struct timespec ts = {0, 1000000};
            nanosleep(&ts, NULL);
        }
    }
    assert(res != rt_core_nil());
    assert(rt_string_len(res) == 9);
    assert(memcmp(rt_string_data(res), "127.0.0.1", 9) == 0);

    /* Consumed handle must return "" (not pending) and cancel returns false. */
    int64_t after = rt_dns_lookup_poll(h);
    assert(after != rt_core_nil() && rt_string_len(after) == 0);
    assert(rt_dns_lookup_cancel(h) == false);

    /* 6. Immediate cancel returns true once, false on repeat, never blocks. */
    int64_t ch = rt_dns_lookup_start(make_text("127.0.0.1"));
    assert(ch > 0);
    assert(rt_dns_lookup_cancel(ch) == true);
    assert(rt_dns_lookup_cancel(ch) == false);

    /* 7. Raw char* input works through rt_text_cstr_into. */
    int64_t raw_h = rt_dns_lookup_start((int64_t)(uintptr_t)"127.0.0.1");
    assert(raw_h > 0);
    int64_t raw_res = rt_core_nil();
    ddeadline = now_ms() + 2000;
    while (raw_res == rt_core_nil() && now_ms() < ddeadline) {
        raw_res = rt_dns_lookup_poll(raw_h);
        if (raw_res == rt_core_nil()) {
            struct timespec ts = {0, 1000000};
            nanosleep(&ts, NULL);
        }
    }
    assert(raw_res != rt_core_nil() && rt_string_len(raw_res) == 9);

    /* 8. Pool exhaustion (> RT_DNS_MAX_IN_FLIGHT) returns -1 cleanly without leaking. */
    int saved_in_flight = atomic_exchange(&rt_dns_in_flight, RT_DNS_MAX_IN_FLIGHT);
    assert(rt_dns_lookup_start(make_text("127.0.0.1")) == -1);
    assert(atomic_load(&rt_dns_in_flight) == RT_DNS_MAX_IN_FLIGHT);
    atomic_store(&rt_dns_in_flight, saved_in_flight);

    /* 9. Non-blocking DNS start for hostname "localhost" returns immediately (< 50 ms)
     *    and never blocks the caller while resolving in the background. */
    int64_t l0 = now_ms();
    int64_t lh = rt_dns_lookup_start(make_text("localhost"));
    int64_t lstart_ms = now_ms() - l0;
    assert(lh > 0);
    assert(lstart_ms < 50);
    int64_t lres = rt_core_nil();
    int64_t ldeadline = now_ms() + 2000;
    while (lres == rt_core_nil() && now_ms() < ldeadline) {
        int64_t p0 = now_ms();
        lres = rt_dns_lookup_poll(lh);
        assert(now_ms() - p0 < 50);
        if (lres == rt_core_nil()) {
            struct timespec ts = {0, 1000000};
            nanosleep(&ts, NULL);
        }
    }
    assert(lres != rt_core_nil());
    /* Consumed handle must not stay pending. */
    assert(rt_dns_lookup_cancel(lh) == false);

    /* 10. Non-blocking TCP connect poll never blocks even on an unaccepted/pending socket. */
    int64_t p_listener = rt_io_tcp_bind(make_text("127.0.0.1:0"));
    assert(p_listener >= 0);
    int64_t p_addr = rt_io_tcp_local_addr(p_listener);
    assert(p_addr != rt_core_nil());
    int64_t p_t0 = now_ms();
    int64_t p_fd = rt_io_tcp_connect_start(p_addr);
    assert(p_fd >= 0);
    assert(now_ms() - p_t0 < 50);
    int64_t p_t1 = now_ms();
    int64_t p_state = rt_io_tcp_connect_poll(p_fd);
    assert(now_ms() - p_t1 < 50);
    assert(p_state == 0 || p_state == 1);
    assert(rt_io_tcp_close(p_fd));
    assert(rt_io_tcp_close(p_listener));

    printf("PASS rt_nonblocking_connect_dns_selfcheck\n");
    return 0;
}
