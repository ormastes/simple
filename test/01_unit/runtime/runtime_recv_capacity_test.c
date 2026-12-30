/* A receive returns an array whose storage fits the bytes that arrived, not the
 * size that was asked for. Includes the real runtime_native.c.
 *
 * usage: runtime_recv_capacity_test           capacity and content checks
 *        runtime_recv_capacity_test small     100000 one-byte reads of up to 65536, all kept
 *        runtime_recv_capacity_test large     64 MiB in 65536-byte reads, each array freed
 */
#include "../../../src/runtime/runtime_native.c"
#include <sys/resource.h>

static int failures;
static void check(int ok, const char* what) {
    if (ok) return;
    printf("FAIL %s\n", what);
    failures++;
}

static int holds(int64_t got, const char* bytes, int64_t n) {
    RtCoreArray* a = rt_core_as_array(got);
    return a && (a->flags & RT_CORE_ARRAY_FLAG_BYTES) && a->len == n && memcmp(a->data, bytes, (size_t)n) == 0;
}
static int64_t capacity(int64_t got) {
    RtCoreArray* a = rt_core_as_array(got);
    return a ? a->cap : -1;
}

static double now_s(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}
static void report(const char* what, double t0) {
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    printf("%s seconds=%.3f maxrss_kb=%ld\n", what, now_s() - t0, u.ru_maxrss);
}

int main(int argc, char** argv) {
    int tcp[2], udp[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, tcp) || socketpair(AF_UNIX, SOCK_DGRAM, 0, udp)) return 2;
    static char block[65536];
    memset(block, 'x', sizeof(block));
    if (argc > 1 && strcmp(argv[1], "small") == 0) {
        double t0 = now_s();
        int64_t total = 0;
        for (int i = 0; i < 100000; i++) {
            if (write(tcp[0], "x", 1) != 1) return 2;
            total += rt_array_len((SplArray*)(uintptr_t)rt_io_tcp_read(tcp[1], 65536));
        }
        report("small", t0);
        return total == 100000 ? 0 : 1;
    }
    if (argc > 1 && strcmp(argv[1], "large") == 0) {
        int big = 1 << 20;
        setsockopt(tcp[0], SOL_SOCKET, SO_SNDBUF, &big, sizeof(big));
        double t0 = now_s();
        for (int i = 0; i < 1024; i++) {
            if (write(tcp[0], block, sizeof(block)) != (ssize_t)sizeof(block)) return 2;
            int64_t left = sizeof(block);
            while (left > 0) {
                SplArray* got = (SplArray*)(uintptr_t)rt_io_tcp_read(tcp[1], 65536);
                left -= rt_array_len(got);
                rt_array_free(got);
            }
        }
        report("large", t0);
        return 0;
    }

    static const int64_t asked[] = { 5, 100, 65536, 1048576 };
    for (size_t i = 0; i < 4; i++) {
        if (write(tcp[0], "hello", 5) != 5) return 2;
        int64_t got = rt_io_tcp_read(tcp[1], asked[i]);
        check(holds(got, "hello", 5), "tcp read returns the bytes");
        check(capacity(got) >= 5 && capacity(got) <= 8, "tcp read keeps no more than the bytes need");
        rt_array_push((SplArray*)(uintptr_t)got, rt_value_int('!'));
        rt_array_push((SplArray*)(uintptr_t)got, rt_value_int('?'));
        check(holds(got, "hello!?", 7), "the array still grows after a fitted read");
        rt_array_free((SplArray*)(uintptr_t)got);
    }
    if (send(udp[0], "hello", 5, 0) != 5) return 2;
    int64_t got = rt_io_udp_recv(udp[1], 65535);
    check(holds(got, "hello", 5) && capacity(got) <= 8, "udp recv fits the datagram");
    if (send(udp[0], "hello", 5, 0) != 5) return 2;
    got = rt_tuple_get(rt_io_udp_recv_from(udp[1], 65535), 0);
    check(holds(got, "hello", 5) && capacity(got) <= 8, "udp recv_from fits the datagram");
    if (send(udp[0], "", 0, 0) != 0) return 2;
    got = rt_io_udp_recv(udp[1], 65535);
    check(holds(got, "", 0) && capacity(got) <= 8, "an empty datagram keeps no large buffer");
    if (write(tcp[0], block, sizeof(block)) != (ssize_t)sizeof(block)) return 2;
    check(holds(rt_io_tcp_read(tcp[1], 65536), block, 65536), "a full read is unchanged");
    close(tcp[0]);
    got = rt_io_tcp_read(tcp[1], 65536);
    check(holds(got, "", 0) && capacity(got) <= 8, "end of stream is an empty array");
    check(rt_io_tcp_read(-1, 10) == rt_core_nil(), "a failed read is nil");
    printf("%s - recv capacity, %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
