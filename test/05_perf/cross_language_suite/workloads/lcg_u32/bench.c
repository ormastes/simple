#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>

static int parse(const char *s, uint64_t maximum, uint64_t *out) {
    char *end;
    if (!*s || (*s == '0' && s[1])) return 0;
    for (const char *p = s; *p; ++p)
        if (*p < '0' || *p > '9') return 0;
    errno = 0;
    uint64_t value = strtoull(s, &end, 10);
    if (errno || *end || value > maximum) return 0;
    *out = value;
    return 1;
}

int main(int argc, char **argv) {
    uint64_t seed, iterations;
    if (argc != 3 || !parse(argv[1], UINT32_MAX, &seed) ||
        !parse(argv[2], UINT64_C(10000000), &iterations)) return 2;
    uint32_t state = (uint32_t)seed;
    for (uint64_t i = 0; i < iterations; ++i) {
        state = (uint32_t)((uint64_t)state * UINT64_C(1664525) +
                           UINT64_C(1013904223));
    }
    printf("lcg_u32=%" PRIu32 "\n", state);
    return 0;
}
