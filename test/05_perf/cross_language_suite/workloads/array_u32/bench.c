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
    uint64_t seed, count;
    if (argc != 3 || !parse(argv[1], UINT32_MAX, &seed) ||
        !parse(argv[2], UINT64_C(2097152), &count)) return 2;
    uint32_t *values = malloc((size_t)count * sizeof(*values));
    if (!values && count != 0) return 1;
    uint32_t state = (uint32_t)seed;
    for (uint64_t i = 0; i < count; ++i) {
        state = (uint32_t)((uint64_t)state * UINT64_C(1664525) + UINT64_C(1013904223));
        values[i] = state;
    }
    uint64_t sum = 0, below_half = 0, nonzero = 0;
    for (uint64_t i = 0; i < count; ++i) {
        uint32_t number = values[i];
        sum += number;
        below_half += number < UINT32_C(2147483648);
        nonzero += number != 0;
    }
    free(values);
    printf("array_u32=%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n", sum, below_half, nonzero);
    return 0;
}
