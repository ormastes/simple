#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int decimal(const char *s, int max, int *out) {
    if (!*s || (*s == '0' && s[1])) return 0;
    int n = 0;
    for (; *s; ++s) {
        if (*s < '0' || *s > '9' || n > (max - (*s - '0')) / 10) return 0;
        n = n * 10 + (*s - '0');
        if (n > max) return 0;
    }
    *out = n;
    return 1;
}

static void heap_sort(int32_t *a, int n) {
    int start = n / 2, end = n;
    while (end > 1) {
        int root = 0;
        if (start > 0) root = --start;
        else {
            int32_t tmp = a[--end]; a[end] = a[0]; a[0] = tmp;
        }
        int32_t value = a[root];
        while (root * 2 + 1 < end) {
            int child = root * 2 + 1;
            if (child + 1 < end && a[child] < a[child + 1]) ++child;
            if (a[child] <= value) break;
            a[root] = a[child]; root = child;
        }
        a[root] = value;
    }
}

int main(int argc, char **argv) {
    int n, distribution;
    if (argc != 3 || !decimal(argv[1], 1000000, &n) || !decimal(argv[2], 3, &distribution)) return 2;
    size_t bytes = (size_t)n * sizeof(int32_t);
    int32_t *values = malloc(bytes ? bytes : sizeof(int32_t));
    int32_t *sorted = malloc(bytes ? bytes : sizeof(int32_t));
    if (!values || !sorted) { free(values); free(sorted); return 1; }
    int64_t state = 1234567, total = 0;
    for (int i = 0; i < n; ++i) {
        state = state * 48271 % 2147483647;
        int32_t v = (int32_t)(state % 65536);
        if (distribution == 1) v = i;
        else if (distribution == 2) v = n - 1 - i;
        else if (distribution == 3) v = (int32_t)(state % 16);
        values[i] = v; total += v;
    }
    memcpy(sorted, values, bytes);
    heap_sort(sorted, n);
    int64_t sum = 0, digest = 0;
    for (int i = 0; i < n; ++i) {
        if (i && sorted[i - 1] > sorted[i]) { free(values); free(sorted); return 1; }
        sum += sorted[i]; digest = (digest * 131 + sorted[i]) % 1000000007;
    }
    if (sum != total) { free(values); free(sorted); return 1; }
    printf("sort_i32=%" PRId64 ",%" PRId64 "\n", digest, total);
    free(values); free(sorted); return 0;
}
