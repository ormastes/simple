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

static void bfs(const int32_t *offsets, const int32_t *targets, int32_t *distances, int32_t *queue, int n) {
    for (int u = 0; u < n; ++u) distances[u] = -1;
    int head = 0, tail = 1;
    distances[0] = 0; queue[0] = 0;
    while (head < tail) {
        int u = queue[head++];
        for (int e = offsets[u]; e < offsets[u + 1]; ++e) {
            int v = targets[e];
            if (distances[v] == -1) {
                distances[v] = distances[u] + 1;
                queue[tail++] = v;
            }
        }
    }
}

int main(int argc, char **argv) {
    int n, degree;
    if (argc != 3 || !decimal(argv[1], 100000, &n) || !decimal(argv[2], 16, &degree) || n < 1 || degree < 1) return 2;
    int32_t *offsets = malloc((size_t)(n + 1) * sizeof(int32_t));
    int32_t *targets = malloc((size_t)n * degree * sizeof(int32_t));
    int32_t *distances = malloc((size_t)n * sizeof(int32_t));
    int32_t *queue = malloc((size_t)n * sizeof(int32_t));
    if (!offsets || !targets || !distances || !queue) { free(offsets); free(targets); free(distances); free(queue); return 1; }
    int active = n - n / 8;
    int64_t state = 1234567;
    for (int u = 0; u < n; ++u) {
        offsets[u] = u * degree;
        int lo = u < active ? 0 : active, hi = u < active ? active : n;
        for (int j = 0; j < degree; ++j) {
            state = state * 48271 % 2147483647;
            targets[u * degree + j] = lo + (j == 0 ? (u - lo + 1) % (hi - lo) : state % (hi - lo));
        }
    }
    offsets[n] = n * degree;
    bfs(offsets, targets, distances, queue, n);
    int reachable = 0, farthest = 0; int64_t digest = 0;
    for (int u = 0; u < n; ++u) {
        if (distances[u] >= 0) ++reachable;
        if (distances[u] > farthest) farthest = distances[u];
        digest = (digest * 131 + distances[u] + 1) % 1000000007;
    }
    if (reachable != active) { free(offsets); free(targets); free(distances); free(queue); return 1; }
    printf("csr_bfs=%" PRId64 ",%d,%d\n", digest, reachable, farthest);
    free(offsets); free(targets); free(distances); free(queue); return 0;
}
