#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}
int main(void) {
    enum { N = 25000 };
    int64_t *arr = malloc(N * sizeof(int64_t));
    int64_t s = 1234567;
    for (int i = 0; i < N; i++) { s = (s * 48271) % 2147483647; arr[i] = s; }
    qsort(arr, N, sizeof(int64_t), cmp_i64);
    int64_t chk = 0;
    for (int i = 0; i < N; i++) chk = (chk * 131 + arr[i]) % 1000000007;
    printf("sort_chk=%lld\n", (long long)chk);
    free(arr);
    return 0;
}
