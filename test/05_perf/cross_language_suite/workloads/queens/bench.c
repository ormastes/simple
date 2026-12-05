#include <stdint.h>
#include <stdio.h>

static int64_t solve(int row, int n, int *cols, int *d1, int *d2) {
    if (row == n) return 1;
    int64_t tot = 0;
    for (int c = 0; c < n; c++) {
        int i1 = row - c + n - 1, i2 = row + c;
        if (!cols[c] && !d1[i1] && !d2[i2]) {
            cols[c] = d1[i1] = d2[i2] = 1;
            tot += solve(row + 1, n, cols, d1, d2);
            cols[c] = d1[i1] = d2[i2] = 0;
        }
    }
    return tot;
}
int main(void) {
    enum { N = 10 };
    int cols[N] = {0}, d1[2 * N] = {0}, d2[2 * N] = {0};
    int64_t acc = 0;
    for (int r = 0; r < 5; r++) acc += solve(0, N, cols, d1, d2);
    printf("queens=%lld\n", (long long)acc);
    return 0;
}
