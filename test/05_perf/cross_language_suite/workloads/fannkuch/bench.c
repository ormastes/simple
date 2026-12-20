#include <stdint.h>
#include <stdio.h>

int main(void) {
    enum { N = 9 };
    int perm[N], perm1[N], count[N];
    for (int i = 0; i < N; i++) { perm[i] = 0; perm1[i] = i; count[i] = 0; }
    int64_t max_flips = 0, checksum = 0, perm_count = 0;
    int r = N;
    for (;;) {
        while (r != 1) { count[r - 1] = r; r--; }
        for (int k = 0; k < N; k++) perm[k] = perm1[k];
        int64_t flips = 0;
        while (perm[0] != 0) {
            int p0 = perm[0];
            int half = (p0 + 1) / 2;
            for (int lo = 0; lo < half; lo++) {
                int hi = p0 - lo;
                int t = perm[lo]; perm[lo] = perm[hi]; perm[hi] = t;
            }
            flips++;
        }
        if (flips > max_flips) max_flips = flips;
        checksum += (perm_count % 2 == 0) ? flips : -flips;
        perm_count++;
        for (;;) {
            if (r == N) { printf("fannkuch=%lld,%lld\n", (long long)checksum, (long long)max_flips); return 0; }
            int p0 = perm1[0];
            for (int j = 0; j < r; j++) perm1[j] = perm1[j + 1];
            perm1[r] = p0;
            count[r]--;
            if (count[r] > 0) break;
            r++;
        }
    }
}
