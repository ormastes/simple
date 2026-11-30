#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    enum { LIMIT = 500000 };
    uint8_t *flags = malloc(LIMIT + 1);
    int64_t total_cnt = 0, last_prime = 0;
    for (int r = 0; r < 3; r++) {
        memset(flags, 1, LIMIT + 1);
        flags[0] = flags[1] = 0;
        for (int p = 2; p * p <= LIMIT; p++) {
            if (flags[p]) {
                for (int m = p * p; m <= LIMIT; m += p) flags[m] = 0;
            }
        }
        int64_t cnt = 0, last = 0;
        for (int i = 2; i <= LIMIT; i++) {
            if (flags[i]) { cnt++; last = i; }
        }
        total_cnt += cnt; last_prime = last;
    }
    printf("sieve=%lld,%lld\n", (long long)total_cnt, (long long)last_prime);
    free(flags);
    return 0;
}
