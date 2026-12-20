#include <stdint.h>
#include <stdio.h>
int main(void) {
    int64_t s = 1234567;
    for (int i = 0; i < 100000; i++) s = (s * 48271) % 2147483647;
    printf("loader_ok=%lld\n", (long long)s);
    return 0;
}
