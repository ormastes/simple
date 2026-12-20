#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    size_t cap = 262144, len = 0;
    char *buf = malloc(cap);
    for (int i = 0; i < 5000; i++) {
        if (len + 64 > cap) { cap *= 2; buf = realloc(buf, cap); }
        int r = (i * 17) % 256, g = (i * 31) % 256, b = (i * 47) % 256;
        len += (size_t)sprintf(buf + len, "\x1b[38;2;%d;%d;%dmcell_%d\x1b[0m\n", r, g, b, i);
    }
    int64_t chk = 0;
    for (size_t i = 0; i < len; i++) chk = (chk * 31 + (unsigned char)buf[i]) % 1000000007;
    printf("term_ansi=%zu,%lld\n", len, (long long)chk);
    free(buf);
    return 0;
}
