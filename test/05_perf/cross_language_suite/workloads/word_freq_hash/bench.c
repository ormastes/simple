#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char key[16]; int64_t val; int used; } Slot;

static uint64_t fnv1a(const char *s) {
    uint64_t h = 1469598103934665603ULL;
    while (*s) { h ^= (unsigned char)*s++; h *= 1099511628211ULL; }
    return h;
}
int main(void) {
    char vocab[500][16];
    for (int i = 0; i < 500; i++) sprintf(vocab[i], "word_%d", i);
    enum { CAP = 2048 };
    Slot *tab = calloc(CAP, sizeof(Slot));
    int64_t s = 1234567;
    for (int i = 0; i < 30000; i++) {
        s = (s * 48271) % 2147483647;
        const char *w = vocab[s % 500];
        uint64_t idx = fnv1a(w) & (CAP - 1);
        while (tab[idx].used && strcmp(tab[idx].key, w) != 0) idx = (idx + 1) & (CAP - 1);
        if (!tab[idx].used) { tab[idx].used = 1; strcpy(tab[idx].key, w); }
        tab[idx].val++;
    }
    int64_t unique_cnt = 0, max_cnt = 0, chk = 0;
    for (int i = 0; i < CAP; i++) {
        if (tab[i].used) {
            int64_t c = tab[i].val;
            unique_cnt++;
            if (c > max_cnt) max_cnt = c;
            chk = (chk + c * c) % 1000000007;
        }
    }
    printf("word_freq=%lld,%lld,%lld\n", (long long)unique_cnt, (long long)max_cnt, (long long)chk);
    free(tab);
    return 0;
}
