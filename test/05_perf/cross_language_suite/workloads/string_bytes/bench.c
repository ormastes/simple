#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    char canonical[32], *end;
    if (argc != 2) return 2;
    unsigned long count = strtoul(argv[1], &end, 10);
    snprintf(canonical, sizeof canonical, "%lu", count);
    if (*end || count > 1000000 || strcmp(canonical, argv[1])) return 2;
    const uint8_t pattern[] = {97,237,149,156,240,159,153,130,101,204,129,90,32};
    const size_t offsets[] = {0,1,4,8,11,12,13};
    const size_t len = count / 6 * 13 + offsets[count % 6];
    uint8_t *bytes = malloc(len ? len : 1);
    if (!bytes) return 1;
    size_t written = 0;
    for (unsigned long i = 0; i < count; ++i) {
        size_t fragment = i % 6;
        for (size_t j = offsets[fragment]; j < offsets[fragment+1]; ++j)
            bytes[written++] = pattern[j];
    }
    uint64_t hash = 0;

    for (size_t i = 0; i < len; ++i)
        hash = (hash * 131 + bytes[i]) % 1000000007;
    printf("text_bytes=%zu hash=%llu\n", len, (unsigned long long)hash);
    free(bytes);
    return 0;
}
