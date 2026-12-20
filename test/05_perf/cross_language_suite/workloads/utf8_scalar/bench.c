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

    size_t offset = 0, count_scalars = 0, hits = 0;
    long last = -1;
    while (offset < len) {
        uint32_t first = bytes[offset], scalar = first;
        size_t width = 1;
        if (first >= 240) { width = 4; scalar = first % 8; }
        else if (first >= 224) { width = 3; scalar = first % 16; }
        else if (first >= 192) { width = 2; scalar = first % 32; }
        for (size_t j = 1; j < width; ++j)
            scalar = scalar * 64 + bytes[offset+j] % 64;
        hash = (hash * 131 + scalar) % 1000000007;
        if (scalar == 128578) { ++hits; last = (long)count_scalars; }
        ++count_scalars;
        offset += width;
    }
    printf("scalar_count=%zu hash=%llu hits=%zu last=%ld\n", count_scalars,
           (unsigned long long)hash, hits, last);
    free(bytes);
    return 0;
}
