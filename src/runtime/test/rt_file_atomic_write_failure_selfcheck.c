/* Exercise the genuine atomic file provider's failure-only trace.
 * The caller supplies an isolated, existing scratch directory and captures
 * stderr with SIMPLE_FILE_ATOMIC_WRITE_TRACE=1 (or unset for quiet control).
 */
#include "runtime.h"
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <direct.h>
#define MAKE_DIR(p) _mkdir(p)
#else
#include <sys/stat.h>
#define MAKE_DIR(p) mkdir((p), 0700)
#endif

#define TEXT(s) rt_string_new((const uint8_t*)(s), (uint64_t)strlen(s))
static int same(const char* path, const char* expected) {
    char bytes[64] = {0};
    FILE* f = fopen(path, "rb");
    if (!f) return 0;
    size_t n = fread(bytes, 1, sizeof(bytes), f);
    fclose(f);
    return n == strlen(expected) && memcmp(bytes, expected, n) == 0;
}
static int put(const char* path, const char* text) {
    FILE* f = fopen(path, "wb");
    if (!f) return 0;
    int ok = fwrite(text, 1, strlen(text), f) == strlen(text);
    return fclose(f) == 0 && ok;
}
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    char ok[1024], blocked[1024], child[1024], parent[1024], impossible[1024];
    if (snprintf(ok, sizeof(ok), "%s/ok", argv[1]) >= (int)sizeof(ok) ||
        snprintf(blocked, sizeof(blocked), "%s/blocked", argv[1]) >= (int)sizeof(blocked) ||
        snprintf(child, sizeof(child), "%s/blocked/keep", argv[1]) >= (int)sizeof(child) ||
        snprintf(parent, sizeof(parent), "%s/parent-file", argv[1]) >= (int)sizeof(parent) ||
        snprintf(impossible, sizeof(impossible), "%s/parent-file/child", argv[1]) >= (int)sizeof(impossible)) return 3;
    if (rt_file_atomic_write(TEXT(ok), TEXT("new")) != 1 || !same(ok, "new")) return 4;
    if (MAKE_DIR(blocked) != 0 || !put(child, "keep") || !put(parent, "parent")) return 5;
    if (rt_file_atomic_write(TEXT(blocked), TEXT("wrong")) != 0 || !same(child, "keep")) return 6;
    if (rt_file_atomic_write(TEXT(impossible), TEXT("wrong")) != 0 || !same(parent, "parent")) return 7;
    puts("atomic-write-controls-ok");
    return 0;
}
