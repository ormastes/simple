/* Self-check for platform/runtime_win_excl_file.h (Windows exclusive no-follow
 * copy / hard link). Build: x86_64-w64-mingw32-clang -o t.exe this.c
 * On non-Windows hosts this compiles to a no-op (the POSIX twins are covered by
 * the SSpec test/02_integration/runtime/excl_copy_link_no_follow_spec.spl). */
#include <stdio.h>
#include <stdlib.h>

#if defined(_WIN32)
#if !defined(_WIN32_WINNT) || _WIN32_WINNT < 0x0600
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#include "../platform/runtime_win_excl_file.h"
#ifndef FILE_SUPPORTS_BLOCK_REFCOUNTING
#define FILE_SUPPORTS_BLOCK_REFCOUNTING 0x08000000
#endif

static int fails = 0;
#define CHECK(c) do { if (!(c)) { printf("FAIL line %d: %s\n", __LINE__, #c); fails++; } \
    else printf("ok: %s\n", #c); } while (0)

static void put(const char* p, const char* s) {
    FILE* f = fopen(p, "wb");
    if (f) { fputs(s, f); fclose(f); }
}
static long size_of(const char* p) {
    FILE* f = fopen(p, "rb");
    long n;
    if (!f) return -1;
    fseek(f, 0, SEEK_END);
    n = ftell(f);
    fclose(f);
    return n;
}
static int same_bytes(const char* a, const char* b) {
    FILE* fa = fopen(a, "rb");
    FILE* fb = fopen(b, "rb");
    int same = 1;
    if (!fa || !fb) { if (fa) fclose(fa); if (fb) fclose(fb); return 0; }
    for (;;) {
        int ca = fgetc(fa);
        int cb = fgetc(fb);
        if (ca != cb) { same = 0; break; }
        if (ca == EOF) break;
    }
    fclose(fa);
    fclose(fb);
    return same;
}

int main(void) {
    const char* d = "rt_win_excl_probe";
    char s[260], c[260], l[260], c2[260], jn[260];
    snprintf(s, sizeof s, "%s/s.o", d);
    snprintf(c, sizeof c, "%s/c.o", d);
    snprintf(l, sizeof l, "%s/l.o", d);
    snprintf(c2, sizeof c2, "%s/c2.o", d);
    snprintf(jn, sizeof jn, "%s/jn", d);
    CreateDirectoryA(d, NULL);
    DeleteFileA(s); DeleteFileA(c); DeleteFileA(l); DeleteFileA(c2);
    put(s, "complete-object-bytes");
    CHECK(rt_win_file_copy_create_excl_no_follow(s, c) == 1);
    CHECK(size_of(c) == 21);
    CHECK(rt_win_file_copy_create_excl_no_follow(s, c) == 0);
    CHECK(rt_win_file_link_create_excl_no_follow(s, l) == 1);
    CHECK(size_of(l) == 21);
    CHECK(rt_win_file_link_create_excl_no_follow(s, l) == 0);
    CHECK(rt_win_file_copy_create_excl_no_follow("rt_win_excl_probe/missing", c2) == 0);
    CHECK(rt_win_file_copy_create_excl_no_follow(d, c2) == 0);
    CHECK(GetFileAttributesA(c2) == INVALID_FILE_ATTRIBUTES);
    /* Block clone: on ReFS / Dev Drive (FILE_SUPPORTS_BLOCK_REFCOUNTING) this
     * MUST succeed across 0B, unaligned (21B, 4117B), and cluster-aligned
     * (4096B, 65536B) payloads with exact size and identical bytes; on NTFS
     * 0B succeeds and non-empty sizes are refused leaving no destination
     * behind. Either way an existing destination is never overwritten, and a
     * missing source or a directory source is refused. */
    {
        static const long clone_sizes[] = { 0, 21, 4096, 4117, 65536 };
        char cl[260], src_sz[260], vol_root[MAX_PATH + 2];
        DWORD fs_flags = 0;
        int has_refcount = 0;
        size_t si;
        snprintf(cl, sizeof cl, "%s/cl.o", d);
        snprintf(src_sz, sizeof src_sz, "%s/src_sz.bin", d);
        if (GetVolumePathNameA(d, vol_root, (DWORD)sizeof(vol_root))) {
            has_refcount = GetVolumeInformationA(
                vol_root, NULL, 0, NULL, NULL, &fs_flags, NULL, 0) &&
                ((fs_flags & FILE_SUPPORTS_BLOCK_REFCOUNTING) != 0);
        }
        printf("volume FILE_SUPPORTS_BLOCK_REFCOUNTING=%d (flags=0x%lx)\n",
            has_refcount, (unsigned long)fs_flags);
        for (si = 0; si < sizeof(clone_sizes) / sizeof(clone_sizes[0]); si++) {
            long n = clone_sizes[si];
            FILE* f = fopen(src_sz, "wb");
            long bi;
            int cloned;
            CHECK(f != NULL);
            if (!f) continue;
            for (bi = 0; bi < n; bi++) fputc((int)((bi * 31 + 7) & 0xFF), f);
            fclose(f);
            DeleteFileA(cl);
            cloned = rt_win_file_clone_extents(src_sz, cl);
            printf("clone size=%ld cloned=%d\n", n, cloned);
            if (n == 0 || has_refcount) {
                CHECK(cloned == 1);
                CHECK(size_of(cl) == n);
                CHECK(same_bytes(src_sz, cl) == 1);
            } else {
                CHECK(cloned == 0);
                CHECK(GetFileAttributesA(cl) == INVALID_FILE_ATTRIBUTES);
            }
            DeleteFileA(cl);
            DeleteFileA(src_sz);
        }
        put(c2, "keep-me");
        CHECK(rt_win_file_clone_extents(s, c2) == 0);
        CHECK(size_of(c2) == 7);
        DeleteFileA(c2);
        CHECK(rt_win_file_clone_extents("rt_win_excl_probe/missing", cl) == 0);
        CHECK(GetFileAttributesA(cl) == INVALID_FILE_ATTRIBUTES);
        CHECK(rt_win_file_clone_extents(d, cl) == 0);
        CHECK(GetFileAttributesA(cl) == INVALID_FILE_ATTRIBUTES);
    }
    /* A directory junction is a reparse point: never a source, never a
     * destination (no privilege needed, unlike file symlinks). */
    {
        char cmd[600];
        RemoveDirectoryA(jn);
        snprintf(cmd, sizeof cmd, "cmd /c mklink /J \"%s\" \"%s\" >nul", jn, d);
        if (system(cmd) == 0) {
            CHECK(rt_win_file_copy_create_excl_no_follow(jn, c2) == 0);
            CHECK(rt_win_file_link_create_excl_no_follow(jn, c2) == 0);
            CHECK(rt_win_file_clone_extents(jn, c2) == 0);
            CHECK(rt_win_file_copy_create_excl_no_follow(s, jn) == 0);
            CHECK(rt_win_file_clone_extents(s, jn) == 0);
            RemoveDirectoryA(jn);
        } else {
            printf("SKIP: junction creation unavailable\n");
        }
    }
    DeleteFileA(s); DeleteFileA(c); DeleteFileA(l);
    RemoveDirectoryA(d);
    printf("fails=%d\n", fails);
    return fails ? 1 : 0;
}
#else
int main(void) { printf("skipped: not Windows\n"); return 0; }
#endif
