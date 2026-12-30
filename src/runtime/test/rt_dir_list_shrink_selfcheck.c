/* Selfcheck: rt_dir_list_cpath reads a folder twice (count, then names). When
 * another process removes entries in between, it must report the entries it
 * read, not uninitialized pointers (bug
 * dir_list_reads_uninitialized_names_when_folder_shrinks_2026-12-30).
 * clang -std=gnu11 -O1 -ffunction-sections -Wl,--gc-sections -o /tmp/rt_dir_list_shrink src/runtime/test/rt_dir_list_shrink_selfcheck.c */
#define _GNU_SOURCE
#include <dirent.h>
#include <ftw.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int pass, next_entry;
static const int entries_in_pass[2] = {40, 3};
static struct dirent fake_entry;
static DIR* fake_opendir(const char* path) { (void)path; pass = 0; next_entry = 0; return (DIR*)&fake_entry; }
static void fake_rewinddir(DIR* dir) { (void)dir; pass = 1; next_entry = 0; }
static int fake_closedir(DIR* dir) { (void)dir; return 0; }
static struct dirent* fake_readdir(DIR* dir) {
    (void)dir;
    if (next_entry >= entries_in_pass[pass]) return NULL;
    snprintf(fake_entry.d_name, sizeof(fake_entry.d_name), "f%d", next_entry++);
    return &fake_entry;
}
#include "../runtime.h"
#define opendir fake_opendir
#define rewinddir fake_rewinddir
#define closedir fake_closedir
#define readdir fake_readdir
#include "../platform/unix_common.h"

int main(void) {
    /* Leave non-zero bytes where the listing array will be allocated. */
    void* used = malloc(41 * sizeof(char*));
    memset(used, 0x5a, 41 * sizeof(char*));
    free(used);
    int64_t count = -1;
    const char** names = rt_dir_list_cpath("unused", &count);
    int ok = names && count == 3 && names[3] == NULL && strcmp(names[0], "f0") == 0 && strcmp(names[2], "f2") == 0;
    if (count == 3) rt_dir_list_free(names, count);
    printf(ok ? "PASS\n" : "FAIL: count=%lld, expected 3\n", (long long)count);
    return ok ? 0 : 1;
}
