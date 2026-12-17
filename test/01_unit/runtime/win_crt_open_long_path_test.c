/*
 * Behavioral Windows long-path test for src/runtime/runtime_crt_file.h:
 *   - rt_crt_open, rt_crt_fopen, rt_crt_unlink, rt_crt_rmdir on a >300-char
 *     path ending in `.owner-hirkey.tmp.12345.22`
 *   - Fail-closed behavior and EINVAL preservation on NULL / invalid inputs.
 */
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "runtime_crt_file.h"

#if defined(_WIN32)
#include <windows.h>

static void ensure_dir_long(const char* path) {
    wchar_t* wide = rt_win_long_path_widen(path);
    assert(wide != NULL);
    if (!CreateDirectoryW(wide, NULL)) {
        DWORD err = GetLastError();
        assert(err == ERROR_ALREADY_EXISTS);
    }
    free(wide);
}

int main(void) {
    char temp_base[MAX_PATH];
    DWORD n = GetTempPathA((DWORD)sizeof(temp_base), temp_base);
    assert(n > 0 && n < sizeof(temp_base));
    while (n > 0 && (temp_base[n - 1] == '\\' || temp_base[n - 1] == '/')) {
        temp_base[--n] = '\0';
    }

    char dirs[12][1024];
    int depth = 0;
    char cur[1024];
    int root_len = snprintf(cur, sizeof(cur), "%s\\qf3_crt_lp_%lu",
                            temp_base, (unsigned long)GetCurrentProcessId());
    assert(root_len > 0 && (size_t)root_len < sizeof(cur));
    ensure_dir_long(cur);
    snprintf(dirs[depth++], sizeof(dirs[0]), "%s", cur);

    /* Grow nested directories until `<cur>\<64hex>.owner-hirkey.tmp.12345.22` > 300 chars. */
    while (strlen(cur) + 1 + 64 + strlen(".owner-hirkey.tmp.12345.22") <= 310 && depth < 10) {
        char next[1024];
        int nl = snprintf(next, sizeof(next), "%s\\seg_0123456789abcdef0123456789abcdef", cur);
        assert(nl > 0 && (size_t)nl < sizeof(next));
        ensure_dir_long(next);
        snprintf(dirs[depth++], sizeof(dirs[0]), "%s", next);
        snprintf(cur, sizeof(cur), "%s", next);
    }

    const char* hex64 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    char open_path[1024];
    int olen = snprintf(open_path, sizeof(open_path), "%s\\%s.owner-hirkey.tmp.12345.22", cur, hex64);
    assert(olen > 300 && (size_t)olen < sizeof(open_path));

    char fopen_path[1024];
    int flen = snprintf(fopen_path, sizeof(fopen_path), "%s\\%s.owner-hirkey.tmp.12345.23", cur, hex64);
    assert(flen > 300 && (size_t)flen < sizeof(fopen_path));

    char subdir_path[1024];
    int dlen = snprintf(subdir_path, sizeof(subdir_path), "%s\\rmdir_long_subdir_0123456789abcdef_0123456789abcdef_0123456789abcdef_0123456789abcdef", cur);
    assert(dlen > 300 && (size_t)dlen < sizeof(subdir_path));

    /* 1. rt_crt_open create, write, O_EXCL collision, read-back */
    const char* payload = "src/a/owner.spl\nhirkey:abc\n";
    int plen = (int)strlen(payload);
    int fd = rt_crt_open(open_path, _O_WRONLY | _O_CREAT | _O_EXCL | _O_BINARY, _S_IREAD | _S_IWRITE);
    assert(fd >= 0);
    assert(rt_crt_write(fd, payload, (unsigned int)plen) == plen);
    assert(rt_crt_close(fd) == 0);

    errno = 0;
    assert(rt_crt_open(open_path, _O_WRONLY | _O_CREAT | _O_EXCL | _O_BINARY, _S_IREAD | _S_IWRITE) == -1);
    assert(errno == EEXIST);

    fd = rt_crt_open(open_path, _O_RDONLY | _O_BINARY);
    assert(fd >= 0);
    char buf[128] = {0};
    assert(rt_crt_read(fd, buf, (unsigned int)plen) == plen);
    assert(strcmp(buf, payload) == 0);
    assert(rt_crt_close(fd) == 0);

    /* 2. rt_crt_fopen read-back + wbx create/collision */
    FILE* f = rt_crt_fopen(open_path, "rb");
    assert(f != NULL);
    char fbuf[128] = {0};
    assert(fread(fbuf, 1, (size_t)plen, f) == (size_t)plen);
    assert(strcmp(fbuf, payload) == 0);
    assert(fclose(f) == 0);

    FILE* fw = rt_crt_fopen(fopen_path, "wbx");
    assert(fw != NULL);
    assert(fwrite("ok", 1, 2, fw) == 2);
    assert(fclose(fw) == 0);

    errno = 0;
    assert(rt_crt_fopen(fopen_path, "wbx") == NULL);
    assert(errno == EEXIST);

    /* 3. rt_crt_unlink on >300-char paths */
    assert(rt_crt_unlink(open_path) == 0);
    assert(rt_crt_unlink(fopen_path) == 0);
    errno = 0;
    assert(rt_crt_unlink(open_path) == -1);
    assert(errno == ENOENT);

    /* 4. rt_crt_rmdir on >300-char subdir */
    ensure_dir_long(subdir_path);
    assert(rt_crt_rmdir(subdir_path) == 0);
    errno = 0;
    assert(rt_crt_rmdir(subdir_path) == -1);
    assert(errno == ENOENT);

    /* 5. Fail closed on NULL and invalid inputs */
    errno = 0;
    assert(rt_crt_open(NULL, _O_RDONLY) == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_fopen(NULL, "rb") == NULL);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_fopen(open_path, NULL) == NULL);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_fopen(open_path, "") == NULL);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_unlink(NULL) == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_rmdir(NULL) == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_open("\xff\xfe/bad", _O_RDONLY) == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_fopen("\xff\xfe/bad", "rb") == NULL);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_unlink("\xff\xfe/bad") == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(rt_crt_rmdir("\xff\xfe/bad") == -1);
    assert(errno == EINVAL);

    /* Clean up nested directories deepest-first using rt_crt_rmdir */
    for (int i = depth - 1; i >= 0; --i) {
        assert(rt_crt_rmdir(dirs[i]) == 0);
    }

    puts("win-crt-open-long-path: PASS");
    return 0;
}
#else
int main(void) {
    puts("win-crt-open-long-path: SKIP (non-Windows)");
    return 0;
}
#endif
