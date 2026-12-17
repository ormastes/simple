#ifdef _WIN32
#define _CRT_SECURE_NO_WARNINGS
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#include "../platform/runtime_win_long_path.h"

static void fail_msg(const char* msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    exit(1);
}

static void assert_true(int cond, const char* msg) {
    if (!cond) fail_msg(msg);
}

static void remove_file_w(const wchar_t* path) {
    if (path) DeleteFileW(path);
}

static void remove_dir_w(const wchar_t* path) {
    if (path) RemoveDirectoryW(path);
}

int main(void) {
    wchar_t orig_temp[4096];
    DWORD orig_len = GetEnvironmentVariableW(L"TEMP", orig_temp, 4096);
    assert_true(orig_len > 0 && orig_len < 4096, "host TEMP environment variable must be set");

    /* Base sandbox under host %TEMP% */
    wchar_t base_dir[4096];
    _snwprintf(base_dir, 4096, L"%ls\\simple_win_duality_test_%lu",
               orig_temp, (unsigned long)GetCurrentProcessId());
    base_dir[4095] = L'\0';
    CreateDirectoryW(base_dir, NULL);

    /* (a) + (b): Non-ASCII Unicode %TEMP% (Hangul U+C784 U+C2DC + Latin U+00E9) + /tmp/... mapping + create/write/read/rename */
    wchar_t unicode_temp[4096];
    _snwprintf(unicode_temp, 4096, L"%ls\\\xC784\xC2DC_caf\x00E9_tmp", base_dir);
    unicode_temp[4095] = L'\0';
    assert_true(CreateDirectoryW(unicode_temp, NULL) || GetLastError() == ERROR_ALREADY_EXISTS,
                "failed to create Unicode TEMP directory");
    assert_true(SetEnvironmentVariableW(L"TEMP", unicode_temp),
                "SetEnvironmentVariableW(TEMP, unicode_temp) failed");

    char mapped[8192];
    int map_rc = rt_win_map_tmp("/tmp/hello_duality.txt", strlen("/tmp/hello_duality.txt"), mapped, sizeof(mapped));
    assert_true(map_rc == 1, "/tmp/hello_duality.txt must resolve via TEMP");
    assert_true(strstr(mapped, "hello_duality.txt") != NULL, "mapped path must keep leaf filename");
    assert_true(strstr(mapped, "\xEC\x9E\x84\xEC\x8B\x9C_caf\xC3\xA9_tmp") != NULL,
                "mapped UTF-8 path must carry Unicode TEMP");

    char untouched[128] = {0};
    int no_map = rt_win_map_tmp("/tmpx/other.txt", strlen("/tmpx/other.txt"), untouched, sizeof(untouched));
    assert_true(no_map == 0, "/tmpx/other.txt must return 0 (unmapped)");
    char* dup_unmapped = rt_win_dup_file_path("/tmpx/other.txt", strlen("/tmpx/other.txt"));
    assert_true(dup_unmapped != NULL && strcmp(dup_unmapped, "/tmpx/other.txt") == 0,
                "/tmpx/other.txt must not be rewritten as /tmp");
    free(dup_unmapped);

    char* dup_path = rt_win_dup_file_path("/tmp/roundtrip.txt", strlen("/tmp/roundtrip.txt"));
    assert_true(dup_path != NULL, "rt_win_dup_file_path failed");
    wchar_t* wide_roundtrip = rt_win_long_path_widen(dup_path);
    assert_true(wide_roundtrip != NULL, "rt_win_long_path_widen failed on Unicode TEMP path");

    HANDLE fh = CreateFileW(wide_roundtrip, GENERIC_WRITE, FILE_SHARE_READ, NULL,
                            CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    assert_true(fh != INVALID_HANDLE_VALUE, "CreateFileW failed on Unicode TEMP path");
    const char* payload = "simple-unicode-tmp-roundtrip-v1\n";
    DWORD written = 0;
    assert_true(WriteFile(fh, payload, (DWORD)strlen(payload), &written, NULL) && written == strlen(payload),
                "WriteFile failed on Unicode TEMP path");
    CloseHandle(fh);

    FILE* rf = rt_win_fopen_read_shared(dup_path);
    assert_true(rf != NULL, "rt_win_fopen_read_shared failed on Unicode TEMP path");
    char buf[128];
    memset(buf, 0, sizeof(buf));
    size_t nread = fread(buf, 1, sizeof(buf) - 1, rf);
    fclose(rf);
    assert_true(nread == strlen(payload) && strcmp(buf, payload) == 0,
                "Unicode TEMP roundtrip payload mismatch");

    /* Test rename inside Unicode TEMP */
    char* dup_renamed = rt_win_dup_file_path("/tmp/roundtrip_renamed.txt", strlen("/tmp/roundtrip_renamed.txt"));
    assert_true(dup_renamed != NULL, "rt_win_dup_file_path renamed failed");
    assert_true(rt_win_long_path_rename(dup_path, dup_renamed) == 1,
                "rt_win_long_path_rename failed in Unicode TEMP");
    FILE* rf2 = rt_win_fopen_read_shared(dup_renamed);
    assert_true(rf2 != NULL, "rt_win_fopen_read_shared failed after rename");
    fclose(rf2);
    wchar_t* wide_renamed = rt_win_long_path_widen(dup_renamed);
    remove_file_w(wide_renamed);
    free(wide_renamed);
    free(dup_renamed);
    free(wide_roundtrip);
    free(dup_path);

    /* (c) Long path > 260 characters normalizes to \\?\ prefix and roundtrips */
    SetEnvironmentVariableW(L"TEMP", orig_temp);
    wchar_t long_root[4096];
    _snwprintf(long_root, 4096, L"%ls\\long_branch", base_dir);
    CreateDirectoryW(long_root, NULL);
    wchar_t seg_dir[4096];
    wcscpy(seg_dir, long_root);
    for (int i = 0; i < 4; i++) {
        wchar_t step[128];
        _snwprintf(step, 128, L"\\segment_directory_padding_0123456789_%d", i);
        wcscat(seg_dir, step);
        wchar_t ext_dir[4200];
        _snwprintf(ext_dir, 4200, L"\\\\?\\%ls", seg_dir);
        CreateDirectoryW(ext_dir, NULL);
    }
    wchar_t long_file_w[4200];
    _snwprintf(long_file_w, 4200, L"%ls\\very_long_leaf_filename_exceeding_max_path_limit_for_duality_selfcheck.txt", seg_dir);
    assert_true(wcslen(long_file_w) > 280, "long test path must exceed MAX_PATH (260)");

    int utf8_len = WideCharToMultiByte(CP_UTF8, 0, long_file_w, -1, NULL, 0, NULL, NULL);
    assert_true(utf8_len > 280, "UTF-8 conversion failed for long path");
    char* long_utf8 = (char*)malloc((size_t)utf8_len);
    WideCharToMultiByte(CP_UTF8, 0, long_file_w, -1, long_utf8, utf8_len, NULL, NULL);

    wchar_t* widened_long = rt_win_long_path_widen(long_utf8);
    assert_true(widened_long != NULL, "rt_win_long_path_widen failed for >260 char path");
    assert_true(wcsncmp(widened_long, L"\\\\?\\", 4) == 0,
                "widened >260 char path must normalize with \\\\?\\ prefix");

    HANDLE lfh = CreateFileW(widened_long, GENERIC_WRITE, FILE_SHARE_READ, NULL,
                             CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    assert_true(lfh != INVALID_HANDLE_VALUE, "CreateFileW failed on >260 char path");
    const char* long_payload = "long-path-ok\n";
    DWORD lw = 0;
    assert_true(WriteFile(lfh, long_payload, (DWORD)strlen(long_payload), &lw, NULL) && lw == strlen(long_payload),
                "WriteFile failed on >260 char path");
    CloseHandle(lfh);

    FILE* lrf = rt_win_fopen_read_shared(long_utf8);
    assert_true(lrf != NULL, "rt_win_fopen_read_shared failed on >260 char path");
    memset(buf, 0, sizeof(buf));
    size_t ln = fread(buf, 1, sizeof(buf) - 1, lrf);
    fclose(lrf);
    assert_true(ln == strlen(long_payload) && strcmp(buf, long_payload) == 0,
                "long path readback mismatch");

    remove_file_w(widened_long);
    free(widened_long);
    free(long_utf8);

    /* Cleanup nested long dirs from deepest up */
    for (int depth = 4; depth >= 1; depth--) {
        wchar_t cur[4096];
        wcscpy(cur, long_root);
        for (int i = 0; i < depth; i++) {
            wchar_t step[128];
            _snwprintf(step, 128, L"\\segment_directory_padding_0123456789_%d", i);
            wcscat(cur, step);
        }
        wchar_t ext[4200];
        _snwprintf(ext, 4200, L"\\\\?\\%ls", cur);
        remove_dir_w(ext);
    }
    remove_dir_w(long_root);
    remove_dir_w(unicode_temp);
    remove_dir_w(base_dir);

    /* (d) Negative / invalid inputs fail closed cleanly */
    assert_true(rt_win_long_path_widen(NULL) == NULL, "NULL path must return NULL");
    assert_true(rt_win_fopen_read_shared("") == NULL, "empty path must fail open with NULL");

    char tiny[4];
    assert_true(rt_win_map_tmp("/tmp/exceeds_tiny_buffer.txt", strlen("/tmp/exceeds_tiny_buffer.txt"), tiny, sizeof(tiny)) == -1,
                "tiny output buffer must reject with -1");

    const unsigned char bad_utf8[] = { 'C', ':', '\\', 0xFF, 0xFE, 0 };
    assert_true(rt_win_long_path_widen((const char*)bad_utf8) == NULL,
                "invalid UTF-8 bytes must return NULL");

    assert_true(rt_win_fopen_read_shared("Z:\\nonexistent_bad_drive_path\\bad<file>?.txt") == NULL,
                "invalid drive / illegal characters must fail closed with NULL");

    printf("PASS: Windows path duality & long/Unicode TEMP selfcheck succeeded\n");
    return 0;
}
#else
#include <stdio.h>
int main(void) {
    printf("SKIP: Windows-only path duality selfcheck\n");
    return 0;
}
#endif
