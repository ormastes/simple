/* Selfcheck for platform_win.h rt_process_spawn_async explicit std handle inheritance.
 * Verifies BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010: children spawned by
 * rt_process_spawn_async receive valid redirected stdout/stderr handles via
 * STARTF_USESTDHANDLES + PROC_THREAD_ATTRIBUTE_HANDLE_LIST + bInheritHandles=TRUE,
 * and complete cleanly via rt_process_wait.
 */
#ifndef _WIN32
#include <stdio.h>
int main(void) {
    puts("SKIP: requires native Windows");
    return 77;
}
#else
#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0602
#elif _WIN32_WINNT < 0x0602
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0602
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void rt__shared_dir_list_free(const char** entries, int64_t count) { (void)entries; (void)count; }
static const char* rt__shared_file_text_at_string_data(int64_t value, int64_t* len_out) {
    (void)value; if (len_out) *len_out = 0; return "";
}
static int64_t rt_string_len(int64_t s) { (void)s; return 0; }
static const uint8_t* rt_string_data(int64_t s) { (void)s; return NULL; }
#include "../platform/platform_win.h"

int main(int argc, char** argv) {
    if (argc >= 2 && strcmp(argv[1], "--child") == 0) {
        printf("ASYNC_STDOUT_OK\n");
        fprintf(stderr, "ASYNC_STDERR_OK\n");
        fflush(stdout);
        fflush(stderr);
        return 42;
    }

    char out_path[MAX_PATH];
    char err_path[MAX_PATH];
    char tmp_dir[MAX_PATH];
    DWORD n = GetTempPathA(MAX_PATH, tmp_dir);
    assert(n > 0 && n < MAX_PATH);
    snprintf(out_path, sizeof(out_path), "%srt_win_async_stdio_out_%lu.txt",
             tmp_dir, (unsigned long)GetCurrentProcessId());
    snprintf(err_path, sizeof(err_path), "%srt_win_async_stdio_err_%lu.txt",
             tmp_dir, (unsigned long)GetCurrentProcessId());

    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE hOut = CreateFileA(out_path, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE,
                              &sa, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    HANDLE hErr = CreateFileA(err_path, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE,
                              &sa, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    assert(hOut != INVALID_HANDLE_VALUE && hErr != INVALID_HANDLE_VALUE);

    HANDLE prev_out = GetStdHandle(STD_OUTPUT_HANDLE);
    HANDLE prev_err = GetStdHandle(STD_ERROR_HANDLE);
    assert(SetStdHandle(STD_OUTPUT_HANDLE, hOut));
    assert(SetStdHandle(STD_ERROR_HANDLE, hErr));

    const char* args[1] = { "--child" };
    int64_t pid = rt_process_spawn_async(argv[0], args, 1);

    SetStdHandle(STD_OUTPUT_HANDLE, prev_out);
    SetStdHandle(STD_ERROR_HANDLE, prev_err);
    CloseHandle(hOut);
    CloseHandle(hErr);

    assert(pid > 0);
    int64_t rc = rt_process_wait(pid, 15000);
    assert(rc == 42);

    FILE* fout = fopen(out_path, "rb");
    FILE* ferr = fopen(err_path, "rb");
    assert(fout && ferr);
    char out_buf[128] = {0};
    char err_buf[128] = {0};
    size_t out_n = fread(out_buf, 1, sizeof(out_buf) - 1, fout);
    size_t err_n = fread(err_buf, 1, sizeof(err_buf) - 1, ferr);
    fclose(fout);
    fclose(ferr);
    DeleteFileA(out_path);
    DeleteFileA(err_path);

    assert(out_n > 0 && strstr(out_buf, "ASYNC_STDOUT_OK") != NULL);
    assert(err_n > 0 && strstr(err_buf, "ASYNC_STDERR_OK") != NULL);
    puts("PASS: rt_process_spawn_async inherits stdout and stderr handles via allowlist");
    return 0;
}
#endif
