/* Focused Win32 selfcheck for _SIMPLE_STACK_SET stripping in
 * src/runtime/runtime_process_owned.c (sync bounded + async V2/V3 paths).
 *
 * Build and run on Windows:
 *   clang -std=c11 -O2 -Wall -Wextra -DRT_PROCESS_OWNED_CORE_ONLY \
 *       -I src/runtime -I src/runtime/include \
 *       -o build/rt_process_owned_win32_stack_env_selfcheck.exe \
 *       src/runtime/test/rt_process_owned_win32_stack_env_selfcheck.c \
 *       src/runtime/runtime_process_owned.c
 *   ./build/rt_process_owned_win32_stack_env_selfcheck.exe
 */
#if defined(_WIN32)

#include <windows.h>

#include "runtime.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

static int failures = 0;
static int checks = 0;

static void check(const char* name, int cond, const char* detail) {
    checks++;
    if (cond) {
        printf("  ok   %s\n", name);
    } else {
        printf("  FAIL %s (%s)\n", name, detail);
        failures++;
    }
}

static int has_env_key_ci(const wchar_t* target) {
    LPWCH block = GetEnvironmentStringsW();
    if (!block) return -1;
    size_t tlen = wcslen(target);
    int found = 0;
    for (const wchar_t* e = block; *e; e += wcslen(e) + 1) {
        if (_wcsnicmp(e, target, tlen) == 0 && e[tlen] == L'=') {
            found = 1;
            break;
        }
    }
    FreeEnvironmentStringsW(block);
    return found;
}

static int child_mode(void) {
    /* Verify via raw GetEnvironmentStringsW so even an explicitly empty
     * _SIMPLE_STACK_SET= entry is caught. */
    int marker_present = has_env_key_ci(L"_SIMPLE_STACK_SET");
    if (marker_present < 0) {
        fprintf(stderr, "GetEnvironmentStringsW failed\n");
        return 90;
    }
    if (marker_present != 0) {
        fprintf(stderr, "child inherited _SIMPLE_STACK_SET\n");
        return 91;
    }
    wchar_t control[128];
    DWORD len = GetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", control, 128);
    if (len == 0 || len >= 128 || wcscmp(control, L"preserved") != 0) {
        fprintf(stderr, "child missing control var\n");
        return 92;
    }
    printf("STACK_ENV_CLEAN\n");
    fflush(stdout);
    return 0;
}

static void save_and_clear_marker(wchar_t* saved_name, size_t name_cap,
                                  wchar_t* saved_val, size_t val_cap,
                                  int* had_marker) {
    *had_marker = 0;
    saved_name[0] = L'\0';
    saved_val[0] = L'\0';
    LPWCH block = GetEnvironmentStringsW();
    if (!block) return;
    const wchar_t* target = L"_SIMPLE_STACK_SET";
    size_t tlen = wcslen(target);
    for (const wchar_t* e = block; *e; e += wcslen(e) + 1) {
        if (_wcsnicmp(e, target, tlen) == 0 && e[tlen] == L'=') {
            *had_marker = 1;
            wcsncpy(saved_name, e, tlen < name_cap - 1 ? tlen : name_cap - 1);
            saved_name[tlen < name_cap - 1 ? tlen : name_cap - 1] = L'\0';
            wcsncpy(saved_val, e + tlen + 1, val_cap - 1);
            saved_val[val_cap - 1] = L'\0';
            break;
        }
    }
    FreeEnvironmentStringsW(block);
    if (*had_marker) SetEnvironmentVariableW(saved_name, NULL);
}

static void restore_marker(const wchar_t* key_used,
                           const wchar_t* saved_name,
                           const wchar_t* saved_val,
                           int had_marker) {
    SetEnvironmentVariableW(key_used, NULL);
    SetEnvironmentVariableW(L"_SIMPLE_STACK_SET", NULL);
    if (had_marker) SetEnvironmentVariableW(saved_name, saved_val);
}

static int run_sync_probe(const char* self, const char* label,
                          const wchar_t* key, const wchar_t* val) {
    wchar_t saved_name[64], saved_val[256];
    int had_marker = 0;
    save_and_clear_marker(saved_name, 64, saved_val, 256, &had_marker);
    SetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", L"preserved");
    int seeded = SetEnvironmentVariableW(key, val) != 0;
    int parent_has_before = has_env_key_ci(L"_SIMPLE_STACK_SET");
    if (val[0] == L'\0' && parent_has_before == 0) {
        /* Older Windows CRT/kernel may delete on empty value; do not fake it. */
        restore_marker(key, saved_name, saved_val, had_marker);
        SetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", NULL);
        printf("  note %s: empty-present env var unsupported by OS\n", label);
        return 1;
    }

    char out[4096];
    char err[4096];
    memset(out, 0, sizeof(out));
    memset(err, 0, sizeof(err));
    RtOwnedProcessReceipt r;
    memset(&r, 0, sizeof(r));
    const char* argv[] = {self, "--child", NULL};
    bool ok = rt_process_run_owned_bounded(self, argv, 15000, sizeof(out) - 1,
                                           out, sizeof(out), err, sizeof(err), &r);

    int parent_has_after = has_env_key_ci(L"_SIMPLE_STACK_SET");
    restore_marker(key, saved_name, saved_val, had_marker);
    SetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", NULL);

    check(label,
          seeded && parent_has_before == 1 && parent_has_after == 1 &&
          ok && r.runtime_error == 0 && r.exit_code == 0 &&
          strstr(out, "STACK_ENV_CLEAN") != NULL,
          err[0] ? err : "bounded child inherited marker or lost control var");
    return failures == 0;
}

static void run_async_probe(const char* self, const char* label,
                            const wchar_t* key, const wchar_t* val, int use_v3) {
    wchar_t saved_name[64], saved_val[256];
    int had_marker = 0;
    save_and_clear_marker(saved_name, 64, saved_val, 256, &had_marker);
    SetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", L"preserved");
    int seeded = SetEnvironmentVariableW(key, val) != 0;
    int parent_has_before = has_env_key_ci(L"_SIMPLE_STACK_SET");

    const char* argv[] = {self, "--child", NULL};
    RtOwnedProcessTokenV2 tok;
    RtOwnedProcessStartReceiptV2 srec;
    memset(&tok, 0, sizeof(tok));
    memset(&srec, 0, sizeof(srec));
    bool started = use_v3
        ? rt_process_owned_start_v3(self, argv, NULL, 0, 15000, 200, 4096, &tok, &srec)
        : rt_process_owned_start_v2(self, argv, 15000, 200, 4096, &tok, &srec);

    char out[4096];
    char err[4096];
    size_t out_len = 0, err_len = 0;
    memset(out, 0, sizeof(out));
    memset(err, 0, sizeof(err));
    int terminal = 0;
    if (started && srec.accepted) {
        ULONGLONG deadline = GetTickCount64() + 15000;
        while (GetTickCount64() < deadline) {
            RtOwnedProcessPollReceiptV2 poll;
            memset(&poll, 0, sizeof(poll));
            char chunk_o[1024], chunk_e[1024];
            if (!rt_process_owned_poll_v2(tok, 50, chunk_o, sizeof(chunk_o),
                                          chunk_e, sizeof(chunk_e), &poll)) break;
            if (poll.stdout_bytes_delivered > 0 &&
                out_len + poll.stdout_bytes_delivered < sizeof(out)) {
                memcpy(out + out_len, chunk_o, (size_t)poll.stdout_bytes_delivered);
                out_len += (size_t)poll.stdout_bytes_delivered;
                out[out_len] = '\0';
            }
            if (poll.stderr_bytes_delivered > 0 &&
                err_len + poll.stderr_bytes_delivered < sizeof(err)) {
                memcpy(err + err_len, chunk_e, (size_t)poll.stderr_bytes_delivered);
                err_len += (size_t)poll.stderr_bytes_delivered;
                err[err_len] = '\0';
            }
            if (poll.terminal && poll.stdout_bytes_delivered == 0 &&
                poll.stderr_bytes_delivered == 0) {
                terminal = 1;
                break;
            }
        }
    }
    RtOwnedProcessResultV2 res;
    memset(&res, 0, sizeof(res));
    bool collected = started && srec.accepted && rt_process_owned_collect_v2(tok, &res);

    int parent_has_after = has_env_key_ci(L"_SIMPLE_STACK_SET");
    restore_marker(key, saved_name, saved_val, had_marker);
    SetEnvironmentVariableW(L"SIMPLE_OWNED_STACK_CONTROL", NULL);

    check(label,
          seeded && parent_has_before == 1 && parent_has_after == 1 &&
          started && srec.accepted && terminal && collected &&
          res.reaped && res.exit_code == 0 &&
          strstr(out, "STACK_ENV_CLEAN") != NULL,
          err[0] ? err : "async child inherited marker or lost control var");
}

int main(int argc, char** argv) {
    if (argc == 2 && strcmp(argv[1], "--child") == 0) return child_mode();
    char self[MAX_PATH];
    if (!GetModuleFileNameA(NULL, self, sizeof(self))) {
        fprintf(stderr, "GetModuleFileNameA failed\n");
        return 2;
    }

    (void)run_sync_probe(self, "sync bounded strips canonical _SIMPLE_STACK_SET",
                         L"_SIMPLE_STACK_SET", L"parent-only");
    (void)run_sync_probe(self, "sync bounded strips mixed-case _SiMpLe_StAcK_SeT",
                         L"_SiMpLe_StAcK_SeT", L"mixed-parent");
    (void)run_sync_probe(self, "sync bounded strips empty-present _SIMPLE_STACK_SET",
                         L"_SIMPLE_STACK_SET", L"");
    run_async_probe(self, "async v2 strips canonical _SIMPLE_STACK_SET",
                    L"_SIMPLE_STACK_SET", L"parent-only", 0);
    run_async_probe(self, "async v2 strips mixed-case _SiMpLe_StAcK_SeT",
                    L"_SiMpLe_StAcK_SeT", L"mixed-parent", 0);
    run_async_probe(self, "async v3 strips canonical _SIMPLE_STACK_SET",
                    L"_SIMPLE_STACK_SET", L"parent-only", 1);

    printf("%s: %d failure(s) over %d check(s)\n",
           failures ? "FAIL" : "PASS", failures, checks);
    return failures ? 1 : 0;
}

#else

#include <stdio.h>

int main(void) {
    puts("SKIP: rt_process_owned_win32_stack_env_selfcheck requires a Windows host");
    return 77;
}

#endif
