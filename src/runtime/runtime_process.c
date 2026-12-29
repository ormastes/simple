#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

/*
 * Piped-process support for the editor LSP transport.
 *
 * Implements rt_process_spawn_piped / rt_process_write_stdin /
 * rt_process_read_stdout / rt_process_is_alive.
 *
 * rt_process_kill is provided by platform/unix_common.h (raw-pid kill).
 *
 * Design:
 * - Static process table keyed by PID (linear scan, max 16 entries)
 * - rt_process_spawn_piped returns the real OS PID as the handle
 * - rt_process_is_alive reports death while retaining stdout until explicit close
 * - rt_process_read_stdout is non-blocking (O_NONBLOCK); returns "" if no data
 * - Single static read buffer per call (same pattern as runtime_fork.c)
 *
 * Build: cc -c -fPIC -O2 -std=gnu11 -I src/runtime src/runtime/runtime_process.c
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#ifdef _WIN32
#if !defined(_WIN32_WINNT) || _WIN32_WINNT < 0x0600
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#endif

#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif

#include "runtime.h"
#include "runtime_process_observer_private.h"
#include "runtime_local_unix_bridge_v1.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <time.h>
#include "runtime_process_utf8_private.h"
#include "runtime_capture_splice_private.h"

/* Versioned value receipt: [1, state, exit_code, native_error].
 * state 0=pending (including output not drained), 1=exited with actual status,
 * -1=invalid owner/provider failure. Never infer exit0 from close/liveness. */
SplArray* simple_piped_receipt_new_v1(int64_t state, int64_t code, int64_t error) {
    SplArray* receipt = rt_array_new(4);
    if (!receipt) return NULL;
    if (!rt_array_push(receipt, rt_value_int(1)) ||
        !rt_array_push(receipt, rt_value_int(state)) ||
        !rt_array_push(receipt, rt_value_int(code)) ||
        !rt_array_push(receipt, rt_value_int(error))) {
        rt_array_free(receipt);
        return NULL;
    }
    return receipt;
}
#define piped_exit_status_receipt simple_piped_receipt_new_v1


/* Ref V1 narrows inputs before reserving a process slot. Legacy PID callers
 * retain their existing argument policy. cmd_len is explicit: never strlen an
 * untrusted command before checking embedded NUL and its declared length. */
#define PIPED_REF_MAX_ARGS_V1 64
static bool piped_ref_spawn_input_valid_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    if (!cmd || cmd_len <= 0 || (uint64_t)cmd_len > SIZE_MAX - 1 ||
        memchr(cmd, '\0', (size_t)cmd_len) || cmd[cmd_len] != '\0') return false;
    int64_t count = args ? rt_array_len(args) : 0;
    if (count < 0 || count > PIPED_REF_MAX_ARGS_V1) return false;
    for (int64_t i = 0; i < count; i++) {
        int64_t value = rt_array_get(args, i);
        int64_t length = rt_string_len(value);
        const uint8_t* data = rt_string_data(value);
        if (length < 0 || !data || (uint64_t)length > SIZE_MAX ||
            memchr(data, '\0', (size_t)length)) return false;
    }
    return true;
}

/* Byte reads first hand back any incomplete UTF-8 prefix a previous TEXT read
 * of the same stream held, so mixing text and byte reads never drops or
 * reorders a byte. Returns the count copied; the remainder stays held. */
static int64_t piped_tail_take(struct PipedUtf8Tail* tail, uint8_t* out, int64_t cap) {
    int64_t count = tail->len < cap ? (int64_t)tail->len : cap;
    if (count <= 0) return 0;
    memcpy(out, tail->bytes, (size_t)count);
    memmove(tail->bytes, tail->bytes + count, (size_t)(tail->len - count));
    tail->len = (uint8_t)(tail->len - count);
    return count;
}
#if defined(__APPLE__)
#include <libproc.h>
#include <mach-o/dyld.h>
#endif
#if defined(__FreeBSD__)
#include <sys/sysctl.h>
#endif

#if defined(SIMPLE_CORE_C_STANDALONE)
#ifdef _WIN32
#include <windows.h>
#else
#include <errno.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

/*
 * The standalone core-C archive does not compile platform/platform.h, whose
 * normal hosted owner provides these two lifecycle helpers. MCP and LSP keep
 * process sessions in their reachable entry closure even when startup only
 * performs initialize/tools-list, so leaving the symbols absent makes a fresh
 * native server abort in dyld before main.
 */
/* A pid that fits the OS type. 4294967295 would become -1 as pid_t, and
 * kill(-1) signals every process of the user. */
static bool rt_pid_is_valid(int64_t pid) {
#ifdef _WIN32
    return pid > 0 && pid <= UINT32_MAX;
#else
    return pid > 0 && pid <= INT32_MAX;
#endif
}

bool rt_process_is_running(int64_t pid) {
    if (!rt_pid_is_valid(pid)) return false;
#ifdef _WIN32
    HANDLE process = OpenProcess(SYNCHRONIZE, FALSE, (DWORD)pid);
    if (!process) return false;
    DWORD status = WaitForSingleObject(process, 0);
    CloseHandle(process);
    return status == WAIT_TIMEOUT;
#else
    int status = 0;
    pid_t waited = waitpid((pid_t)pid, &status, WNOHANG);
    if (waited == 0) return true;
    if (waited == (pid_t)pid) return false;
    if (errno == ECHILD) return kill((pid_t)pid, 0) == 0 || errno == EPERM;
    return false;
#endif
}

/* One owner for the pid-reuse guard's birth identity: the per-OS arms
 * (Linux, macOS, FreeBSD, Windows) live in runtime_process_tree.c and are
 * shared with runtime_process_owned.c. */
/* Any pid, not only a child. Here because the default native link and the
 * core-C link both take this file. */
bool rt_process_exists(int64_t pid) {
    if (!rt_pid_is_valid(pid)) return false;
#if defined(_WIN32)
    HANDLE process = OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)pid);
    if (!process) return GetLastError() == ERROR_ACCESS_DENIED;
    /* Not the exit code: exit 259 would read as STILL_ACTIVE forever. */
    DWORD status = WaitForSingleObject(process, 0);
    CloseHandle(process);
    return status == WAIT_TIMEOUT;
#else
    return kill((pid_t)pid, 0) == 0 || errno == EPERM;
#endif
}

/* rt_process_start_identity lives next to rt_proc_start_time in
 * runtime_process_tree.c so Rust-seed builds (which exclude runtime_process.c
 * but compile runtime_process_tree.c) export it without a Windows trap stub. */

bool rt_process_kill(int64_t pid) {
    if (!rt_pid_is_valid(pid)) return false;
#ifdef _WIN32
    HANDLE process = OpenProcess(PROCESS_TERMINATE | SYNCHRONIZE, FALSE, (DWORD)pid);
    if (!process) return false;
    BOOL terminated = TerminateProcess(process, 1);
    if (terminated) WaitForSingleObject(process, 1000);
    CloseHandle(process);
    return terminated != 0;
#else
    if (kill((pid_t)pid, SIGTERM) != 0) {
        return false;
    }
    int status = 0;
    for (int i = 0; i < 10; i++) {
        pid_t w = waitpid((pid_t)pid, &status, WNOHANG);
        if (w == (pid_t)pid) return true;
        if (w < 0 && errno == ECHILD && !rt_process_is_running(pid)) {
            return true;
        }
        usleep(10000);
    }
    if (kill((pid_t)pid, SIGKILL) != 0) {
        if (errno == ESRCH) {
            (void)waitpid((pid_t)pid, &status, WNOHANG);
            return true;
        }
        return false;
    }
    for (;;) {
        pid_t w = waitpid((pid_t)pid, &status, 0);
        if (w == (pid_t)pid) return true;
        if (w < 0 && errno == EINTR) continue;
        break;
    }
    for (int i = 0; i < 50; i++) {
        if (!rt_process_is_running(pid)) return true;
        usleep(10000);
    }
    return !rt_process_is_running(pid);
#endif
}
#endif

static SplArray* process_capture_result(const char* stdout_text, size_t stdout_len,
                                       const char* stderr_text, size_t stderr_len,
                                       int64_t code, int timed_out, int64_t timeout_ms, int raw_bytes,
                                       int64_t byte_limit) {
    const char* out = stdout_text ? stdout_text : "";
    const char* err = stderr_text ? stderr_text : "";
    if (!stdout_text) stdout_len = 0;
    if (!stderr_text) stderr_len = 0;
    char* timeout_error = NULL;
    if (timed_out) {
        char marker[96];
        snprintf(marker, sizeof(marker), "[TIMEOUT: Process killed after %lldms]", (long long)timeout_ms);
        size_t err_len = stderr_len;
        size_t marker_len = strlen(marker);
        timeout_error = (char*)malloc(err_len + marker_len + 2);
        if (timeout_error) {
            memcpy(timeout_error, err, err_len);
            if (err_len > 0) timeout_error[err_len++] = '\n';
            memcpy(timeout_error + err_len, marker, marker_len + 1);
            err = timeout_error;
            stderr_len = err_len + marker_len;
        }
    }
    SplArray* result;
    if (raw_bytes) {
        if (byte_limit >= 0 && stdout_len > (uint64_t)byte_limit) stdout_len = (size_t)byte_limit;
        if (byte_limit >= 0 && stderr_len > (uint64_t)byte_limit) stderr_len = (size_t)byte_limit;
        SplArray* out_bytes = rt_array_new((int64_t)stdout_len);
        SplArray* err_bytes = rt_array_new((int64_t)stderr_len);
        for (size_t i = 0; i < stdout_len; ++i) rt_array_push(out_bytes, rt_value_int((uint8_t)out[i]));
        for (size_t i = 0; i < stderr_len; ++i) rt_array_push(err_bytes, rt_value_int((uint8_t)err[i]));
        int64_t tuple = rt_tuple_new(3);
        rt_tuple_set(tuple, 0, (int64_t)(uintptr_t)out_bytes);
        rt_tuple_set(tuple, 1, (int64_t)(uintptr_t)err_bytes);
        rt_tuple_set(tuple, 2, rt_value_int(code));
        result = (SplArray*)(uintptr_t)tuple;
    } else {
        result = rt_array_new(3);
        rt_array_push(result, rt_string_new((const uint8_t*)out, (uint64_t)stdout_len));
        rt_array_push(result, rt_string_new((const uint8_t*)err, (uint64_t)stderr_len));
        rt_array_push(result, rt_value_int(code));
    }
    free(timeout_error);
    return result;
}

static SplArray* process_timeout_result(const char* stdout_text, const char* stderr_text,
                                       int64_t code, int timed_out, int64_t timeout_ms) {
    return process_capture_result(stdout_text, stdout_text ? strlen(stdout_text) : 0,
                                  stderr_text, stderr_text ? strlen(stderr_text) : 0,
                                  code, timed_out, timeout_ms, 0, -1);
}

#ifdef _WIN32

/* Windows process timeout/capture owner. */
#include <windows.h>
#include "runtime_process_environment_private.h"
#ifndef PSAPI_VERSION
#define PSAPI_VERSION 2
#endif
#include <psapi.h>
#include "platform/windows_command_line_private.h"
#include "platform/windows_program_resolve_private.h"
#include "platform/win_crash_mode_private.h"
#include "platform/spl_win_utf16_private.h"

/* Peak working set (KiB) of the child reaped by the most recent
 * win_process_run_capture on this thread; -1 = not measured. */
#if defined(_MSC_VER)
static __declspec(thread) int64_t win_last_child_peak_rss_kib = -1;
#else
static _Thread_local int64_t win_last_child_peak_rss_kib = -1;
#endif
/* Peak commit (KiB) of the same child: PeakPagefileUsage, the process's own
 * peak private commit (not its children). -1 = not measured. */
#if defined(_MSC_VER)
static __declspec(thread) int64_t win_last_child_peak_commit_kib = -1;
#else
static _Thread_local int64_t win_last_child_peak_commit_kib = -1;
#endif
/* User+kernel CPU (ms) of the same child, from GetProcessTimes; -1 = not measured. */
#if defined(_MSC_VER)
static __declspec(thread) int64_t win_last_child_cpu_ms = -1;
#else
static _Thread_local int64_t win_last_child_cpu_ms = -1;
#endif

static int64_t win_child_cpu_ms(HANDLE process) {
    FILETIME created, exited, kernel, user;
    if (!GetProcessTimes(process, &created, &exited, &kernel, &user)) return -1;
    ULARGE_INTEGER k, u;
    k.LowPart = kernel.dwLowDateTime; k.HighPart = kernel.dwHighDateTime;
    u.LowPart = user.dwLowDateTime; u.HighPart = user.dwHighDateTime;
    return (int64_t)((k.QuadPart + u.QuadPart) / 10000ULL); /* 100ns -> ms */
}

struct WinCapture {
    char* data;
    size_t len;
    size_t cap;
    uint64_t total;
    size_t limit;
    size_t head_len;
    size_t tail_len;
    size_t tail_start;
    int raw_prefix;
    int fail_on_overflow;
    int overflowed;
};

#define WIN_CAPTURE_MARKER_MAX 96U

static int win_capture_append(struct WinCapture* capture, const char* bytes, size_t len) {
    if (capture->fail_on_overflow) {
        if (UINT64_MAX - capture->total < len) capture->total = UINT64_MAX;
        else capture->total += (uint64_t)len;
        if (capture->total > (uint64_t)capture->limit) {
            capture->overflowed = 1;
            return 1;
        }
        size_t needed = capture->len + len + 1;
        if (needed > capture->cap) {
            size_t max_cap = capture->limit + 1;
            size_t new_cap = capture->cap ? capture->cap : 4096;
            while (new_cap < needed) {
                if (new_cap > max_cap / 2) { new_cap = max_cap; break; }
                new_cap *= 2;
            }
            if (new_cap > max_cap) new_cap = max_cap;
            char* grown = (char*)realloc(capture->data, new_cap);
            if (!grown) return 0;
            capture->data = grown;
            capture->cap = new_cap;
        }
        memcpy(capture->data + capture->len, bytes, len);
        capture->len += len;
        capture->data[capture->len] = '\0';
        return 1;
    }
    if (capture->raw_prefix) {
        size_t keep = capture->limit - capture->len;
        if (len > keep) len = keep;
        if (!len) return 1;
        size_t needed = capture->len + len + 1;
        if (needed > capture->cap) {
            size_t next = capture->cap ? capture->cap : 4096;
            while (next < needed) next *= 2;
            char* grown = (char*)realloc(capture->data, next);
            if (!grown) return 0;
            capture->data = grown;
            capture->cap = next;
        }
        memcpy(capture->data + capture->len, bytes, len);
        capture->len += len;
        capture->data[capture->len] = '\0';
        return 1;
    }
    if (capture->limit == SIZE_MAX) {
        if (capture->len > SIZE_MAX - len - 1) return 0;
        size_t needed = capture->len + len + 1;
        if (needed > capture->cap) {
            size_t new_cap = capture->cap ? capture->cap : 4096;
            while (new_cap < needed) {
                if (new_cap > SIZE_MAX / 2) { new_cap = needed; break; }
                new_cap *= 2;
            }
            char* grown = (char*)realloc(capture->data, new_cap);
            if (!grown) return 0;
            capture->data = grown;
            capture->cap = new_cap;
        }
        memcpy(capture->data + capture->len, bytes, len);
        capture->len += len;
        capture->data[capture->len] = '\0';
        return 1;
    }

    if (UINT64_MAX - capture->total < len) capture->total = UINT64_MAX;
    else capture->total += (uint64_t)len;
    if (!capture->data) {
        if (capture->limit > SIZE_MAX - WIN_CAPTURE_MARKER_MAX - 1U) return 0;
        capture->cap = capture->limit + WIN_CAPTURE_MARKER_MAX + 1U;
        capture->data = (char*)malloc(capture->cap);
        if (!capture->data) return 0;
    }

    size_t head_limit = capture->limit / 2U + capture->limit % 2U;
    rt_capture_ring_append(capture->data, &capture->head_len, head_limit,
                           capture->data + head_limit, capture->limit / 2U,
                           &capture->tail_start, &capture->tail_len, bytes, len);
    return 1;
}

static void win_capture_finish(struct WinCapture* capture) {
    if (capture->raw_prefix || capture->fail_on_overflow) return;
    if (capture->limit == SIZE_MAX || !capture->data) return;
    size_t head_limit = capture->limit / 2U + capture->limit % 2U;
    char* tail = capture->data + head_limit;
    if (capture->tail_start != 0 && capture->tail_len != 0) {
        rt_capture_reverse_bytes(tail, capture->tail_start);
        rt_capture_reverse_bytes(tail + capture->tail_start, capture->tail_len - capture->tail_start);
        rt_capture_reverse_bytes(tail, capture->tail_len);
    }
    capture->len = rt_capture_splice_tail(capture->data, capture->head_len, tail,
                                          capture->tail_len, capture->total);
    capture->data[capture->len] = '\0';
}

static void win_close_handle(HANDLE* handle) {
    if (*handle && *handle != INVALID_HANDLE_VALUE) CloseHandle(*handle);
    *handle = NULL;
}

static int win_capture_drain(HANDLE pipe, struct WinCapture* capture, size_t budget) {
    size_t drained = 0;
    for (;;) {
        DWORD available = 0;
        if (!PeekNamedPipe(pipe, NULL, 0, NULL, &available, NULL)) {
            return GetLastError() == ERROR_BROKEN_PIPE;
        }
        if (available == 0 || drained >= budget) return 1;

        DWORD chunk = available > 65536 ? 65536 : available;
        size_t remaining = budget - drained;
        if (remaining < chunk) chunk = (DWORD)remaining;
        char bytes[65536];
        DWORD read_count = 0;
        if (!ReadFile(pipe, bytes, chunk, &read_count, NULL)) {
            return GetLastError() == ERROR_BROKEN_PIPE;
        }
        drained += (size_t)read_count;
        if (!win_capture_append(capture, bytes, (size_t)read_count)) return 0;
        if (capture->overflowed) return 1;
        if (read_count == 0) return 1;
    }
}

/* Both capture modes receive UTF-8 text at the public command/argv ABI. */
static wchar_t* win_capture_command_wide(const char* value) {
    return spl_win_utf8_to_wide(value, -1, MB_ERR_INVALID_CHARS, malloc, free, NULL);
}

static wchar_t* win_capture_environment(void) {
    LPWCH source = GetEnvironmentStringsW();
    if (!source) return NULL;
    size_t total = 2;
    for (const wchar_t* entry = source; *entry; entry += wcslen(entry) + 1) {
        size_t len = wcslen(entry);
        if (total > SIZE_MAX / sizeof(wchar_t) - len - 1) {
            FreeEnvironmentStringsW(source);
            return NULL;
        }
        total += len + 1;
    }
    wchar_t* filtered = (wchar_t*)calloc(total, sizeof(wchar_t));
    if (filtered) {
        wchar_t* out = filtered;
        for (const wchar_t* entry = source; *entry; entry += wcslen(entry) + 1) {
            size_t len = wcslen(entry);
            if (_wcsnicmp(entry, L"_SIMPLE_STACK_SET=", sizeof(L"_SIMPLE_STACK_SET=") / sizeof(wchar_t) - 1) != 0) {
                memcpy(out, entry, (len + 1) * sizeof(wchar_t));
                out += len + 1;
            }
        }
    }
    FreeEnvironmentStringsW(source);
    return filtered;
}

static int win_launch_admission_check_v1(int64_t expires_at_unix_ms) {
    FILETIME sampled;
    ULARGE_INTEGER ticks;
    GetSystemTimeAsFileTime(&sampled);
    ticks.LowPart = sampled.dwLowDateTime; ticks.HighPart = sampled.dwHighDateTime;
    if (expires_at_unix_ms <= 0 || ticks.QuadPart < 116444736000000000ULL) return -1;
    uint64_t milliseconds = (ticks.QuadPart - 116444736000000000ULL) / 10000ULL;
    if (milliseconds > INT64_MAX) return -1;
    return (int64_t)milliseconds >= expires_at_unix_ms ? 1 : 0;
}

static SplArray* win_process_run_capture_environment_v1(const char* cmd, uint64_t cmd_len, SplArray* args,
                                         int64_t timeout_ms, int64_t max_output_bytes, int raw_bytes,
        const wchar_t* child_environment, int explicit_environment, int64_t* flags,
        int64_t expires_at_unix_ms, int fail_on_overflow) {
    if(flags)*flags=8; /* provider failure until the complete owner finishes */
    const char* failure = NULL;
    const char** child_args = NULL;
    char* cmd_c = NULL;
    wchar_t* wide_app = NULL;
    wchar_t* wide_command = NULL;
    wchar_t* wide_environment = NULL;
    HANDLE stdout_read = NULL;
    HANDLE stdout_write = NULL;
    HANDLE stderr_read = NULL;
    HANDLE stderr_write = NULL;
    HANDLE null_input = NULL;
    HANDLE job = NULL;
    LPPROC_THREAD_ATTRIBUTE_LIST attributes = NULL;
    int attributes_initialized = 0;
    win_last_child_peak_rss_kib = -1;
    win_last_child_peak_commit_kib = -1;
    win_last_child_cpu_ms = -1;
    PROCESS_INFORMATION process = {0};
    struct WinCapture stdout_capture = {0};
    struct WinCapture stderr_capture = {0};
    int assigned_to_job = 0;
    int process_done = 0;
    int timed_out = 0;
    int overflow = 0;
    int usercode_may_run = 0;
    int64_t admission_outcome = 0;
    int64_t code = -1;

    if (raw_bytes && (timeout_ms < 0 || max_output_bytes < 0 || max_output_bytes > 16777216)) {
        return process_capture_result("", 0, "", 0, -1, 0, timeout_ms, 1, 0);
    }

    if (!cmd || cmd_len == 0 || cmd_len > SIZE_MAX - 1 || memchr(cmd, '\0', (size_t)cmd_len)) {
        return process_capture_result("", 0, raw_bytes ? "" : "missing command", raw_bytes ? 0 : 15, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    }
    if (max_output_bytes < -1 ||
        (max_output_bytes >= 0 && (uint64_t)max_output_bytes > SIZE_MAX - WIN_CAPTURE_MARKER_MAX - 1U)) {
        return process_capture_result("", 0, "", 0, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    }
    stdout_capture.limit = max_output_bytes < 0 ? SIZE_MAX : (size_t)max_output_bytes;
    stderr_capture.limit = stdout_capture.limit;
    stdout_capture.raw_prefix = stderr_capture.raw_prefix = raw_bytes;
    stdout_capture.fail_on_overflow = stderr_capture.fail_on_overflow = fail_on_overflow;
    cmd_c = (char*)malloc((size_t)cmd_len + 1);
    if (!cmd_c) return process_capture_result("", 0, raw_bytes ? "" : "process spawn failed", raw_bytes ? 0 : 20, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    memcpy(cmd_c, cmd, (size_t)cmd_len);
    cmd_c[cmd_len] = '\0';

    int64_t argc = args ? rt_array_len(args) : 0;
    if (argc < 0 || (uint64_t)argc > SIZE_MAX / sizeof(char*)) {
        failure = "process spawn failed";
        goto finish;
    }
    if (argc > 0) {
        child_args = (const char**)malloc(sizeof(char*) * (size_t)argc);
        if (!child_args) {
            failure = "process spawn failed";
            goto finish;
        }
        for (int64_t i = 0; i < argc; i++) {
            int64_t value = rt_array_get(args, i);
            const uint8_t* data = rt_string_data(value);
            if (raw_bytes && (!data || memchr(data, '\0', (size_t)rt_string_len(value)))) {
                failure = "invalid process argument";
                goto finish;
            }
            child_args[i] = (const char*)(data ? data : (const uint8_t*)"");
        }
    }
    if (win_resolve_command_wide(cmd_c, child_args, argc, &wide_app, &wide_command)) {
        wide_environment = explicit_environment ? (wchar_t*)child_environment : win_capture_environment();
    }
    if (!wide_app || !wide_command || !wide_environment) {
        failure = "process spawn failed";
        goto finish;
    }

    SECURITY_ATTRIBUTES security = {sizeof(security), NULL, TRUE};
    if (!CreatePipe(&stdout_read, &stdout_write, &security, 0) ||
        !SetHandleInformation(stdout_read, HANDLE_FLAG_INHERIT, 0) ||
        !CreatePipe(&stderr_read, &stderr_write, &security, 0) ||
        !SetHandleInformation(stderr_read, HANDLE_FLAG_INHERIT, 0)) {
        failure = "process spawn failed";
        goto finish;
    }
    null_input = CreateFileA("NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                             &security, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (null_input == INVALID_HANDLE_VALUE) {
        failure = "process spawn failed";
        goto finish;
    }

    job = CreateJobObjectA(NULL, NULL);
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(job, JobObjectExtendedLimitInformation,
                                          &limits, sizeof(limits))) {
        failure = "process spawn failed";
        goto finish;
    }

    SIZE_T attributes_size = 0;
    (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attributes_size);
    if (attributes_size == 0) {
        failure = "process spawn failed";
        goto finish;
    }
    attributes = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attributes_size);
    if (!attributes || !InitializeProcThreadAttributeList(attributes, 1, 0, &attributes_size)) {
        failure = "process spawn failed";
        goto finish;
    }
    attributes_initialized = 1;
    HANDLE inherited[] = {null_input, stdout_write, stderr_write};
    if (!UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                                   inherited, sizeof(inherited), NULL, NULL)) {
        failure = "process spawn failed";
        goto finish;
    }

    STARTUPINFOEXW startup = {0};
    startup.StartupInfo.cb = sizeof(startup);
    startup.lpAttributeList = attributes;
    startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    startup.StartupInfo.hStdInput = null_input;
    startup.StartupInfo.hStdOutput = stdout_write;
    startup.StartupInfo.hStdError = stderr_write;
    rt_win_suppress_crash_modal();
    DWORD creation_flags = CREATE_SUSPENDED | EXTENDED_STARTUPINFO_PRESENT | CREATE_NO_WINDOW;
    if (expires_at_unix_ms > 0) {
        int admitted = win_launch_admission_check_v1(expires_at_unix_ms);
        if (admitted != 0) {
            admission_outcome = admitted > 0 ? 32 : 64;
            failure = "process launch admission rejected before CreateProcess";
            goto finish;
        }
    }
    BOOL launched = CreateProcessW(wide_app, wide_command, NULL, NULL, TRUE,
        creation_flags | CREATE_UNICODE_ENVIRONMENT, wide_environment, NULL,
        &startup.StartupInfo, &process);
    if (!launched) {
        failure = "process spawn failed";
        goto finish;
    }
    if (!AssignProcessToJobObject(job, process.hProcess)) {
        failure = "process spawn failed";
        goto finish;
    }
    assigned_to_job = 1;
    if (expires_at_unix_ms > 0) {
        int admitted = win_launch_admission_check_v1(expires_at_unix_ms);
        if (admitted != 0) {
            admission_outcome = admitted > 0 ? 32 : 64;
            failure = "process launch admission rejected while suspended";
            goto finish;
        }
    }
    usercode_may_run = 1; /* ResumeThread errors are conservatively uncertain */
    if (ResumeThread(process.hThread) == (DWORD)-1) {
        failure = "process spawn failed";
        goto finish;
    }

    win_close_handle(&process.hThread);
    win_close_handle(&stdout_write);
    win_close_handle(&stderr_write);
    win_close_handle(&null_input);

    ULONGLONG started = GetTickCount64();
    for (;;) {
        if (!win_capture_drain(stdout_read, &stdout_capture, 65536) ||
            !win_capture_drain(stderr_read, &stderr_capture, 65536)) {
            failure = "process capture failed";
            break;
        }
        if (fail_on_overflow && (stdout_capture.overflowed || stderr_capture.overflowed)) {
            overflow = 1;
            failure = "process output is larger than the limit";
            break;
        }

        DWORD wait_result = WaitForSingleObject(process.hProcess, 0);
        if (wait_result == WAIT_FAILED) {
            failure = "process wait failed";
            break;
        }
        DWORD wait_ms = 10;
        if (wait_result == WAIT_TIMEOUT && timeout_ms > 0) {
            ULONGLONG elapsed = GetTickCount64() - started;
            if (elapsed >= (ULONGLONG)timeout_ms) {
                timed_out = 1;
                break;
            }
            ULONGLONG remaining = (ULONGLONG)timeout_ms - elapsed;
            if (remaining < wait_ms) wait_ms = (DWORD)remaining;
        }
        if (wait_result == WAIT_TIMEOUT) {
            wait_result = WaitForSingleObject(process.hProcess, wait_ms);
        }
        if (wait_result == WAIT_OBJECT_0) {
            DWORD exit_code = 0;
            if (!GetExitCodeProcess(process.hProcess, &exit_code)) {
                failure = "process wait failed";
            } else {
                code = (int64_t)(int32_t)exit_code;
                process_done = 1;
            }
            break;
        }
        if (wait_result == WAIT_FAILED) {
            failure = "process wait failed";
            break;
        }
    }

finish:
    if (process.hProcess) {
        BOOL termination_requested = TRUE;
        if (assigned_to_job) {
            termination_requested = TerminateJobObject(job, 1);
            if (!termination_requested) {
                termination_requested = TerminateProcess(process.hProcess, 1);
                BOOL job_closed = CloseHandle(job);
                job = NULL;
                termination_requested = termination_requested || job_closed;
            }
        } else if (!process_done) {
            termination_requested = TerminateProcess(process.hProcess, 1);
        }
        if (!process_done && termination_requested) {
            process_done = WaitForSingleObject(process.hProcess, 5000) == WAIT_OBJECT_0;
        }
        if (!process_done) failure = "process termination failed";
        /* Child handle is still open here, so PeakWorkingSetSize survives exit. */
        PROCESS_MEMORY_COUNTERS child_counters = {0};
        child_counters.cb = (DWORD)sizeof(child_counters);
        if (K32GetProcessMemoryInfo(process.hProcess, &child_counters, child_counters.cb)) {
            win_last_child_peak_rss_kib = (int64_t)(child_counters.PeakWorkingSetSize / 1024);
            if (child_counters.PeakPagefileUsage > 0)
                win_last_child_peak_commit_kib = (int64_t)(child_counters.PeakPagefileUsage / 1024);
        }
        if (process_done) win_last_child_cpu_ms = win_child_cpu_ms(process.hProcess);
    }
    win_close_handle(&process.hThread);
    win_close_handle(&stdout_write);
    win_close_handle(&stderr_write);
    win_close_handle(&null_input);
    if (!overflow) {
        if (stdout_read) (void)win_capture_drain(stdout_read, &stdout_capture, 1048576);
        if (stderr_read) (void)win_capture_drain(stderr_read, &stderr_capture, 1048576);
        if (fail_on_overflow && (stdout_capture.overflowed || stderr_capture.overflowed)) {
            overflow = 1;
            failure = "process output is larger than the limit";
        }
    }
    win_capture_finish(&stdout_capture);
    win_capture_finish(&stderr_capture);

    if(flags) {
        *flags=(timed_out?1:0) | (stdout_capture.total>stdout_capture.limit?2:0) |
            (stderr_capture.total>stderr_capture.limit?4:0) | (failure?8:0) |
            (process.hProcess&&!process_done?16:0);
        if (expires_at_unix_ms > 0 && !usercode_may_run && (!process.hProcess || process_done)) {
            *flags = admission_outcome == 32 ? 32 : 8 | 64;
        }
    }
    const char* result_out = overflow ? "" : stdout_capture.data;
    size_t result_out_len = overflow ? 0 : stdout_capture.len;
    const char* result_error = failure ? failure : stderr_capture.data;
    SplArray* result = raw_bytes
        ? process_capture_result(result_out, result_out_len, stderr_capture.data,
            stderr_capture.len, failure ? -1 : code,
            0, timeout_ms, 1, max_output_bytes)
        : process_capture_result(result_out, result_out_len,
            result_error, failure ? strlen(failure) : stderr_capture.len,
            failure ? -1 : code, timed_out, timeout_ms, 0, -1);
    win_close_handle(&stdout_read);
    win_close_handle(&stderr_read);
    win_close_handle(&process.hProcess);
    win_close_handle(&job);
    if (attributes_initialized) DeleteProcThreadAttributeList(attributes);
    free(attributes);
    if(!explicit_environment)free(wide_environment);
    free(wide_app);
    free(wide_command);
    free(cmd_c);
    free(child_args);
    free(stdout_capture.data);
    free(stderr_capture.data);
    return result;
}

/* Preserve the existing capture ABI and inherited-environment policy. */
static SplArray* win_process_run_capture(const char* cmd,uint64_t cmd_len,SplArray* args,
        int64_t timeout_ms,int64_t max_output_bytes,int raw_bytes) {
    return win_process_run_capture_environment_v1(cmd,cmd_len,args,timeout_ms,
        max_output_bytes,raw_bytes,NULL,0,NULL,0,0);
}

SplArray* rt_process_run_win_limited(const char* cmd, uint64_t cmd_len, SplArray* args,
                                     int64_t max_output_bytes) {
    return win_process_run_capture_environment_v1(cmd, cmd_len, args, 0,
        max_output_bytes, 0, NULL, 0, NULL, 0, 1);
}

/* Borrow immutable UTF8 assignments only while making a private UTF16 block. */
static wchar_t* win_child_env_array_v1(SplArray* environment,int64_t mode,DWORD* error) {
    int64_t count=environment?rt_array_len(environment):0;
    if(count<0||(uint64_t)count>WIN_CHILD_ENV_MAX_ENTRIES_V1||(mode!=0&&mode!=1)){*error=ERROR_INVALID_PARAMETER;return NULL;}
    struct WinChildEnvPairV1* pairs=(struct WinChildEnvPairV1*)calloc(count?(size_t)count:1,sizeof(*pairs));
    if(!pairs){*error=ERROR_NOT_ENOUGH_MEMORY;return NULL;}
    wchar_t* result=NULL;
    for(int64_t i=0;i<count;i++) {
        int64_t text=rt_array_get(environment,i);const char* data=(const char*)rt_string_data(text);
        uint64_t length=rt_string_len(text);
        if(!data||length>4u*WIN_CHILD_ENV_MAX_UNITS_V1||memchr(data,0,(size_t)length)){*error=ERROR_INVALID_PARAMETER;goto done;}
        size_t offset=length&&data[0]=='='?1:0;
        const char* equals=(const char*)memchr(data+offset,'=',(size_t)length-offset);
        if(!equals){*error=ERROR_INVALID_PARAMETER;goto done;}
        pairs[i].key=data;pairs[i].key_len=(size_t)(equals-data);
        pairs[i].value=equals+1;pairs[i].value_len=(size_t)length-pairs[i].key_len-1;
    }
    result=win_child_environment_v1(pairs,(size_t)count,mode==0,error);
 done:
    free(pairs);return result;
}

#if defined(_MSC_VER)
#define RT_CHILD_ENV_TLS_V1 __declspec(thread)
#else
#define RT_CHILD_ENV_TLS_V1 _Thread_local
#endif
/* Borrowed per-thread four-word native result, copied by its SFFI consumer
 * before another call. No PID/lease authority is projected by this API. */
int64_t* rt_process_run_bounded_environment_tuple_v1(const char* cmd,uint64_t cmd_len,
        SplArray* args,SplArray* environment,int64_t mode,int64_t timeout_ms,int64_t max_output_bytes) {
    static RT_CHILD_ENV_TLS_V1 int64_t block[4];
    block[0]=block[1]=3;block[2]=-1;block[3]=8;
    DWORD error=0;wchar_t* copied=NULL;SplArray* result=NULL;int64_t flags=8;
    if(!cmd||!cmd_len||memchr(cmd,0,(size_t)cmd_len)||timeout_ms<=0||max_output_bytes<=0||max_output_bytes>16777216) {
        error=ERROR_INVALID_PARAMETER;goto rejected;
    }
    int64_t argc=args?rt_array_len(args):0;
    if(argc<0||argc>32768){error=ERROR_INVALID_PARAMETER;goto rejected;}
    for(int64_t i=0;i<argc;i++) {
        int64_t text=rt_array_get(args,i);const char* data=(const char*)rt_string_data(text);uint64_t length=rt_string_len(text);
        if(text==3)continue; /* canonical empty text argument */
        if(!data||length>16777216||memchr(data,0,(size_t)length)){error=ERROR_INVALID_PARAMETER;goto rejected;}
    }
    copied=win_child_env_array_v1(environment,mode,&error);
    if(!copied)goto rejected;
    result=win_process_run_capture_environment_v1(cmd,cmd_len,args,timeout_ms,max_output_bytes,0,copied,1,&flags,0,0);
    free(copied);
    if(!result)return block;
    block[0]=rt_array_get(result,0);block[1]=rt_array_get(result,1);
    block[2]=rt_value_as_int(rt_array_get(result,2));block[3]=flags;
    rt_array_free(result);return block;
 rejected:
    {
        char reason[128];int count=snprintf(reason,sizeof(reason),"private child environment rejected: Win32 %lu",(unsigned long)error);
        block[1]=rt_string_new((const uint8_t*)reason,(uint64_t)(count>0?count:0));return block;
    }
}

int64_t* rt_process_run_bounded_admitted_tuple_v1(const char* cmd, uint64_t cmd_len,
        SplArray* args, SplArray* environment, int64_t mode, int64_t timeout_ms,
        int64_t max_output_bytes, int64_t expires_at_unix_ms) {
    static RT_CHILD_ENV_TLS_V1 int64_t block[4];
    block[0] = block[1] = 3; block[2] = -1; block[3] = 8 | 64;
    if (!cmd || !cmd_len || cmd_len > 1048576 || memchr(cmd, 0, (size_t)cmd_len) ||
            timeout_ms <= 0 || max_output_bytes <= 0 || max_output_bytes > 16777216 ||
            expires_at_unix_ms <= 0 || (mode != 1 && mode != 2)) return block;
    if (cmd_len < 3 || cmd[1] != ':' || (cmd[2] != '\\' && cmd[2] != '/')) return block;
    int64_t count = args ? rt_array_len(args) : 0;
    if (count < 0 || count > 32768) return block;
    for (int64_t i = 0; i < count; i++) {
        int64_t value = rt_array_get(args, i);
        if (value == 3) continue;
        uint64_t length = rt_string_len(value);
        const uint8_t* data = rt_string_data(value);
        if (!data || length > 16777216 || memchr(data, 0, (size_t)length)) return block;
    }
    DWORD error = 0;
    wchar_t* copied = NULL;
    if (mode == 1) {
        copied = win_child_env_array_v1(environment, 1, &error);
        if (!copied) return block;
    } else if (environment && rt_array_len(environment) != 0) return block;
    int64_t flags = 8 | 64;
    SplArray* result = win_process_run_capture_environment_v1(cmd, cmd_len, args,
        timeout_ms, max_output_bytes, 0, copied, mode == 1, &flags, expires_at_unix_ms, 0);
    free(copied);
    if (!result) { block[3] = 8; return block; }
    block[0] = rt_array_get(result, 0); block[1] = rt_array_get(result, 1);
    block[2] = rt_value_as_int(rt_array_get(result, 2)); block[3] = flags;
    rt_array_free(result);
    return block;
}

/* Observed ordinary capture has no launch-expiry policy. Keep its ABI
 * separate so it cannot weaken admitted capture's positive-expiry guard. */
int64_t* rt_process_run_bounded_observed_tuple_v1(const char* cmd, uint64_t cmd_len,
        SplArray* args, int64_t timeout_ms, int64_t max_output_bytes) {
    static RT_CHILD_ENV_TLS_V1 int64_t block[4];
    block[0] = block[1] = 3; block[2] = -1; block[3] = 8 | 64;
    if (!cmd || !cmd_len || cmd_len > 1048576 || memchr(cmd, 0, (size_t)cmd_len) ||
            timeout_ms <= 0 || max_output_bytes <= 0 || max_output_bytes > 16777216) return block;
    int64_t flags = 8;
    SplArray* result = win_process_run_capture_environment_v1(cmd, cmd_len, args,
        timeout_ms, max_output_bytes, 0, NULL, 0, &flags, 0, 0);
    if (!result) { block[3] = 8; return block; }
    block[0] = rt_array_get(result, 0); block[1] = rt_array_get(result, 1);
    block[2] = rt_value_as_int(rt_array_get(result, 2)); block[3] = flags;
    rt_array_free(result); return block;
}

/* (cmd_ptr, cmd_len, args, timeout_ms) -> RuntimeValue (array), per
 * runtime_sffi.rs:1423. The result is built by win_process_run_capture with
 * rt_array_new / rt_string_new, so it is already a properly tagged
 * RuntimeValue; only the C return type was spelled `SplArray*`. See the POSIX
 * twin below. */
int64_t rt_process_run_timeout(const char* cmd, uint64_t cmd_len, SplArray* args, int64_t timeout_ms) {
    return (int64_t)(uintptr_t)win_process_run_capture(cmd, cmd_len, args, timeout_ms, -1, 0);
}

int64_t rt_process_last_child_peak_rss_kib(void) {
    return win_last_child_peak_rss_kib;
}

int64_t rt_process_last_child_peak_commit_kib(void) {
    return win_last_child_peak_commit_kib;
}

int64_t rt_process_last_child_cpu_ms(void) {
    return win_last_child_cpu_ms;
}

SplArray* rt_process_run_bounded(const char* cmd, uint64_t cmd_len, SplArray* args,
                                 int64_t timeout_ms, int64_t max_output_bytes) {
    return win_process_run_capture(cmd, cmd_len, args, timeout_ms, max_output_bytes, 0);
}

#if defined(_MSC_VER)
#if defined(_M_IX86)
#pragma comment(linker, "/alternatename:_rt_process_run_bounded_bytes=_core_c_process_run_bounded_bytes")
#else
#pragma comment(linker, "/alternatename:rt_process_run_bounded_bytes=core_c_process_run_bounded_bytes")
#endif
int64_t core_c_process_run_bounded_bytes(const char* cmd, uint64_t cmd_len, SplArray* args,
                                        int64_t timeout_ms, int64_t max_output_bytes) {
    return (int64_t)(uintptr_t)win_process_run_capture(cmd, cmd_len, args, timeout_ms, max_output_bytes, 1);
}
#else
__attribute__((weak)) int64_t rt_process_run_bounded_bytes(const char* cmd, uint64_t cmd_len, SplArray* args,
                                                         int64_t timeout_ms, int64_t max_output_bytes) {
    return (int64_t)(uintptr_t)win_process_run_capture(cmd, cmd_len, args, timeout_ms, max_output_bytes, 1);
}
#endif

SplArray* rt_process_run_with_limits(const char* cmd, uint64_t cmd_len, SplArray* args,
                                     int64_t timeout_ms, int64_t memory_bytes,
                                     int64_t cpu_seconds, int64_t max_fds,
                                     int64_t max_procs) {
    if (memory_bytes > 0 || cpu_seconds > 0 || max_fds > 0 || max_procs > 0) {
        return process_timeout_result(
            "", "rt_process_run_with_limits: process limits are not supported on this host",
            -1, 0, timeout_ms);
    }
    return win_process_run_capture(cmd, cmd_len, args, timeout_ms, -1, 0);
}

struct WinPipedSlot {
    DWORD pid;
    uint64_t generation;
    bool closing; /* reserves spawn/close ownership outside the global lock */
    bool retiring; /* exited-child stdin/job cleanup; stdout still readable */
    HANDLE process;
    HANDLE job;
    HANDLE stdin_write;
    HANDLE stdin_event;
    OVERLAPPED stdin_overlapped;
    char stdin_pending_data[4096];
    DWORD stdin_pending_len;
    int64_t stdin_pending_data_len;
    int64_t stdin_pending_offset;
    HANDLE stdout_read;
    int stdout_state;
    struct PipedUtf8Tail stdout_tail;
    /* Split spawn only (rt_process_spawn_piped_split_v1). NULL means stderr
     * is merged into stdout_read, the legacy rt_process_spawn_piped shape. */
    HANDLE stderr_read;
    int stderr_state;
    struct PipedUtf8Tail stderr_tail;
};

#define WIN_PIPED_MAX 16
#define WIN_PIPED_READ_BUF 8192

static struct WinPipedSlot win_piped_slots[WIN_PIPED_MAX];
static SRWLOCK win_piped_lock = SRWLOCK_INIT;
static uint64_t win_piped_generation;
#if defined(_MSC_VER)
static __declspec(thread) char win_piped_read_buf[PIPED_TEXT_CAP+1];
#else
static _Thread_local char win_piped_read_buf[PIPED_TEXT_CAP+1];
#endif
static char win_browser_renderer_stdin_buf[WIN_PIPED_READ_BUF];

static bool win_random_pipe_name(char* name, size_t name_size) {
    typedef LONG (WINAPI *BCryptGenRandomFn)(
        void*, unsigned char*, unsigned long, unsigned long);
    unsigned char random[16];
    HMODULE bcrypt = LoadLibraryA("bcrypt.dll");
    if (!bcrypt) return false;
    BCryptGenRandomFn generate = (BCryptGenRandomFn)(
        void*)GetProcAddress(bcrypt, "BCryptGenRandom");
    LONG status = generate
        ? generate(NULL, random, sizeof(random), 0x00000002UL)
        : -1;
    FreeLibrary(bcrypt);
    if (status != 0) return false;
    int written = snprintf(
        name, name_size,
        "\\\\.\\pipe\\simple-piped-%02x%02x%02x%02x%02x%02x%02x%02x"
        "%02x%02x%02x%02x%02x%02x%02x%02x",
        random[0], random[1], random[2], random[3],
        random[4], random[5], random[6], random[7],
        random[8], random[9], random[10], random[11],
        random[12], random[13], random[14], random[15]);
    return written > 0 && (size_t)written < name_size;
}

/* A cancellation request is not completion. Keep the slot, buffer, event and
 * OVERLAPPED alive on every unconfirmed path so a later close can retry. */
static bool win_piped_cancel_pending(struct WinPipedSlot* slot) {
    if (!slot || slot->stdin_pending_len == 0) return true;
    if (!slot->stdin_write || !slot->stdin_event) return false;
    DWORD wait = WaitForSingleObject(slot->stdin_event, 0);
    if (wait != WAIT_OBJECT_0) {
        if (!CancelIoEx(slot->stdin_write, &slot->stdin_overlapped) &&
            GetLastError() != ERROR_NOT_FOUND) return false;
        wait = WaitForSingleObject(slot->stdin_event, 100);
    }
    if (wait != WAIT_OBJECT_0) return false;
    DWORD ignored = 0;
    if (!GetOverlappedResult(
            slot->stdin_write, &slot->stdin_overlapped, &ignored, FALSE)) {
        DWORD error = GetLastError();
        if (error != ERROR_OPERATION_ABORTED && error != ERROR_BROKEN_PIPE &&
            error != ERROR_NO_DATA && error != ERROR_PIPE_NOT_CONNECTED)
            return false;
    }
    slot->stdin_pending_len = 0;
    slot->stdin_pending_data_len = 0;
    slot->stdin_pending_offset = 0;
    memset(&slot->stdin_overlapped, 0, sizeof(slot->stdin_overlapped));
    slot->stdin_overlapped.hEvent = slot->stdin_event;
    return true;
}

static struct WinPipedSlot* win_piped_find(DWORD pid) {
    for (int i = 0; i < WIN_PIPED_MAX; i++) {
        if (win_piped_slots[i].pid == pid) return &win_piped_slots[i];
    }
    return NULL;
}

static struct WinPipedSlot* win_piped_alloc(void) {
    for (int i = 0; i < WIN_PIPED_MAX; i++) {
        if (win_piped_slots[i].pid == 0 && !win_piped_slots[i].closing)
            return &win_piped_slots[i];
    }
    return NULL;
}

static bool win_piped_free(struct WinPipedSlot* slot) {
    if (!slot) return true;
    if (!win_piped_cancel_pending(slot)) return false;
    win_close_handle(&slot->stdin_write);
    win_close_handle(&slot->stdin_event);
    win_close_handle(&slot->stdout_read);
    win_close_handle(&slot->stderr_read);
    win_close_handle(&slot->process);
    win_close_handle(&slot->job);
    return true;
}

static struct WinPipedSlot* win_piped_reserve_spawn(void) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_generation >= INT64_MAX ? NULL : win_piped_alloc();
    if (slot) { slot->closing = true; slot->generation = ++win_piped_generation; }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return slot;
}
static void win_piped_release_failed_spawn(struct WinPipedSlot* slot) {
    AcquireSRWLockExclusive(&win_piped_lock);
    memset(slot, 0, sizeof(*slot));
    ReleaseSRWLockExclusive(&win_piped_lock);
}

/* explicit_environment: borrowed private UTF-16 block (the caller frees it), or
 * NULL for the filtered UTF-16 inheritance. */
static int64_t win_core_rt_process_spawn_piped(struct WinPipedSlot* slot, const char* cmd, SplArray* args,
        const wchar_t* explicit_environment, bool split_stderr) {
    const char** child_args = NULL;
    wchar_t* wide_app = NULL;
    wchar_t* wide_command = NULL;
    wchar_t* wide_environment = NULL;
    HANDLE stdin_read = NULL;
    HANDLE stdin_write = NULL;
    HANDLE stdin_event = NULL;
    HANDLE stdout_read = NULL;
    HANDLE stdout_write = NULL;
    HANDLE stderr_read = NULL;
    HANDLE stderr_write = NULL;
    /* Split children get 64 KiB pipes: fewer wakeups for bulk byte traffic. */
    DWORD pipe_size = split_stderr ? 65536U : 0U;
    HANDLE job = NULL;
    LPPROC_THREAD_ATTRIBUTE_LIST attributes = NULL;
    int attributes_initialized = 0;
    int assigned_to_job = 0;
    PROCESS_INFORMATION process = {0};
    if (!cmd || !*cmd || !slot) return -1;

    int64_t argc = args ? rt_array_len(args) : 0;
    if (argc < 0 || (uint64_t)argc > SIZE_MAX / sizeof(char*)) goto fail;
    if (argc > 0) {
        child_args = (const char**)malloc(sizeof(char*) * (size_t)argc);
        if (!child_args) goto fail;
        for (int64_t i = 0; i < argc; i++) {
            const uint8_t* data = rt_string_data(rt_array_get(args, i));
            child_args[i] = (const char*)(data ? data : (const uint8_t*)"");
        }
    }
    if (!win_resolve_command_wide(cmd, child_args, argc, &wide_app, &wide_command)) goto fail;
    wide_environment = explicit_environment ? (wchar_t*)explicit_environment : win_capture_environment();
    if (!wide_environment) goto fail;

    SECURITY_ATTRIBUTES security = {sizeof(security), NULL, TRUE};
    char stdin_pipe_name[128];
    if (!win_random_pipe_name(stdin_pipe_name, sizeof(stdin_pipe_name))) {
        goto fail;
    }
#ifndef PIPE_REJECT_REMOTE_CLIENTS
#define PIPE_REJECT_REMOTE_CLIENTS 0x00000008
#endif
    stdin_read = CreateNamedPipeA(
        stdin_pipe_name,
        PIPE_ACCESS_INBOUND | FILE_FLAG_FIRST_PIPE_INSTANCE,
        PIPE_TYPE_BYTE | PIPE_READMODE_BYTE | PIPE_WAIT |
            PIPE_REJECT_REMOTE_CLIENTS,
        1, 65536, 65536, 0, &security);
    if (stdin_read == INVALID_HANDLE_VALUE) {
        stdin_read = NULL;
        goto fail;
    }
    stdin_write = CreateFileA(
        stdin_pipe_name, GENERIC_WRITE, 0, NULL, OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OVERLAPPED, NULL);
    if (stdin_write == INVALID_HANDLE_VALUE) {
        stdin_write = NULL;
        goto fail;
    }
    if ((!ConnectNamedPipe(stdin_read, NULL) &&
         GetLastError() != ERROR_PIPE_CONNECTED) ||
        !SetHandleInformation(stdin_write, HANDLE_FLAG_INHERIT, 0) ||
        !CreatePipe(&stdout_read, &stdout_write, &security, pipe_size) ||
        !SetHandleInformation(stdout_read, HANDLE_FLAG_INHERIT, 0)) {
        goto fail;
    }
    if (split_stderr &&
        (!CreatePipe(&stderr_read, &stderr_write, &security, pipe_size) ||
         !SetHandleInformation(stderr_read, HANDLE_FLAG_INHERIT, 0))) {
        goto fail;
    }
    stdin_event = CreateEventA(NULL, TRUE, FALSE, NULL);
    if (!stdin_event) goto fail;

    job = CreateJobObjectA(NULL, NULL);
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(
            job, JobObjectExtendedLimitInformation, &limits, sizeof(limits))) {
        goto fail;
    }

    SIZE_T attributes_size = 0;
    (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attributes_size);
    if (attributes_size == 0) goto fail;
    attributes = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attributes_size);
    if (!attributes ||
        !InitializeProcThreadAttributeList(attributes, 1, 0, &attributes_size)) {
        goto fail;
    }
    attributes_initialized = 1;
    /* Inherit exactly the handles the child owns; a NULL entry is invalid. */
    HANDLE inherited[3] = {stdin_read, stdout_write, stderr_write};
    SIZE_T inherited_size = (split_stderr ? 3U : 2U) * sizeof(HANDLE);
    if (!UpdateProcThreadAttribute(
            attributes, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
            inherited, inherited_size, NULL, NULL)) {
        goto fail;
    }

    STARTUPINFOEXW startup = {0};
    startup.StartupInfo.cb = sizeof(startup);
    startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    startup.StartupInfo.hStdInput = stdin_read;
    startup.StartupInfo.hStdOutput = stdout_write;
    startup.StartupInfo.hStdError = split_stderr ? stderr_write : stdout_write;
    rt_win_suppress_crash_modal();
    DWORD creation_flags =
        CREATE_SUSPENDED | EXTENDED_STARTUPINFO_PRESENT | CREATE_NO_WINDOW | CREATE_UNICODE_ENVIRONMENT;
    LPVOID environment_block = (LPVOID)wide_environment;
    if (!CreateProcessW(
            wide_app, wide_command, NULL, NULL, TRUE, creation_flags, environment_block, NULL,
            &startup.StartupInfo, &process)) {
        goto fail;
    }
    if (!AssignProcessToJobObject(job, process.hProcess)) goto fail;
    assigned_to_job = 1;
    if (ResumeThread(process.hThread) == (DWORD)-1) goto fail;

    DWORD pid = process.dwProcessId;
    win_close_handle(&process.hThread);
    win_close_handle(&stdin_read);
    win_close_handle(&stdout_write);
    win_close_handle(&stderr_write);
    if (attributes_initialized) DeleteProcThreadAttributeList(attributes);
    free(attributes);
    if (!explicit_environment) free(wide_environment);
    free(wide_app);
    free(wide_command);
    free(child_args);
    AcquireSRWLockExclusive(&win_piped_lock);
    slot->stderr_read = stderr_read;
    slot->stderr_state = 0;
    memset(&slot->stderr_tail, 0, sizeof(slot->stderr_tail));
    slot->pid = pid;
    slot->process = process.hProcess;
    slot->job = job;
    slot->stdin_write = stdin_write;
    slot->stdin_event = stdin_event;
    memset(&slot->stdin_overlapped, 0, sizeof(slot->stdin_overlapped));
    slot->stdin_overlapped.hEvent = stdin_event;
    slot->stdout_read = stdout_read;
    slot->closing = false;
    ReleaseSRWLockExclusive(&win_piped_lock);
    return (int64_t)pid;

fail:
    if (process.hProcess) {
        if (assigned_to_job) (void)TerminateJobObject(job, 1);
        else (void)TerminateProcess(process.hProcess, 1);
        (void)WaitForSingleObject(process.hProcess, 5000);
    }
    win_close_handle(&process.hThread);
    win_close_handle(&process.hProcess);
    win_close_handle(&stdin_read);
    win_close_handle(&stdin_write);
    win_close_handle(&stdin_event);
    win_close_handle(&stdout_read);
    win_close_handle(&stdout_write);
    win_close_handle(&stderr_read);
    win_close_handle(&stderr_write);
    win_close_handle(&job);
    if (attributes_initialized) DeleteProcThreadAttributeList(attributes);
    free(attributes);
    if (!explicit_environment) free(wide_environment);
    free(wide_app);
    free(wide_command);
    free(child_args);
    return -1;
}

static int64_t win_core_rt_process_write_stdin_some(int64_t, const char*, int64_t, int64_t, int64_t);
bool rt_process_write_stdin(int64_t pid, const char* data) {
    if (pid <= 0 || pid > UINT32_MAX || !data) return false;
    size_t length = strlen(data);
    if ((uint64_t)length > (uint64_t)INT64_MAX) return false;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    uint64_t generation = slot && !slot->closing && !slot->retiring && slot->stdin_write && slot->stdin_event
        ? slot->generation : 0;
    ReleaseSRWLockExclusive(&win_piped_lock);
    if (!generation) return false;
    int64_t offset = 0;
    while (offset < (int64_t)length) {
        AcquireSRWLockExclusive(&win_piped_lock);
        slot = win_piped_find((DWORD)pid);
        int64_t written = !slot || slot->generation != generation ? -1
            : win_core_rt_process_write_stdin_some(pid,data,(int64_t)length,offset,4096);
        ReleaseSRWLockExclusive(&win_piped_lock);
        if (written < 0) return false;
        if (!written) Sleep(1);
        else offset += written;
    }
    return true;
}

static int64_t win_core_rt_process_write_stdin_some_slot(
        struct WinPipedSlot* slot, const char* data, int64_t data_len,
        int64_t offset, int64_t max_bytes) {
    if (!data || data_len < 0 ||
        offset < 0 || offset > data_len || max_bytes <= 0) {
        return -1;
    }
    if (!slot || slot->closing || slot->retiring || !slot->stdin_write || !slot->stdin_event) return -1;
    if (offset == data_len) return 0;
    if (slot->stdin_pending_len > 0) {
        if ((uint64_t)(data_len - offset) < slot->stdin_pending_len ||
            (uint64_t)max_bytes < slot->stdin_pending_len ||
            slot->stdin_pending_data_len != data_len ||
            slot->stdin_pending_offset != offset ||
            memcmp(
                slot->stdin_pending_data, data + offset,
                slot->stdin_pending_len) != 0) {
            return -1;
        }
        DWORD completed = 0;
        if (!GetOverlappedResult(
                slot->stdin_write, &slot->stdin_overlapped,
                &completed, FALSE)) {
            if (GetLastError() == ERROR_IO_INCOMPLETE) return 0;
            slot->stdin_pending_len = 0;
            slot->stdin_pending_data_len = 0;
            slot->stdin_pending_offset = 0;
            memset(&slot->stdin_overlapped, 0, sizeof(slot->stdin_overlapped));
            slot->stdin_overlapped.hEvent = slot->stdin_event;
            return -1;
        }
        slot->stdin_pending_len = 0;
        slot->stdin_pending_data_len = 0;
        slot->stdin_pending_offset = 0;
        ResetEvent(slot->stdin_event);
        memset(&slot->stdin_overlapped, 0, sizeof(slot->stdin_overlapped));
        slot->stdin_overlapped.hEvent = slot->stdin_event;
        return completed > 0 ? (int64_t)completed : -1;
    }
    uint64_t remaining = (uint64_t)(data_len - offset);
    uint64_t request = remaining;
    if (request > (uint64_t)max_bytes) request = (uint64_t)max_bytes;
    if (request > 4096U) request = 4096U;
    if (request == 0) return 0;
    memcpy(slot->stdin_pending_data, data + offset, (size_t)request);
    ResetEvent(slot->stdin_event);
    memset(&slot->stdin_overlapped, 0, sizeof(slot->stdin_overlapped));
    slot->stdin_overlapped.hEvent = slot->stdin_event;
    if (WriteFile(
            slot->stdin_write, slot->stdin_pending_data, (DWORD)request,
            NULL, &slot->stdin_overlapped)) {
        DWORD completed = 0;
        if (!GetOverlappedResult(
                slot->stdin_write, &slot->stdin_overlapped,
                &completed, FALSE)) {
            return -1;
        }
        return completed > 0 ? (int64_t)completed : -1;
    }
    if (GetLastError() != ERROR_IO_PENDING) {
        return -1;
    }
    slot->stdin_pending_len = (DWORD)request;
    slot->stdin_pending_data_len = data_len;
    slot->stdin_pending_offset = offset;
    return 0;
}
static int64_t win_core_rt_process_write_stdin_some(int64_t pid, const char* data,
        int64_t data_len, int64_t offset, int64_t max_bytes) {
    if (pid <= 0 || pid > UINT32_MAX) return -1;
    return win_core_rt_process_write_stdin_some_slot(win_piped_find((DWORD)pid), data, data_len, offset, max_bytes);
}

static const char* win_core_rt_process_read_stdout_slot(struct WinPipedSlot* slot) {
    win_piped_read_buf[0]=0;
    if(!slot||slot->closing||!slot->stdout_read||slot->stdout_state!=0)return win_piped_read_buf;
    uint8_t raw[PIPED_RAW_CAP];DWORD available=0,count=0;int eof=0;
    if(!PeekNamedPipe(slot->stdout_read,NULL,0,NULL,&available,NULL)) {
        DWORD error=GetLastError();eof=error==ERROR_BROKEN_PIPE;if(!eof)slot->stdout_state=-1;
    } else if(available>0) {
        DWORD request=available<PIPED_RAW_CAP?available:PIPED_RAW_CAP;
        if(!ReadFile(slot->stdout_read,raw,request,&count,NULL)) {
            DWORD error=GetLastError();count=0;eof=error==ERROR_BROKEN_PIPE;if(!eof)slot->stdout_state=-1;
        }
    }
    size_t written=0;
    if(!piped_utf8_frame(&slot->stdout_tail,raw,count,eof,(uint8_t*)win_piped_read_buf,PIPED_TEXT_CAP,&written)) {
        slot->stdout_state=-1;return win_piped_read_buf;
    }
    win_piped_read_buf[written]=0;
    if(eof&&slot->stdout_tail.len==0)slot->stdout_state=1;
    return win_piped_read_buf;
}
static const char* win_core_rt_process_read_stdout(int64_t pid) {
    if (pid <= 0 || pid > UINT32_MAX) { win_piped_read_buf[0] = 0; return win_piped_read_buf; }
    return win_core_rt_process_read_stdout_slot(win_piped_find((DWORD)pid));
}

/* Exclusive closing owner: stable slot/OVERLAPPED storage, no registry lock. */
static bool win_core_rt_process_close_piped(struct WinPipedSlot* slot) {
    bool writes_retired = win_piped_cancel_pending(slot);
    if (writes_retired) win_close_handle(&slot->stdin_write);
    DWORD wait_result = WaitForSingleObject(slot->process, 100);
    if (wait_result == WAIT_TIMEOUT) {
        if (!TerminateJobObject(slot->job, 1) &&
            !TerminateProcess(slot->process, 1)) {
            return false;
        }
        wait_result = WaitForSingleObject(slot->process, 5000);
    }
    if (wait_result != WAIT_OBJECT_0) return false;
    if (!writes_retired && !win_piped_cancel_pending(slot)) return false;
    win_close_handle(&slot->stdin_write);
    bool stopped = wait_result == WAIT_OBJECT_0;
    return stopped;
}


/* Stream state and OS lifecycle share the same slot lock. */
int64_t rt_process_spawn_piped(const char* cmd, SplArray* args) {
    struct WinPipedSlot* slot = win_piped_reserve_spawn();
    if (!slot) return -1;
    int64_t result = win_core_rt_process_spawn_piped(slot, cmd, args, NULL, false);
    if (result < 0) win_piped_release_failed_spawn(slot);
    return result;
}
int64_t rt_process_spawn_piped_generation_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    if (!piped_ref_spawn_input_valid_v1(cmd, cmd_len, args)) return -1;
    struct WinPipedSlot* slot = win_piped_reserve_spawn();
    if (!slot) return -1;
    uint64_t generation = slot->generation; /* closing reservation: cannot recycle */
    int64_t pid = win_core_rt_process_spawn_piped(slot, cmd, args, NULL, false);
    if (pid < 0) { win_piped_release_failed_spawn(slot); return -1; }
    return (int64_t)generation;
}
int64_t rt_process_piped_pid_for_generation_v1(int64_t generation) {
    if (generation <= 0) return -2;
    AcquireSRWLockExclusive(&win_piped_lock);
    int64_t pid = -2;
    for (int i = 0; i < WIN_PIPED_MAX; i++) {
        struct WinPipedSlot* slot = &win_piped_slots[i];
        if (slot->generation == (uint64_t)generation && slot->pid && !slot->closing) {
            pid = (int64_t)slot->pid; break;
        }
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return pid;
}
/* Internal lookup: caller holds the registry lock through its actual action. */
static struct WinPipedSlot* win_piped_ref_v1(int64_t pid, int64_t generation) {
    if (pid <= 0 || pid > UINT32_MAX || generation <= 0) return NULL;
    for (int i = 0; i < WIN_PIPED_MAX; i++) {
        struct WinPipedSlot* slot = &win_piped_slots[i];
        if (slot->pid == (DWORD)pid && slot->generation == (uint64_t)generation) return slot;
    }
    return NULL;
}
int64_t rt_process_write_stdin_some_ref_v1(int64_t pid, int64_t generation,
        const char* data, int64_t data_len, int64_t offset, int64_t max_bytes) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 :
        win_core_rt_process_write_stdin_some_slot(slot, data, data_len, offset, max_bytes);
    ReleaseSRWLockExclusive(&win_piped_lock);
    return result;
}
const char* rt_process_read_stdout_ref_v1(int64_t pid, int64_t generation) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_ref_v1(pid, generation);
    win_piped_read_buf[0] = 0;
    if (slot && !slot->closing) win_core_rt_process_read_stdout_slot(slot);
    ReleaseSRWLockExclusive(&win_piped_lock);
    return win_piped_read_buf;
}
int64_t rt_process_validate_piped_ref_v1(int64_t pid, int64_t generation) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : 0;
    ReleaseSRWLockExclusive(&win_piped_lock);
    return result;
}
int64_t rt_process_stdout_state_ref_v1(int64_t pid, int64_t generation) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : slot->stdout_state;
    ReleaseSRWLockExclusive(&win_piped_lock);
    return result;
}
int64_t rt_process_write_stdin_some(int64_t pid,const char* data,int64_t data_len,int64_t offset,int64_t max_bytes) {
    AcquireSRWLockExclusive(&win_piped_lock);
    int64_t result = win_core_rt_process_write_stdin_some(pid,data,data_len,offset,max_bytes);
    ReleaseSRWLockExclusive(&win_piped_lock); return result;
}
const char* rt_process_read_stdout(int64_t pid) {
    AcquireSRWLockExclusive(&win_piped_lock);
    const char* result = win_core_rt_process_read_stdout(pid);
    ReleaseSRWLockExclusive(&win_piped_lock); return result;
}
/* Windows owner of the simple DAP editor helpers. The POSIX twins sit in the
 * #else branch below; the wire protocol bytes are identical. Only the spawn
 * (SplArray argv through rt_process_spawn_piped) and the wait sleep (Sleep, not
 * usleep) differ. Never compiled on Windows in this change: no Windows SDK
 * host was available to the author. */
int64_t rt_editor_spawn_simple_dap(void) {
    SplArray* args = rt_array_new(2);
    if (!args) return -1;
    if (!rt_array_push(args, rt_string_new((const uint8_t*)"run", 3)) ||
        !rt_array_push(args, rt_string_new((const uint8_t*)"src/app/dap/simple_dap_main.spl",
                                           strlen("src/app/dap/simple_dap_main.spl")))) {
        rt_array_free(args);
        return -1;
    }
    int64_t pid = rt_process_spawn_piped("src/compiler_rust/target/debug/simple", args);
    rt_array_free(args);
    return pid;
}

bool rt_editor_start_simple_dap(int64_t pid) {
    const char* init = "Content-Length: 84\r\n\r\n{\"seq\":1,\"type\":\"request\",\"command\":\"initialize\",\"arguments\":{\"adapterID\":\"simple\"}}";
    const char* launch = "Content-Length: 113\r\n\r\n{\"seq\":2,\"type\":\"request\",\"command\":\"launch\",\"arguments\":{\"program\":\"src/app/dap/simple_dap_main.spl\",\"cwd\":\".\"}}";
    return rt_process_write_stdin(pid, init) && rt_process_write_stdin(pid, launch);
}

bool rt_editor_wait_simple_dap_stopped(int64_t pid) {
    for (int i = 0; i < 40; i++) {
        if (rt_editor_poll_simple_dap_stopped(pid)) return true;
        Sleep(100); /* 40 x 100 ms, same budget as the POSIX usleep(100000) loop */
    }
    return false;
}

static int64_t win_piped_alive_checked_v1(int64_t pid, int64_t generation) {
    if (pid <= 0 || pid > UINT32_MAX) return -2;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = generation ? win_piped_ref_v1(pid, generation) : win_piped_find((DWORD)pid);
    if (!slot || slot->closing || (generation && slot->generation != (uint64_t)generation)) {
        ReleaseSRWLockExclusive(&win_piped_lock); return -2;
    }
    if (slot->retiring) { ReleaseSRWLockExclusive(&win_piped_lock); return 0; }
    if (!slot->process) { ReleaseSRWLockExclusive(&win_piped_lock); return -1; }
    DWORD result = WaitForSingleObject(slot->process, 0);
    if (result != WAIT_OBJECT_0) {
        ReleaseSRWLockExclusive(&win_piped_lock); return result == WAIT_TIMEOUT ? 1 : -1;
    }
    uint64_t claimed_generation = slot->generation;
    slot->retiring = true;
    ReleaseSRWLockExclusive(&win_piped_lock);
    if (win_piped_cancel_pending(slot)) {
        win_close_handle(&slot->stdin_write);
        win_close_handle(&slot->stdin_event);
        win_close_handle(&slot->job);
    }
    AcquireSRWLockExclusive(&win_piped_lock);
    bool same = slot->generation == claimed_generation && slot->pid == (DWORD)pid;
    if (same) slot->retiring = false;
    ReleaseSRWLockExclusive(&win_piped_lock);
    return same ? 0 : -2;
}
bool rt_process_is_alive(int64_t pid) { return win_piped_alive_checked_v1(pid, 0) > 0; }
int64_t rt_process_is_piped_alive_ref_v1(int64_t pid, int64_t generation) {
    if (generation <= 0) return -2;
    return win_piped_alive_checked_v1(pid, generation);
}
static int64_t win_piped_close_checked_v1(int64_t pid, int64_t generation) {
    if (pid <= 0 || pid > UINT32_MAX) return -2;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = generation ? win_piped_ref_v1(pid, generation) : win_piped_find((DWORD)pid);
    if (!slot || slot->closing || (generation && slot->generation != (uint64_t)generation)) {
        ReleaseSRWLockExclusive(&win_piped_lock); return -2;
    }
    if (slot->retiring) { ReleaseSRWLockExclusive(&win_piped_lock); return -1; }
    uint64_t claimed_generation = slot->generation;
    slot->closing = true;
    ReleaseSRWLockExclusive(&win_piped_lock);
    bool result = win_core_rt_process_close_piped(slot);
    if (result) result = win_piped_free(slot);
    AcquireSRWLockExclusive(&win_piped_lock);
    bool same = slot->generation == claimed_generation && slot->pid == (DWORD)pid;
    if (same) {
        if (result) memset(slot, 0, sizeof(*slot));
        else slot->closing = false;
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return !same ? -2 : (result ? 0 : -1);
}
bool rt_process_close_piped(int64_t pid) { return win_piped_close_checked_v1(pid, 0) == 0; }
int64_t rt_process_close_piped_ref_v1(int64_t pid, int64_t generation) {
    if (generation <= 0) return -2;
    return win_piped_close_checked_v1(pid, generation);
}
void simple_piped_owner_observe_v1(int64_t pid, int64_t collect_exit,
        struct SimplePipedObservationV1* out, int64_t out_size) {
    if (!out || out_size != (int64_t)sizeof(*out)) return;
    *out = (struct SimplePipedObservationV1){1, ERROR_INVALID_PARAMETER, -1, -1, 0, 0};
    if (pid <= 0 || pid > UINT32_MAX || (collect_exit != 0 && collect_exit != 1)) return;
    out->owner_error = ERROR_INVALID_HANDLE;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    if (slot && !slot->closing && !slot->retiring && slot->process) {
        out->owner_error = 0;
        out->stdout_state = slot->stdout_state;
        out->exit_kind = 0;
        if (slot->stdout_state < 0) out->exit_error = ERROR_READ_FAULT;
        else if (collect_exit && slot->stdout_state == 1) {
            DWORD wait = WaitForSingleObject(slot->process, 0);
            if (wait == WAIT_OBJECT_0) {
                DWORD actual = 0;
                if (GetExitCodeProcess(slot->process, &actual)) {
                    out->exit_kind = 1;
                    out->exit_value = (int64_t)(uint32_t)actual;
                } else { out->exit_kind = -1; out->exit_error = GetLastError(); }
            } else if (wait != WAIT_TIMEOUT) {
                out->exit_kind = -1;
                out->exit_error = wait == WAIT_FAILED ? GetLastError() : ERROR_INVALID_DATA;
            }
        }
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
}

/* ===== Explicit child environment + bounded readiness (Windows) ===== */
/* _SIMPLE_STACK_SET is internal stack plumbing: never hand it to a child,
 * matching win_filtered_environment. In place on a double-NUL UTF-16 block. */
static void win_piped_strip_stack_env_v1(wchar_t* block) {
    static const wchar_t hidden[] = L"_SIMPLE_STACK_SET=";
    const size_t hidden_len = sizeof(hidden) / sizeof(wchar_t) - 1;
    wchar_t* out = block;
    for (const wchar_t* in = block; *in; ) {
        size_t length = wcslen(in);
        if (_wcsnicmp(in, hidden, hidden_len) != 0) {
            if (out != in) memmove(out, in, (length + 1) * sizeof(wchar_t));
            out += length + 1;
        }
        in += length + 1;
    }
    out[0] = 0;
    if (out == block) out[1] = 0; /* every block holds at least two units */
}
int64_t simple_piped_owner_spawn_environment_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    if (!cmd || !*cmd) return PIPED_ENV_INVALID_V1;
    DWORD error = 0;
    wchar_t* block = win_child_env_array_v1(environment, mode, &error);
    if (!block) return error == ERROR_NOT_ENOUGH_MEMORY ? -1 : PIPED_ENV_INVALID_V1;
    win_piped_strip_stack_env_v1(block);
    struct WinPipedSlot* slot = win_piped_reserve_spawn();
    int64_t pid = slot ? win_core_rt_process_spawn_piped(slot, cmd, args, block, false) : -1;
    if (slot && pid < 0) win_piped_release_failed_spawn(slot);
    free(block);
    return pid;
}
static int64_t win_qpc_now_v1(void) {
    LARGE_INTEGER now;
    QueryPerformanceCounter(&now);
    return now.QuadPart;
}
#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 0x00000002
#endif
/* Anonymous pipes have no overlapped reads and no wait object for "data
 * pending", so readiness is PeekNamedPipe sampled on a ~1 ms high-resolution
 * timer against a QPC deadline. Never consumes bytes. ERROR_BROKEN_PIPE with
 * nothing pending is EOF (grandchildren may hold the write end past the
 * child's own exit, so process exit is not EOF). */
static int64_t win_piped_wait_handle_v1(HANDLE pipe, int64_t timeout_ms) {
    LARGE_INTEGER frequency;
    QueryPerformanceFrequency(&frequency);
    const int64_t deadline = win_qpc_now_v1() + timeout_ms * (frequency.QuadPart / 1000);
    HANDLE timer = NULL;
    int64_t result = PIPED_WAIT_OS_ERROR_V1;
    for (;;) {
        DWORD available = 0;
        if (!PeekNamedPipe(pipe, NULL, 0, NULL, &available, NULL)) {
            result = GetLastError() == ERROR_BROKEN_PIPE ? PIPED_WAIT_READY_V1 : PIPED_WAIT_OS_ERROR_V1;
            break;
        }
        if (available > 0) { result = PIPED_WAIT_READY_V1; break; }
        int64_t remaining = deadline - win_qpc_now_v1();
        if (remaining <= 0) { result = PIPED_WAIT_TIMEOUT_V1; break; }
        if (remaining > frequency.QuadPart / 1000 + 1) remaining = frequency.QuadPart / 1000 + 1; /* clamp before scaling: no overflow */
        int64_t slice_100ns = remaining * 10000000 / frequency.QuadPart;
        if (slice_100ns > 10000) slice_100ns = 10000; /* 1 ms sampling */
        if (!timer) timer = CreateWaitableTimerExW(NULL, NULL,
            CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);
        LARGE_INTEGER due;
        due.QuadPart = -(slice_100ns > 0 ? slice_100ns : 1);
        if (timer && SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE))
            (void)WaitForSingleObject(timer, INFINITE);
        else
            Sleep(1);
    }
    if (timer) CloseHandle(timer);
    return result;
}
/* The slot lock is held only to validate and DuplicateHandle the stream; the
 * wait runs on the private duplicate, so a concurrent close/read never blocks
 * on it and cannot recycle the handle under it. */
int64_t simple_piped_owner_wait_readable_v1(int64_t pid, int64_t stream, int64_t timeout_ms) {
    if (pid <= 0 || pid > UINT32_MAX || (stream != PIPED_STREAM_STDOUT_V1 && stream != PIPED_STREAM_STDERR_V1) ||
        timeout_ms < 0 || timeout_ms > PIPED_WAIT_MAX_MS_V1) return PIPED_WAIT_INVALID_V1;
    int64_t early = 0;
    HANDLE pipe = NULL;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    if (!slot || slot->closing) early = PIPED_WAIT_UNKNOWN_V1;
    else {
        /* Legacy non-split children merge stderr into stdout (stderr_read == NULL)
         * and report PIPED_WAIT_NOT_PIPED_V1 for stream 2; split children wait on
         * their dedicated stderr_read handle with identical PeekNamedPipe semantics. */
        HANDLE target = stream == PIPED_STREAM_STDERR_V1 ? slot->stderr_read : slot->stdout_read;
        int state = stream == PIPED_STREAM_STDERR_V1 ? slot->stderr_state : slot->stdout_state;
        if (!target) early = PIPED_WAIT_NOT_PIPED_V1;
        else if (state != 0) early = PIPED_WAIT_READY_V1;
        else if (!DuplicateHandle(GetCurrentProcess(), target, GetCurrentProcess(),
                &pipe, 0, FALSE, DUPLICATE_SAME_ACCESS)) early = PIPED_WAIT_OS_ERROR_V1;
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    if (early != 0) return early;
    int64_t result = win_piped_wait_handle_v1(pipe, timeout_ms);
    CloseHandle(pipe);
    return result;
}

/* Split-stderr / byte-safe owner hooks. Both provider lanes (the C exports
 * below and piped_process_observer.rs) reach the registry only through these;
 * each is one bounded nonblocking OS call under the existing registry lock, so
 * no caller can park while another stream fills. */
int64_t simple_piped_owner_spawn_split_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    if (!piped_ref_spawn_input_valid_v1(cmd, cmd_len, args)) return -1;
    struct WinPipedSlot* slot = win_piped_reserve_spawn();
    if (!slot) return -1;
    int64_t pid = win_core_rt_process_spawn_piped(slot, cmd, args, NULL, true);
    if (pid < 0) win_piped_release_failed_spawn(slot);
    return pid;
}

/* Caller holds win_piped_lock. PeekNamedPipe first: an anonymous pipe has no
 * O_NONBLOCK, so ReadFile is only issued for bytes already buffered. */
static int64_t win_piped_read_raw_slot(struct WinPipedSlot* slot, int64_t stream,
        uint8_t* out, int64_t cap) {
    if (!slot || slot->closing) return -1;
    HANDLE handle = stream == 2 ? slot->stderr_read : slot->stdout_read;
    int* state = stream == 2 ? &slot->stderr_state : &slot->stdout_state;
    if (!handle) return -1;
    int64_t count = piped_tail_take(stream == 2 ? &slot->stderr_tail : &slot->stdout_tail, out, cap);
    if (*state != 0 || count == cap) return count;
    DWORD available = 0;
    if (!PeekNamedPipe(handle, NULL, 0, NULL, &available, NULL)) {
        *state = GetLastError() == ERROR_BROKEN_PIPE ? 1 : -1;
        return count;
    }
    if (available == 0) return count;
    DWORD request = (uint64_t)(cap - count) < (uint64_t)available ? (DWORD)(cap - count) : available;
    DWORD got = 0;
    if (!ReadFile(handle, out + count, request, &got, NULL)) {
        *state = GetLastError() == ERROR_BROKEN_PIPE ? 1 : -1;
        got = 0;
    }
    return count + (int64_t)got;
}

int64_t simple_piped_owner_read_v1(int64_t pid, int64_t stream, uint8_t* out, int64_t cap) {
    if (pid <= 0 || pid > UINT32_MAX || (stream != 1 && stream != 2) || !out || cap <= 0) return -1;
    AcquireSRWLockExclusive(&win_piped_lock);
    int64_t count = win_piped_read_raw_slot(win_piped_find((DWORD)pid), stream, out, cap);
    ReleaseSRWLockExclusive(&win_piped_lock);
    return count;
}

/* -2 = stream not separately piped (legacy merged stderr), -1 = unknown/error,
 * 0 = open, 1 = EOF observed with every buffered byte delivered. */
int64_t simple_piped_owner_stream_state_v1(int64_t pid, int64_t stream) {
    if (pid <= 0 || pid > UINT32_MAX || (stream != 1 && stream != 2)) return -1;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    int64_t state = -1;
    if (slot && !slot->closing) {
        if (stream == 1) state = slot->stdout_tail.len && slot->stdout_state == 1 ? 0 : slot->stdout_state;
        else if (!slot->stderr_read) state = -2;
        else state = slot->stderr_tail.len && slot->stderr_state == 1 ? 0 : slot->stderr_state;
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return state;
}

#if defined(_MSC_VER)
static __declspec(thread) char win_piped_err_buf[PIPED_TEXT_CAP+1];
#else
static _Thread_local char win_piped_err_buf[PIPED_TEXT_CAP+1];
#endif
/* Text twin of rt_process_read_stdout for the split stderr stream: identical
 * UTF-8 framing (maximal-subpart replacement, incomplete tail held). */
const char* simple_piped_owner_read_stderr_text_v1(int64_t pid) {
    win_piped_err_buf[0] = 0;
    if (pid <= 0 || pid > UINT32_MAX) return win_piped_err_buf;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    if (slot && !slot->closing && slot->stderr_read && slot->stderr_state == 0) {
        uint8_t raw[PIPED_RAW_CAP]; DWORD available = 0, count = 0; int eof = 0;
        if (!PeekNamedPipe(slot->stderr_read, NULL, 0, NULL, &available, NULL)) {
            eof = GetLastError() == ERROR_BROKEN_PIPE; if (!eof) slot->stderr_state = -1;
        } else if (available > 0) {
            DWORD request = available < PIPED_RAW_CAP ? available : PIPED_RAW_CAP;
            if (!ReadFile(slot->stderr_read, raw, request, &count, NULL)) {
                eof = GetLastError() == ERROR_BROKEN_PIPE; count = 0; if (!eof) slot->stderr_state = -1;
            }
        }
        size_t written = 0;
        if (slot->stderr_state == 0 && !piped_utf8_frame(&slot->stderr_tail, raw, count, eof,
                (uint8_t*)win_piped_err_buf, PIPED_TEXT_CAP, &written)) {
            slot->stderr_state = -1; written = 0;
        }
        win_piped_err_buf[written] = 0;
        if (eof && slot->stderr_state == 0 && slot->stderr_tail.len == 0) slot->stderr_state = 1;
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return win_piped_err_buf;
}

int64_t simple_piped_owner_write_v1(int64_t pid, const uint8_t* data, int64_t data_len,
        int64_t offset, int64_t max_bytes) {
    AcquireSRWLockExclusive(&win_piped_lock);
    int64_t result = win_core_rt_process_write_stdin_some(
        pid, (const char*)data, data_len, offset, max_bytes);
    ReleaseSRWLockExclusive(&win_piped_lock);
    return result;
}

int64_t simple_piped_owner_close_stdin_v1(int64_t pid) {
    if (pid <= 0 || pid > UINT32_MAX) return -1;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    int64_t result = -1;
    if (slot && !slot->closing && !slot->retiring && slot->process) {
        if (win_piped_cancel_pending(slot)) {
            win_close_handle(&slot->stdin_write);
            result = 0;
        }
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return result;
}

#if !defined(SIMPLE_RUNTIME_RUST_PIPED_OBSERVER_V1)
SplArray* rt_process_piped_exit_status_value(int64_t pid) {
    if (pid <= 0 || pid > UINT32_MAX)
        return piped_exit_status_receipt(-1, 0, ERROR_INVALID_PARAMETER);
    int64_t state = -1, code = 0, error = ERROR_INVALID_HANDLE;
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = win_piped_find((DWORD)pid);
    if (slot && !slot->closing && !slot->retiring && slot->process) {
        if (slot->stdout_state < 0) error = ERROR_READ_FAULT;
        else if (slot->stdout_state != 1) { state = 0; error = 0; }
        else {
            DWORD wait = WaitForSingleObject(slot->process, 0);
            if (wait == WAIT_TIMEOUT) { state = 0; error = 0; }
            else if (wait == WAIT_OBJECT_0) {
                DWORD actual = 0;
                if (GetExitCodeProcess(slot->process, &actual)) {
                    /* A signaled process may legitimately exit with 259;
                     * WAIT_TIMEOUT, not STILL_ACTIVE's numeric value, is pending. */
                    state = 1; code = (int64_t)(uint32_t)actual; error = 0;
                } else error = GetLastError();
            } else error = wait == WAIT_FAILED ? GetLastError() : ERROR_INVALID_DATA;
        }
    }
    ReleaseSRWLockExclusive(&win_piped_lock);
    return piped_exit_status_receipt(state, code, error);
}

int64_t rt_process_stdout_state(int64_t pid) {
    AcquireSRWLockExclusive(&win_piped_lock);
    struct WinPipedSlot* slot = pid>0&&pid<=UINT32_MAX ? win_piped_find((DWORD)pid) : NULL;
    int64_t state = slot && !slot->closing ? slot->stdout_state : -1;
    ReleaseSRWLockExclusive(&win_piped_lock); return state;
}
#endif /* C exports selected unless a bound Rust observer object is linked. */

int64_t rt_browser_renderer_spawn_sandboxed(
        const char* cmd, SplArray* args) {
    (void)cmd;
    (void)args;
    return -1;
}

bool rt_browser_renderer_sandbox_enter(void) {
    return false;
}

bool rt_browser_renderer_sandbox_netns_active(void) {
    return false;
}

/* The jail is Linux-only; Windows defines the explicit entry as a no-op so
   the runtime.h symbol resolves everywhere. */
void rt_browser_renderer_preinit_enter(int argc, char** argv, char** envp) {
    (void)argc; (void)argv; (void)envp;
}

const char* rt_browser_renderer_read_stdin_some(int64_t max_bytes) {
    win_browser_renderer_stdin_buf[0] = '\0';
    if (max_bytes <= 0) return win_browser_renderer_stdin_buf;
    DWORD request = max_bytes < WIN_PIPED_READ_BUF
        ? (DWORD)max_bytes : WIN_PIPED_READ_BUF - 1;
    DWORD read_count = 0;
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    if (!input || input == INVALID_HANDLE_VALUE ||
        !ReadFile(
            input, win_browser_renderer_stdin_buf, request,
            &read_count, NULL)) {
        return win_browser_renderer_stdin_buf;
    }
    win_browser_renderer_stdin_buf[read_count] = '\0';
    return win_browser_renderer_stdin_buf;
}

int64_t rt_browser_renderer_write_stdout_some(
        const char* data, int64_t data_len, int64_t offset,
        int64_t max_bytes) {
    if (!data || data_len < 0 || offset < 0 || offset > data_len ||
        max_bytes <= 0) return -1;
    if (offset == data_len) return 0;
    int64_t remaining = data_len - offset;
    if (max_bytes > 1048576) max_bytes = 1048576;
    DWORD request = (DWORD)(
        remaining < max_bytes ? remaining : max_bytes);
    DWORD written = 0;
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    if (!output || output == INVALID_HANDLE_VALUE ||
        !WriteFile(output, data + offset, request, &written, NULL)) {
        return -1;
    }
    return (int64_t)written;
}

int64_t rt_browser_renderer_write_protocol_some(
        const char* data, int64_t data_len, int64_t offset,
        int64_t max_bytes) {
    (void)data;
    (void)data_len;
    (void)offset;
    (void)max_bytes;
    return -1;
}

int64_t rt_process_pin_executable(const char* canonical_path) {
    (void)canonical_path;
    return -1;
}

bool rt_process_close_pinned_executable(int64_t handle) {
    (void)handle;
    return false;
}

int64_t rt_process_spawn_pinned_piped(int64_t executable_handle, SplArray* args) {
    (void)executable_handle;
    (void)args;
    return -1;
}

/* Group stream V2 is not an admitted Windows broker provider. Legacy
 * Windows pipe ownership remains unchanged; these APIs fail closed. */
int64_t rt_process_stream_reserve_v2(void){return -1;}
int64_t rt_process_stream_bind_v2(int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)g;(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_process_stream_abandon_unlaunched_v2(int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)g;(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_process_stream_pid_v2(int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)g;(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_process_stream_retire_v2(int64_t g,const char*r,int64_t n,const char*i,int64_t m,const char*p,int64_t z){(void)g;(void)r;(void)n;(void)i;(void)m;(void)p;(void)z;return -1;}
const char* rt_process_read_stdout_owned_v2(int64_t p,int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)p;(void)g;(void)r;(void)n;(void)i;(void)m;return "";}
int64_t rt_process_stdout_state_owned_v2(int64_t p,int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)p;(void)g;(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_process_validate_piped_owned_v2(int64_t p,int64_t g,const char*r,int64_t n,const char*i,int64_t m){(void)p;(void)g;(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_process_write_stdin_some_owned_v2(int64_t p,int64_t g,const char*r,int64_t n,const char*i,int64_t m,const char*d,int64_t l,int64_t o,int64_t b){(void)p;(void)g;(void)r;(void)n;(void)i;(void)m;(void)d;(void)l;(void)o;(void)b;return -1;}

#else /* POSIX */
int64_t* rt_process_run_bounded_environment_tuple_v1(const char* cmd,uint64_t length,
        SplArray* args,SplArray* environment,int64_t mode,int64_t timeout,int64_t cap) {
    (void)cmd;(void)length;(void)args;(void)environment;(void)mode;(void)timeout;(void)cap;return NULL;
}
int64_t rt_process_spawn_async_environment_v1(const char* cmd,uint64_t length,
        SplArray* args,SplArray* environment,int64_t mode) {
    (void)cmd;(void)length;(void)args;(void)environment;(void)mode;return -95;
}


static int64_t rt_process_spawn_piped_argv(
    const char* cmd, char** argv, bool sandboxed_renderer,
    int pinned_executable_fd);

#include "runtime_fork.h"

#include <unistd.h>
#include <signal.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <sys/resource.h> /* setrlimit/struct rlimit on every POSIX host, not only Linux */
#include <fcntl.h>
#include <errno.h>
#include <limits.h>

static int64_t rt_process_spawn_piped_argv(
        const char* cmd, char** argv, bool sandboxed_renderer,
        int pinned_executable_fd);
#include <pthread.h>
#include <poll.h>
#include <spawn.h>
#include <sys/ioctl.h>
#ifdef __APPLE__
#include <crt_externs.h>
#endif
#ifdef __linux__
#include <elf.h>
#include <stddef.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#endif

/* ===== Process table ===== */

#define RT_PROC_MAX 16
#define RT_RENDERER_PROC_MAX 4
#define RT_PROC_READ_BUF 8192

struct RtProcSlot {
    pid_t pid;       /* 0 = empty, -1 = reserved during spawn */
    bool byte_endpoint; /* Descriptor-only occupied slot: pid remains zero. */
    bool input_controlled, input_active;
    int64_t input_revision,input_expires,input_sequence;
    int64_t input_last_sequence,input_last_accepted,input_last_status,input_last_disposition;
    int64_t input_last_revision,input_last_expires;
    char input_target[65],input_nonce[65],input_last_target[65],input_last_nonce[65];
    bool stdout_started;
    char byte_binding[65];
    int   stdin_fd;  /* parent writes here  → child's stdin */
    int   stdout_fd; /* parent reads here   ← child's stdout */
    uint64_t generation;
    bool  closing; /* exclusive cleanup owner; slot remains reserved */
    bool stream_ticket;
    int stream_phase; /* 0 reserved,1 bound,2 inheritance claimed,3 broker published */
    int stream_child_in, stream_child_out, stream_root_fd;
    char stream_root[4096], stream_identity[65];
    bool  sandboxed_renderer;
    bool  leader_reaped;
    bool  leader_status_valid;
    int   leader_status;
    bool  tree_stopped;
    int   stdout_state;
    struct PipedUtf8Tail stdout_tail;
    /* Split spawn only: parent reads child's stderr here (O_NONBLOCK). -1
     * means stderr is not separately piped (inherited, legacy shape). */
    int   stderr_fd;
    int   stderr_state;
    struct PipedUtf8Tail stderr_tail;
};

static struct RtProcSlot s_procs[RT_PROC_MAX];
static pthread_mutex_t s_proc_lock = PTHREAD_MUTEX_INITIALIZER;
static unsigned int s_renderer_slots_active;
static uint64_t s_proc_generation; /* never wraps; zero is not an identity */

/* Static read buffer — returned pointer is valid until the next call */
static _Thread_local char s_read_buf[PIPED_TEXT_CAP+1];
static char s_browser_renderer_stdin_buf[RT_PROC_READ_BUF];

/* ===== Internal helpers ===== */

static struct RtProcSlot* proc_find(pid_t pid) {
    for (int i = 0; i < RT_PROC_MAX; i++) {
        if (!s_procs[i].byte_endpoint && s_procs[i].pid == pid) return &s_procs[i];
    }
    return NULL;
}

/* Same allocator and capacity for process tickets and descriptor-only endpoints.
 * Caller owns the existing registry lock; no native process identity is minted
 * for a byte endpoint. Legacy callers keep their previous locking behavior. */
static struct RtProcSlot* proc_alloc_locked(bool sandboxed_renderer) {
    if (s_proc_generation >= INT64_MAX || (sandboxed_renderer &&
        s_renderer_slots_active >= RT_RENDERER_PROC_MAX)) {
        return NULL;
    }
    for (int i = 0; i < RT_PROC_MAX; i++) {
        if (s_procs[i].pid == 0 && !s_procs[i].byte_endpoint) {
            s_procs[i].pid = -1;
            s_procs[i].byte_endpoint = false;
            s_procs[i].stdout_started = false;
            s_procs[i].byte_binding[0] = 0;
            s_procs[i].generation = ++s_proc_generation;
            s_procs[i].closing = false;
            s_procs[i].stream_ticket = false; s_procs[i].stream_phase = 0;
            s_procs[i].stream_child_in = -1; s_procs[i].stream_child_out = -1;
            s_procs[i].stream_root_fd = -1;
            s_procs[i].stream_root[0] = 0; s_procs[i].stream_identity[0] = 0;
            s_procs[i].input_controlled=false;s_procs[i].input_active=false;
            s_procs[i].input_revision=s_procs[i].input_expires=s_procs[i].input_sequence=0;
            s_procs[i].input_last_sequence=s_procs[i].input_last_accepted=0;
            s_procs[i].input_last_status=s_procs[i].input_last_disposition=0;
            s_procs[i].input_last_revision=s_procs[i].input_last_expires=0;
            memset(s_procs[i].input_target,0,65);memset(s_procs[i].input_nonce,0,65);
            memset(s_procs[i].input_last_target,0,65);memset(s_procs[i].input_last_nonce,0,65);
            s_procs[i].stdin_fd = -1;
            s_procs[i].stdout_fd = -1;
            s_procs[i].stderr_fd = -1;
            s_procs[i].stderr_state = 0;
            memset(&s_procs[i].stderr_tail,0,sizeof(s_procs[i].stderr_tail));
            s_procs[i].sandboxed_renderer = sandboxed_renderer;
            s_procs[i].leader_reaped = false;
            s_procs[i].leader_status_valid = false;
            s_procs[i].leader_status = 0;
            s_procs[i].tree_stopped = false;
            s_procs[i].stdout_state = 0;
            memset(&s_procs[i].stdout_tail,0,sizeof(s_procs[i].stdout_tail));
            if (sandboxed_renderer) s_renderer_slots_active++;
            return &s_procs[i];
        }
    }
    return NULL;
}
static struct RtProcSlot* proc_alloc(bool sandboxed_renderer) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return NULL;
    struct RtProcSlot* slot=proc_alloc_locked(sandboxed_renderer);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return slot;
}

/* Caller holds s_proc_lock. Close/free cannot race a read or state query. */
static void proc_free_locked(struct RtProcSlot* slot) {
    if (!slot || (slot->pid == 0 && !slot->byte_endpoint)) return;
    int stdin_fd=slot->stdin_fd, stdout_fd=slot->stdout_fd, stderr_fd=slot->stderr_fd;
    if (slot->stream_child_in >= 0) close(slot->stream_child_in);
    if (slot->stream_child_out >= 0) close(slot->stream_child_out);
    if (slot->stream_root_fd >= 0) close(slot->stream_root_fd);
    slot->stream_child_in = slot->stream_child_out = slot->stream_root_fd = -1;
    slot->stream_ticket = false; slot->stream_phase = 0;
    slot->stream_root[0] = slot->stream_identity[0] = 0;
    if (slot->sandboxed_renderer && s_renderer_slots_active>0) s_renderer_slots_active--;
    slot->stdin_fd=-1;slot->stdout_fd=-1;slot->sandboxed_renderer=false;
    slot->stderr_fd=-1;slot->stderr_state=0;slot->stderr_tail.len=0;
    slot->leader_reaped=false;slot->leader_status_valid=false;slot->leader_status=0;
    slot->tree_stopped=false;slot->stdout_state=0;
    slot->byte_endpoint=false;slot->stdout_started=false;slot->byte_binding[0]=0;
    slot->closing=false;slot->generation=0;slot->pid=0;
    if (stdin_fd>=0) close(stdin_fd);
    if (stdout_fd>=0) close(stdout_fd);
    if (stderr_fd>=0) close(stderr_fd);
}
static void proc_free(struct RtProcSlot* slot) {
    if (pthread_mutex_lock(&s_proc_lock)!=0) return;
    proc_free_locked(slot);
    (void)pthread_mutex_unlock(&s_proc_lock);
}

static bool proc_signal_tree(pid_t pid, int signal_number, bool leader_reaped) {
    if (kill(-pid, signal_number) == 0) return true;
    if (errno != ESRCH) return false;
    if (leader_reaped) return true;
    return kill(pid, signal_number) == 0 || errno == ESRCH;
}

static ssize_t proc_write_some_no_sigpipe(int fd, const char* data, size_t len) {
    sigset_t blocked;
    sigset_t old_mask;
    sigset_t pending;
    struct sigaction action;
    bool sigpipe_was_pending = false;
    bool sigpipe_is_ignored = false;
    bool broken_pipe = false;
    ssize_t written = -1;

    sigemptyset(&blocked);
    sigaddset(&blocked, SIGPIPE);
    if (pthread_sigmask(SIG_BLOCK, &blocked, &old_mask) != 0) return -1;
    if (sigpending(&pending) == 0) {
        sigpipe_was_pending = sigismember(&pending, SIGPIPE) == 1;
    }
    if (sigaction(SIGPIPE, NULL, &action) == 0) {
        sigpipe_is_ignored = action.sa_handler == SIG_IGN;
    }

    /* One nonblocking syscall per registry hold. EINTR is no progress;
     * callers retry only after releasing the registry and restoring the mask. */
    written = write(fd, data, len);
    int write_error = written < 0 ? errno : 0;
    broken_pipe = written < 0 && write_error == EPIPE;

    if (broken_pipe && !sigpipe_was_pending && !sigpipe_is_ignored) {
        int signal_number = 0;
        (void)sigwait(&blocked, &signal_number);
    }
    (void)pthread_sigmask(SIG_SETMASK, &old_mask, NULL);
    if (written < 0 &&
        (write_error == EAGAIN || write_error == EWOULDBLOCK || write_error == EINTR)) {
        return 0;
    }
    if (written < 0) errno = write_error;
    return written;
}

static void proc_close_pair(int fds[2]) {
    if (fds[0] >= 0) close(fds[0]);
    if (fds[1] >= 0) close(fds[1]);
    fds[0] = fds[1] = -1;
}

static bool proc_pipe_cloexec(int fds[2]) {
    if (pipe(fds) != 0) return false;
    int first_flags = fcntl(fds[0], F_GETFD);
    int second_flags = fcntl(fds[1], F_GETFD);
    if (first_flags < 0 || second_flags < 0 ||
        fcntl(fds[0], F_SETFD, first_flags | FD_CLOEXEC) != 0 ||
        fcntl(fds[1], F_SETFD, second_flags | FD_CLOEXEC) != 0) {
        close(fds[0]);
        close(fds[1]);
        return false;
    }
    return true;
}

#if defined(__linux__) || defined(__APPLE__)
static bool proc_renderer_socketpair(int stdin_pipe[2], int stdout_pipe[2]) {
    int sockets[2];
#ifdef SOCK_CLOEXEC
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sockets) != 0) {
        return false;
    }
#else
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) != 0) {
        return false;
    }
    if (fcntl(sockets[0], F_SETFD, FD_CLOEXEC) != 0 ||
        fcntl(sockets[1], F_SETFD, FD_CLOEXEC) != 0) {
        close(sockets[0]);
        close(sockets[1]);
        return false;
    }
#endif
    int parent_read = fcntl(
        sockets[0], F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
    int child_write = fcntl(
        sockets[1], F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
    if (parent_read < 0 || child_write < 0) {
        if (parent_read >= 0) close(parent_read);
        if (child_write >= 0) close(child_write);
        close(sockets[0]);
        close(sockets[1]);
        return false;
    }
    stdin_pipe[0] = sockets[1];
    stdin_pipe[1] = sockets[0];
    stdout_pipe[0] = parent_read;
    stdout_pipe[1] = child_write;
    return true;
}
#endif

#ifdef __APPLE__
static bool proc_move_pipe_fds_above_stdio(int fds[2]) {
    for (int i = 0; i < 2; i++) {
        if (fds[i] > STDERR_FILENO) continue;
        int moved = fcntl(fds[i], F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
        if (moved < 0) return false;
        close(fds[i]);
        fds[i] = moved;
    }
    return true;
}

static pid_t proc_spawn_piped_apple(
        const char* cmd, char** argv, char* const* envp,
        const int stdin_pipe[2], const int stdout_pipe[2],
        const int* stderr_pipe /* NULL = inherit the parent's stderr */,
        bool sandboxed_renderer) {
    posix_spawn_file_actions_t actions;
    posix_spawnattr_t attributes;
    bool actions_initialized = false;
    bool attributes_initialized = false;
    pid_t pid = -1;
    sigset_t defaults;
    char* empty_environment[] = {NULL};

    if (posix_spawn_file_actions_init(&actions) != 0) goto done;
    actions_initialized = true;
    if (posix_spawnattr_init(&attributes) != 0) goto done;
    attributes_initialized = true;

    if (posix_spawn_file_actions_adddup2(
            &actions, stdin_pipe[0], STDIN_FILENO) != 0) {
        goto done;
    }
    if (sandboxed_renderer) {
        if (posix_spawn_file_actions_addopen(
                &actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0) != 0 ||
            posix_spawn_file_actions_addopen(
                &actions, STDERR_FILENO, "/dev/null", O_WRONLY, 0) != 0 ||
#if defined(__APPLE__) && defined(__MAC_OS_X_VERSION_MIN_REQUIRED) && __MAC_OS_X_VERSION_MIN_REQUIRED >= 260000
            posix_spawn_file_actions_addchdir(&actions, "/") != 0) {
#else
            posix_spawn_file_actions_addchdir_np(&actions, "/") != 0) {
#endif
            goto done;
        }
    } else if (posix_spawn_file_actions_adddup2(
            &actions, stdout_pipe[1], STDOUT_FILENO) != 0) {
        goto done;
    }
    if (sandboxed_renderer) {
        /* STDOUT/STDERR already bound to /dev/null above. */
    } else if (stderr_pipe) {
        if (posix_spawn_file_actions_adddup2(
                &actions, stderr_pipe[1], STDERR_FILENO) != 0 ||
            posix_spawn_file_actions_addclose(&actions, stderr_pipe[0]) != 0 ||
            posix_spawn_file_actions_addclose(&actions, stderr_pipe[1]) != 0) {
            goto done;
        }
    } else {
        int stderr_flags = fcntl(STDERR_FILENO, F_GETFD);
        if (stderr_flags >= 0 && (stderr_flags & FD_CLOEXEC) == 0 &&
            posix_spawn_file_actions_addinherit_np(
                &actions, STDERR_FILENO) != 0) {
            goto done;
        }
    }
    if (posix_spawn_file_actions_addclose(&actions, stdin_pipe[0]) != 0 ||
        posix_spawn_file_actions_addclose(&actions, stdin_pipe[1]) != 0 ||
        posix_spawn_file_actions_addclose(&actions, stdout_pipe[0]) != 0 ||
        posix_spawn_file_actions_addclose(&actions, stdout_pipe[1]) != 0) {
        goto done;
    }

    sigemptyset(&defaults);
    sigaddset(&defaults, SIGINT);
    sigaddset(&defaults, SIGTERM);
    sigaddset(&defaults, SIGPIPE);
    if (posix_spawnattr_setpgroup(&attributes, 0) != 0 ||
        posix_spawnattr_setsigdefault(&attributes, &defaults) != 0 ||
        posix_spawnattr_setflags(
            &attributes,
            (short)(POSIX_SPAWN_CLOEXEC_DEFAULT |
                    POSIX_SPAWN_SETPGROUP |
                    POSIX_SPAWN_SETSIGDEF)) != 0) {
        goto done;
    }

    if (sandboxed_renderer) {
        argv[0] = (char*)"simple-browser-renderer";
        if (posix_spawn(
                &pid, cmd, &actions, &attributes, argv,
                empty_environment) != 0) {
            pid = -1;
        }
    } else if (posix_spawnp(
            &pid, cmd, &actions, &attributes, argv,
            envp ? (char**)envp : *_NSGetEnviron()) != 0) {
        pid = -1;
    }

done:
    if (attributes_initialized) (void)posix_spawnattr_destroy(&attributes);
    if (actions_initialized) (void)posix_spawn_file_actions_destroy(&actions);
    return pid;
}
#endif /* __APPLE__ */

/* The executable pin lives in runtime_process_owned.c on Linux (sealed memfd)
 * and Darwin (private snapshot), beside the observation V4 owner, so the seed
 * runtime, which compiles that file but not this one, links the same C
 * implementation. Every other POSIX host fails closed here. */
#ifndef __linux__
int64_t rt_process_pin_executable(const char* canonical_path) {
    (void)canonical_path;
    return -1;
}
#endif

#if !defined(__linux__) && !defined(__APPLE__)
int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    (void)handle;
    return -1;
}
bool rt_process_close_pinned_executable_owned(int64_t handle) {
    (void)handle;
    return false;
}
SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    (void)handle;
    return NULL;
}

SplArray* rt_process_pinned_executable_producer_sha256_value(int64_t handle) {
    (void)handle;
    return NULL;
}
int64_t rt_process_pin_executable_owned(const char* canonical_path) {
    (void)canonical_path;
    return -1;
}

int64_t rt_process_pin_executable_owned_value(const uint8_t* path, uint64_t path_len) {
    if (!path || path_len == 0 || path_len > 4096 || path_len > SIZE_MAX - 1 ||
        path[0] != '/' || memchr(path, '\0', (size_t)path_len)) return -1;
    char* copied = (char*)malloc((size_t)path_len + 1);
    if (!copied) return -1;
    memcpy(copied, path, (size_t)path_len); copied[path_len] = '\0';
    int64_t handle = rt_process_pin_executable_owned(copied);
    free(copied);
    return handle;
}

int rt_process_close_pinned_executable_owned_value(int64_t handle) {
    return rt_process_close_pinned_executable_owned(handle) ? 1 : 0;
}
#endif

bool rt_process_close_pinned_executable(int64_t handle) {
#ifndef __linux__
    (void)handle;
    return false;
#else
    if (handle < 3 || handle > INT_MAX) return false;
    return close((int)handle) == 0;
#endif
}

int64_t rt_process_spawn_pinned_piped(int64_t executable_handle, SplArray* args) {
#ifndef __linux__
    (void)executable_handle;
    (void)args;
    return -1;
#else
    if (executable_handle < 3 || executable_handle > INT_MAX) return -1;
    int fd = (int)executable_handle;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) return -1;
    int64_t argc = args ? rt_array_len(args) : 0;
    if (argc < 0 || argc > 64) return -1;
    char** argv = (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    if (!argv) return -1;
    argv[0] = (char*)"rt-hal-worker";
    for (int64_t i = 0; i < argc; i++) {
        const uint8_t* data = rt_string_data(rt_array_get(args, i));
        argv[i + 1] = (char*)(data ? data : (const uint8_t*)"");
    }
    argv[argc + 1] = NULL;
    int64_t pid = rt_process_spawn_piped_argv(
        "rt-hal-worker", argv, false, fd);
    free(argv);
    return pid;
#endif
}
#if !defined(__APPLE__)
static void proc_close_inherited_fds_except(int keep_fd) {
    if (keep_fd >= 3) {
#if defined(__linux__) && defined(SYS_close_range)
        if (keep_fd > 3) {
            (void)syscall(SYS_close_range, 3U, (unsigned int)keep_fd - 1U, 0U);
        }
        (void)syscall(
            SYS_close_range, (unsigned int)keep_fd + 1U, ~0U, 0U);
        return;
#else
        long max_fd = sysconf(_SC_OPEN_MAX);
        if (max_fd < 0 || max_fd > 1048576) max_fd = 1048576;
        for (int fd = 3; fd < max_fd; fd++) {
            if (fd != keep_fd) close(fd);
        }
        return;
#endif
    }
#if defined(__linux__) && defined(SYS_close_range)
    if (syscall(SYS_close_range, 3U, ~0U, 0U) == 0) return;
#elif defined(__FreeBSD__)
    closefrom(3);
    return;
#endif
    long max_fd = sysconf(_SC_OPEN_MAX);
    if (max_fd < 0 || max_fd > 1048576) max_fd = 1048576;
    for (int fd = 3; fd < max_fd; fd++) close(fd);
}

#ifdef __linux__
/* A comparator is one scalar worker, never a process/thread launcher. Denying
 * creation and session/group escape makes the parent's process-group kill a
 * complete containment boundary rather than a convention the child can evade. */
static bool rt_hal_worker_contain_process_tree(void) {
    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS,
                 (uint32_t)offsetof(struct seccomp_data, nr)),
#ifdef __NR_fork
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_fork, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_vfork
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_vfork, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_clone
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_clone3
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_clone3, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_setsid
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setsid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_setpgid
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_setpgid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
#ifdef __NR_unshare
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_unshare, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
#endif
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)
    };
    struct sock_fprog program = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter
    };
    return prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0 &&
        syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &program) == 0;
}
#endif
#endif

/* ===== Public API ===== */

static int64_t proc_spawn_piped_argv_owned_v1(
        const char* cmd, char** argv, bool sandboxed_renderer,
        int pinned_executable_fd, uint64_t* generation_out, char* const* envp,
        bool split_stderr) {
    if (!cmd || !*cmd) return -1;
    /* Split stderr is only offered on the ordinary execvp lane. */
    if (split_stderr && (sandboxed_renderer || pinned_executable_fd >= 0)) return -1;
#if !defined(__linux__) && !defined(__APPLE__)
    if (sandboxed_renderer) return -1;
#else
    if (sandboxed_renderer && cmd[0] != '/') return -1;
#endif

    struct RtProcSlot* slot = proc_alloc(sandboxed_renderer);
    if (!slot) return -1;
    uint64_t generation = slot->generation; /* captured while pid == -1 */

    /* stdin_pipe[0] = child reads, stdin_pipe[1] = parent writes */
    int stdin_pipe[2];
    /* stdout_pipe[0] = parent reads, stdout_pipe[1] = child writes */
    int stdout_pipe[2];

#if defined(__linux__) || defined(__APPLE__)
    if (sandboxed_renderer) {
        if (!proc_renderer_socketpair(stdin_pipe, stdout_pipe)) {
            proc_free(slot);
            return -1;
        }
    } else
#endif
    {
        if (!proc_pipe_cloexec(stdin_pipe)) {
            proc_free(slot);
            return -1;
        }
        if (!proc_pipe_cloexec(stdout_pipe)) {
            close(stdin_pipe[0]); close(stdin_pipe[1]);
            proc_free(slot);
            return -1;
        }
    }
#ifdef __APPLE__
    if (!proc_move_pipe_fds_above_stdio(stdin_pipe) ||
        !proc_move_pipe_fds_above_stdio(stdout_pipe)) {
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_free(slot);
        return -1;
    }
#endif
    int stdin_flags = fcntl(stdin_pipe[1], F_GETFL, 0);
    if (stdin_flags < 0 ||
        fcntl(stdin_pipe[1], F_SETFL, stdin_flags | O_NONBLOCK) != 0) {
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_free(slot);
        return -1;
    }

    /* Configure both parent endpoints before creating/publishing a child.
     * A failed nonblocking setup must never reach a registry-locked read/write. */
    int stdout_flags = fcntl(stdout_pipe[0], F_GETFL, 0);
    if (stdout_flags < 0 ||
        fcntl(stdout_pipe[0], F_SETFL, stdout_flags | O_NONBLOCK) != 0) {
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_free(slot);
        return -1;
    }

    /* stderr_pipe[0] = parent reads (O_NONBLOCK), stderr_pipe[1] = child's fd 2. */
    int stderr_pipe[2] = {-1, -1};
    if (split_stderr) {
        int stderr_flags = -1;
        bool ready = proc_pipe_cloexec(stderr_pipe);
#ifdef __APPLE__
        ready = ready && proc_move_pipe_fds_above_stdio(stderr_pipe);
#endif
        if (ready) stderr_flags = fcntl(stderr_pipe[0], F_GETFL, 0);
        if (!ready || stderr_flags < 0 ||
            fcntl(stderr_pipe[0], F_SETFL, stderr_flags | O_NONBLOCK) != 0) {
            proc_close_pair(stderr_pipe);
            close(stdin_pipe[0]); close(stdin_pipe[1]);
            close(stdout_pipe[0]); close(stdout_pipe[1]);
            proc_free(slot);
            return -1;
        }
    }

    fflush(stdout);
    fflush(stderr);

#ifdef __APPLE__
    pid_t pid = proc_spawn_piped_apple(
        cmd, argv, envp, stdin_pipe, stdout_pipe,
        split_stderr ? stderr_pipe : NULL, sandboxed_renderer);
#else
    pid_t expected_parent = getpid();
    pid_t pid = fork();
    if (pid < 0) {
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_close_pair(stderr_pipe);
        proc_free(slot);
        return -1;
    }

    if (pid == 0) {
        /* === CHILD === */
        if (setpgid(0, 0) != 0) _exit(127);
        /* Die with the parent where the host can promise it (Linux prctl,
         * FreeBSD procctl). A host without the arm keeps the old behaviour:
         * the child simply continues. A supported arm that fails is fatal, and
         * the getppid re-check closes the race where the parent died first. */
        {
            int64_t pdeath = rt_child_set_pdeathsig(SIGKILL);
            if (pdeath != RT_PTREE_UNSUPPORTED &&
                (pdeath != 0 || getppid() != expected_parent)) {
                _exit(127);
            }
        }
        int null_fd = -1;
        if (sandboxed_renderer) {
            null_fd = open("/dev/null", O_WRONLY);
            if (null_fd < 0) _exit(127);
        }

        /* Wire pipes to stdio */
        if (dup2(stdin_pipe[0], STDIN_FILENO) < 0 ||
            dup2(
                sandboxed_renderer ? null_fd : stdout_pipe[1],
                STDOUT_FILENO) < 0 ||
            (sandboxed_renderer && dup2(null_fd, STDERR_FILENO) < 0) ||
            (pinned_executable_fd >= 0 &&
             dup2(stdout_pipe[1], STDERR_FILENO) < 0) ||
            (split_stderr && dup2(stderr_pipe[1], STDERR_FILENO) < 0)) {
            _exit(127);
        }

        /* Close all parent-side fds */
        proc_close_inherited_fds_except(pinned_executable_fd);

        /* Reset signal handlers */
        signal(SIGINT,  SIG_DFL);
        signal(SIGTERM, SIG_DFL);
        signal(SIGPIPE, SIG_DFL);

        if (sandboxed_renderer) {
#if defined(__linux__) || defined(__APPLE__)
            char* empty_environment[] = {NULL};
            argv[0] = (char*)"simple-browser-renderer";
            if (chdir("/") != 0) _exit(127);
            execve(cmd, argv, empty_environment);
#endif
        } else if (pinned_executable_fd >= 0) {
#ifdef __linux__
            char* rt_hal_environment[] = {
                (char*)"LANG=C", (char*)"LC_ALL=C", (char*)"TZ=UTC",
                (char*)"PATH=/nonexistent", NULL
            };
            if (!rt_hal_worker_contain_process_tree()) _exit(127);
            fexecve(pinned_executable_fd, argv, rt_hal_environment);
#endif
        } else if (envp) {
            /* cmd was resolved against the PARENT PATH before fork; the
             * explicit environment never redirects command lookup. */
            execve(cmd, argv, (char**)envp);
        } else {
            execvp(cmd, argv);
        }
        _exit(127); /* exec failed */
    }
#endif

    /* === PARENT === */
#ifndef __APPLE__
    if (setpgid(pid, pid) != 0 && errno != EACCES && errno != ESRCH) {
        kill(pid, SIGKILL);
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_close_pair(stderr_pipe);
        proc_free(slot);
        return -1;
    }
#else
    if (pid < 0) {
        close(stdin_pipe[0]); close(stdin_pipe[1]);
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        proc_close_pair(stderr_pipe);
        proc_free(slot);
        return -1;
    }
#endif
    /* Close child-side ends */
    close(stdin_pipe[0]);
    close(stdout_pipe[1]);
    if (stderr_pipe[1] >= 0) { close(stderr_pipe[1]); stderr_pipe[1] = -1; }

    /* The reserved slot is invisible until all endpoints are ready. */
    if (pthread_mutex_lock(&s_proc_lock) != 0) {
        close(stdin_pipe[1]); close(stdout_pipe[0]);
        proc_close_pair(stderr_pipe);
        (void)proc_signal_tree(pid, SIGKILL, false);
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
        proc_free(slot);
        return -1;
    }
    slot->stdin_fd = stdin_pipe[1];
    slot->stdout_fd = stdout_pipe[0];
    slot->stderr_fd = stderr_pipe[0];
    slot->stderr_state = 0;
    slot->stderr_tail.len = 0;
    slot->pid = pid;
    if (generation_out) *generation_out = generation;
    (void)pthread_mutex_unlock(&s_proc_lock);

    return (int64_t)pid;
}

static int64_t rt_process_spawn_piped_argv(const char* cmd, char** argv,
        bool sandboxed_renderer, int pinned_executable_fd) {
    return proc_spawn_piped_argv_owned_v1(cmd, argv, sandboxed_renderer, pinned_executable_fd, NULL, NULL, false);
}

/*
 * Fork + exec `cmd` with `args`, wiring up stdin/stdout pipes.
 * Returns the child PID on success, -1 on error.
 */
int64_t rt_process_spawn_piped(const char* cmd, SplArray* args) {
    int64_t argc = args ? rt_array_len(args) : 0;
    char** argv = (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    if (!argv) return -1;
    argv[0] = (char*)cmd;
    for (int64_t i = 0; i < argc; i++) {
        const uint8_t* data = rt_string_data(rt_array_get(args, i));
        argv[i + 1] = (char*)(data ? data : (const uint8_t*)"");
    }
    argv[argc + 1] = NULL;
    int64_t pid = rt_process_spawn_piped_argv(cmd, argv, false, -1);
    free(argv);
    return pid;
}

int64_t rt_process_spawn_piped_generation_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    if (!piped_ref_spawn_input_valid_v1(cmd, cmd_len, args)) return -1;
    int64_t count = args ? rt_array_len(args) : 0;
    char* argv[PIPED_REF_MAX_ARGS_V1 + 2];
    argv[0] = (char*)cmd;
    for (int64_t i = 0; i < count; i++) argv[i+1] = (char*)rt_string_data(rt_array_get(args, i));
    argv[count+1] = NULL;
    uint64_t generation = 0;
    if (proc_spawn_piped_argv_owned_v1(cmd, argv, false, -1, &generation, NULL, false) <= 0) return -1;
    return (int64_t)generation;
}

/* ===== Explicit child environment + bounded readiness (POSIX) =====
 * Codes are shared with the Windows twin, the interpreter/JIT lane and the
 * Rust piped observer: see PIPED_WAIT_*_V1 in runtime_process_observer_private.h. */
extern char** environ;
static int posix_child_env_key_cmp_v1(const char* a, const char* b) {
    while (*a && *a != '=' && *a == *b) { a++; b++; }
    unsigned char ca = (unsigned char)(*a == '=' ? 0 : *a);
    unsigned char cb = (unsigned char)(*b == '=' ? 0 : *b);
    return (int)ca - (int)cb;
}
static int posix_child_env_sort_v1(const void* a, const void* b) {
    return posix_child_env_key_cmp_v1(*(const char* const*)a, *(const char* const*)b);
}
/* Parent-side, pre-fork envp. Only the pointer arrays are allocated: entries
 * borrow the caller's immutable "KEY=VALUE" texts and the parent's environ
 * strings, both alive until exec/posix_spawn returns. The child only calls
 * execve. mode 0 overlays the parent environment (requested keys win), mode 1
 * is an exact replacement. _SIMPLE_STACK_SET never reaches the child. Returns NULL
 * with *error = EINVAL (bad mode/entry/duplicate key) or ENOMEM. */
static char** posix_child_envp_v1(SplArray* environment, int64_t mode, int* error) {
    *error = EINVAL;
    int64_t count = environment ? rt_array_len(environment) : 0;
    if ((mode != 0 && mode != 1) || count < 0 || count > PIPED_ENV_MAX_ENTRIES_V1) return NULL;
    size_t inherited = 0;
    if (mode == 0 && environ)
        for (char** e = environ; *e && inherited <= PIPED_ENV_MAX_ENTRIES_V1; e++) inherited++;
    if (inherited > PIPED_ENV_MAX_ENTRIES_V1) return NULL;
    const char** requested = (const char**)calloc((size_t)count + 1, sizeof(char*));
    char** envp = (char**)calloc((size_t)count + inherited + 1, sizeof(char*));
    if (!requested || !envp) { free(requested); free(envp); *error = ENOMEM; return NULL; }
    uint64_t bytes = 0;
    for (int64_t i = 0; i < count; i++) {
        int64_t text = rt_array_get(environment, i);
        const char* data = (const char*)rt_string_data(text);
        uint64_t length = rt_string_len(text);
        const char* equals = data ? (const char*)memchr(data, '=', (size_t)length) : NULL;
        if (!data || length == 0 || length > PIPED_ENV_MAX_BYTES_V1 - bytes ||
            memchr(data, 0, (size_t)length) || !equals || equals == data) goto invalid;
        bytes += length;
        requested[i] = data;
    }
    qsort(requested, (size_t)count, sizeof(char*), posix_child_env_sort_v1);
    for (int64_t i = 1; i < count; i++)
        if (posix_child_env_key_cmp_v1(requested[i - 1], requested[i]) == 0) goto invalid;
    size_t used = 0;
    for (size_t i = 0; i < inherited; i++) {
        char* entry = environ[i];
        if (!strchr(entry, '=') || strncmp(entry, "_SIMPLE_STACK_SET=", 18) == 0) continue;
        if (count && bsearch(&entry, requested, (size_t)count, sizeof(char*), posix_child_env_sort_v1)) continue;
        envp[used++] = entry;
    }
    for (int64_t i = 0; i < count; i++)
        if (strncmp(requested[i], "_SIMPLE_STACK_SET=", 18) != 0) envp[used++] = (char*)requested[i];
    envp[used] = NULL;
    free(requested);
    *error = 0;
    return envp;
invalid:
    free(requested); free(envp);
    return NULL;
}
/* execvp-equivalent lookup against the PARENT PATH, done before fork so the
 * child stays async-signal-safe and an explicit PATH override cannot retarget
 * which program runs. */
static bool posix_resolve_command_v1(const char* cmd, char* out, size_t capacity) {
    size_t length = strlen(cmd);
    if (strchr(cmd, '/')) {
        if (length >= capacity) return false;
        memcpy(out, cmd, length + 1);
        return true;
    }
    const char* path = getenv("PATH");
    if (!path || !*path) path = "/usr/bin:/bin";
    for (const char* start = path;; ) {
        const char* end = strchr(start, ':');
        size_t dir = end ? (size_t)(end - start) : strlen(start);
        int written = dir ? snprintf(out, capacity, "%.*s/%s", (int)dir, start, cmd)
                          : snprintf(out, capacity, "./%s", cmd);
        struct stat info;
        if (written > 0 && (size_t)written < capacity && stat(out, &info) == 0 &&
            S_ISREG(info.st_mode) && access(out, X_OK) == 0) return true;
        if (!end) return false;
        start = end + 1;
    }
}
static char** posix_spawn_argv_v1(const char* cmd, SplArray* args) {
    int64_t argc = args ? rt_array_len(args) : 0;
    if (argc < 0 || argc > 32768) return NULL;
    char** argv = (char**)calloc((size_t)argc + 2, sizeof(char*));
    if (!argv) return NULL;
    argv[0] = (char*)cmd;
    for (int64_t i = 0; i < argc; i++) {
        const uint8_t* data = rt_string_data(rt_array_get(args, i));
        argv[i + 1] = (char*)(data ? data : (const uint8_t*)"");
    }
    return argv;
}
int64_t simple_piped_owner_spawn_environment_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    if (!cmd || !*cmd) return PIPED_ENV_INVALID_V1;
    int error = 0;
    char** envp = posix_child_envp_v1(environment, mode, &error);
    if (!envp) return error == EINVAL ? PIPED_ENV_INVALID_V1 : -1;
    char resolved[4096];
    char** argv = posix_resolve_command_v1(cmd, resolved, sizeof(resolved))
        ? posix_spawn_argv_v1(cmd, args) : NULL;
    int64_t pid = argv
        ? proc_spawn_piped_argv_owned_v1(resolved, argv, false, -1, NULL, envp, false) : -1;
    free(argv);
    free(envp);
    return pid;
}
/* Async (non-piped) twin over the same envp policy. Children stay in the
 * caller's group and are reaped by rt_process_wait, exactly like
 * rt_process_spawn_async. */
int64_t simple_process_spawn_async_environment_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    if (!cmd || !*cmd) return PIPED_ENV_INVALID_V1;
    int error = 0;
    char** envp = posix_child_envp_v1(environment, mode, &error);
    if (!envp) return error == EINVAL ? PIPED_ENV_INVALID_V1 : -1;
    char resolved[4096];
    char** argv = posix_resolve_command_v1(cmd, resolved, sizeof(resolved))
        ? posix_spawn_argv_v1(cmd, args) : NULL;
    pid_t pid = -1;
    if (argv) {
        fflush(stdout);
        fflush(stderr);
        if (posix_spawn(&pid, resolved, NULL, NULL, argv, envp) != 0) pid = -1;
    }
    free(argv);
    free(envp);
    return pid > 0 ? (int64_t)pid : -1;
}
static int64_t posix_monotonic_ms_v1(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return -1;
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}
/* Readiness never holds s_proc_lock across the wait: the stream is dup()ed
 * under the lock, polled on the private duplicate, then closed. A concurrent
 * close cannot recycle the descriptor under us; EOF still follows the write
 * ends, which the duplicate does not hold. */
int64_t simple_piped_owner_wait_readable_v1(int64_t pid, int64_t stream, int64_t timeout_ms) {
    if (pid <= 0 || pid > INT_MAX || (stream != PIPED_STREAM_STDOUT_V1 && stream != PIPED_STREAM_STDERR_V1) ||
        timeout_ms < 0 || timeout_ms > PIPED_WAIT_MAX_MS_V1) return PIPED_WAIT_INVALID_V1;
    if (pthread_mutex_lock(&s_proc_lock) != 0) return PIPED_WAIT_OS_ERROR_V1;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    int64_t early = 0;
    int fd = -1;
    if (!slot || slot->closing) early = PIPED_WAIT_UNKNOWN_V1;
    else if (slot->stream_ticket) early = PIPED_WAIT_NOT_PIPED_V1; /* stream owned by a ticket holder */
    else {
        int target_fd = stream == PIPED_STREAM_STDERR_V1 ? slot->stderr_fd : slot->stdout_fd;
        int state = stream == PIPED_STREAM_STDERR_V1 ? slot->stderr_state : slot->stdout_state;
        if (target_fd < 0) early = PIPED_WAIT_NOT_PIPED_V1;
        else if (state != 0) early = PIPED_WAIT_READY_V1; /* EOF/error is observable now */
        else if ((fd = fcntl(target_fd, F_DUPFD_CLOEXEC, 3)) < 0) early = PIPED_WAIT_OS_ERROR_V1;
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    if (early != 0) return early;
    int64_t start = posix_monotonic_ms_v1();
    int64_t result = PIPED_WAIT_OS_ERROR_V1;
    for (;;) {
        int64_t elapsed = start < 0 ? 0 : posix_monotonic_ms_v1() - start;
        int64_t remaining = timeout_ms - (elapsed < 0 ? 0 : elapsed);
        if (remaining < 0) remaining = 0;
        struct pollfd item = {fd, POLLIN, 0};
        int ready = poll(&item, 1, (int)remaining);
        if (ready > 0) { result = PIPED_WAIT_READY_V1; break; } /* POLLIN/POLLHUP/POLLERR: read decides */
        if (ready == 0) {
            if (remaining == 0 || start < 0) { result = PIPED_WAIT_TIMEOUT_V1; break; }
            continue; /* early wake: recompute against the deadline */
        }
        if (errno != EINTR) break;
    }
    close(fd);
    return result;
}

int64_t rt_process_piped_pid_for_generation_v1(int64_t generation) {
    if (generation <= 0) return -2;
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    int64_t pid = -2;
    for (int i = 0; i < RT_PROC_MAX; i++) {
        if (s_procs[i].generation == (uint64_t)generation && s_procs[i].pid > 0 && !s_procs[i].closing && !s_procs[i].stream_ticket) {
            pid = s_procs[i].pid; break;
        }
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    return pid;
}
/* Caller holds s_proc_lock until its read/write/state operation finishes. */
static struct RtProcSlot* proc_ref_v1(int64_t pid, int64_t generation) {
    if (pid <= 0 || pid > INT_MAX || generation <= 0) return NULL;
    for (int i = 0; i < RT_PROC_MAX; i++) {
        struct RtProcSlot* slot = &s_procs[i];
        if (slot->pid == (pid_t)pid && slot->generation == (uint64_t)generation && !slot->stream_ticket) return slot;
    }
    return NULL;
}

int64_t rt_browser_renderer_spawn_sandboxed(
        const char* cmd, SplArray* args) {
#if !defined(__linux__) && !defined(__APPLE__)
    (void)cmd;
    (void)args;
    return -1;
#else
    int64_t argc = args ? rt_array_len(args) : 0;
    if (argc < 0 || (uint64_t)argc > SIZE_MAX / sizeof(char*) - 2) return -1;
    char** argv = (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    if (!argv) return -1;
    argv[0] = (char*)"simple-browser-renderer";
    for (int64_t i = 0; i < argc; i++) {
        const uint8_t* data = rt_string_data(rt_array_get(args, i));
        argv[i + 1] = (char*)(data ? data : (const uint8_t*)"");
    }
    argv[argc + 1] = NULL;
    int64_t pid = rt_process_spawn_piped_argv(cmd, argv, true, -1);
    free(argv);
    return pid;
#endif
}

/* Peak RSS (KiB) of the child reaped by the latest rt_process_wait (wait4
 * ru_maxrss), and whether that reap is newer than the latest run_capture. */
static _Thread_local int64_t posix_wait_peak_rss_kib = -1;
static _Thread_local int posix_wait_peak_is_latest = 0;
static _Thread_local int64_t posix_wait_cpu_ms = -1;

static SplArray* posix_process_run_capture_admission_v1(const char* cmd, uint64_t cmd_len, SplArray* args,
        int64_t timeout_ms, int64_t max_output_bytes, int raw_bytes,
        int64_t expires_at_unix_ms, int64_t* flags) {
    if (flags) *flags = 8 | 64; /* rejected before any native child exists */
    posix_wait_peak_is_latest = 0;
    if (raw_bytes && (timeout_ms < 0 || max_output_bytes < 0 || max_output_bytes > 16777216))
        return process_capture_result("", 0, "", 0, -1, 0, timeout_ms, 1, 0);
    if (!cmd || cmd_len == 0 || cmd_len > SIZE_MAX - 1) {
        return process_capture_result("", 0, raw_bytes ? "" : "missing command", raw_bytes ? 0 : 15, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    }
    if (raw_bytes && (cmd_len > 1048576 || memchr(cmd, '\0', (size_t)cmd_len)))
        return process_capture_result("", 0, "", 0, -1, 0, timeout_ms, 1, max_output_bytes);

    char* cmd_c = (char*)malloc((size_t)cmd_len + 1);
    if (!cmd_c) return process_capture_result("", 0, raw_bytes ? "" : "process spawn failed", raw_bytes ? 0 : 20, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    memcpy(cmd_c, cmd, (size_t)cmd_len);
    cmd_c[cmd_len] = '\0';

    int64_t argc = args ? rt_array_len(args) : 0;
    if (raw_bytes && (argc < 0 || argc > 65536)) {
        free(cmd_c);
        return process_capture_result("", 0, "", 0, -1, 0, timeout_ms, 1, max_output_bytes);
    }
    char** argv = (char**)malloc(sizeof(char*) * (size_t)(argc + 2));
    if (!argv) {
        free(cmd_c);
        return process_capture_result("", 0, raw_bytes ? "" : "process spawn failed", raw_bytes ? 0 : 20, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    }
    argv[0] = cmd_c;
    for (int64_t i = 0; i < argc; i++) {
        const uint8_t* data = rt_string_data(rt_array_get(args, i));
        argv[i + 1] = (char*)(data ? data : (const uint8_t*)"");
    }
    argv[argc + 1] = NULL;

    int admission_pipe[2] = {-1, -1};
    /* Preserve every preexisting ordinary text/raw/unbounded expiry0 route.
     * Only new structured/admitted capture requires the stronger FD owner. */
    int isolated_capture = flags != NULL || expires_at_unix_ms > 0;
    int64_t child_pid = isolated_capture
        ? simple_fork_child_setup_capture_v2(expires_at_unix_ms, admission_pipe)
        : rt_fork_child_setup();
    if (child_pid == 0) {
        /* The captured setup already closed every unrelated descriptor and
         * remapped the sole private writer to CLOEXEC FD3. */
        if (isolated_capture) { admission_pipe[0] = -1; admission_pipe[1] = 3; }
        int null_fd = open("/dev/null", O_RDONLY);
        if ((null_fd < 0 || dup2(null_fd, STDIN_FILENO) < 0) && isolated_capture) {
            const unsigned char rejected = 4;
            ssize_t ignored = write(3, &rejected, 1);
            (void)ignored;
            rt_fork_child_exit(126);
        }
        if (null_fd >= 0 && null_fd != STDIN_FILENO) close(null_fd);
        (void)unsetenv("_SIMPLE_STACK_SET");
        if (expires_at_unix_ms > 0) {
            int admitted = simple_process_launch_admission_check_v1(expires_at_unix_ms);
            if (admitted != 0) {
                unsigned char outcome = admitted > 0 ? 1 : 2;
                ssize_t written;
                do { written = write(admission_pipe[1], &outcome, 1); } while (written < 0 && errno == EINTR);
                rt_fork_child_exit(125);
            }
        }
        if (expires_at_unix_ms > 0) execv(cmd_c, argv);
        else execvp(cmd_c, argv);
        if (admission_pipe[1] >= 0) {
            unsigned char outcome = 3; /* exec rejected, not a workload exit */
            ssize_t written;
            do { written = write(admission_pipe[1], &outcome, 1); } while (written < 0 && errno == EINTR);
        }
        perror("rt_process_run_timeout execvp");
        rt_fork_child_exit(127);
    }

    if (admission_pipe[1] >= 0) close(admission_pipe[1]);
    free(argv);
    free(cmd_c);
    if (child_pid < 0) {
        if (admission_pipe[0] >= 0) close(admission_pipe[0]);
        if (flags) *flags = child_pid == -2 ? 32 : 8 | 64;
        return process_capture_result("", 0, raw_bytes ? "" : "process spawn failed", raw_bytes ? 0 : 20, -1, 0, timeout_ms, raw_bytes, max_output_bytes);
    }
    if (flags) *flags = 8; /* child exists: failures are uncertain until reaped */

    int64_t code = raw_bytes
        ? simple_fork_parent_wait_bounded_bytes(child_pid, timeout_ms, (uint64_t)max_output_bytes)
        : max_output_bytes < 0
        ? rt_fork_parent_wait(child_pid, timeout_ms > 0 ? timeout_ms : 0)
        : rt_fork_parent_wait_bounded(child_pid, timeout_ms > 0 ? timeout_ms : 0,
                                      (uint64_t)max_output_bytes);
    int timed_out = rt_fork_parent_timed_out() ? 1 : 0;
    if (rt_fork_parent_signaled()) code = -1;
    const char* out = rt_fork_parent_stdout();
    const char* err = rt_fork_parent_stderr();
    uint64_t out_len = 0, err_len = 0;
    simple_fork_parent_capture_lengths(&out_len, &err_len);
    int64_t capture_flags = simple_fork_parent_capture_flags_v1();
    if (code < 0 || rt_fork_parent_signaled()) capture_flags |= 8;
    if (isolated_capture) {
        unsigned char outcome = 0;
        ssize_t observed;
        do { observed = read(admission_pipe[0], &outcome, 1); } while (observed < 0 && errno == EINTR);
        close(admission_pipe[0]);
        if (observed == 1 && code == 125 && (capture_flags & 8) == 0 && (outcome == 1 || outcome == 2)) {
            capture_flags = outcome == 1 ? 32 : 8 | 64;
            code = -1;
        } else if (observed == 1 && (capture_flags & 8) == 0 &&
                ((code == 127 && outcome == 3) || (code == 126 && outcome == 4))) {
            capture_flags = 8 | 64;
            code = -1;
        } else if (observed != 0) {
            capture_flags |= 8; /* malformed/unconfirmed admission channel */
        }
    } else if (code == 127 && err && strstr(err, "rt_process_run_timeout execvp") != NULL) code = -1;
    if (flags) *flags = capture_flags;
    SplArray* copied_result = process_capture_result(out, (size_t)out_len, err, (size_t)err_len,
                                  code, raw_bytes ? 0 : timed_out, timeout_ms, raw_bytes, raw_bytes ? max_output_bytes : -1);
    simple_fork_parent_capture_release_v1();
    return copied_result;
}

static SplArray* posix_process_run_capture(const char* cmd, uint64_t cmd_len, SplArray* args,
        int64_t timeout_ms, int64_t max_output_bytes, int raw_bytes) {
    return posix_process_run_capture_admission_v1(cmd, cmd_len, args, timeout_ms,
        max_output_bytes, raw_bytes, 0, NULL);
}

static int posix_bounded_args_valid(SplArray* args) {
    int64_t count = args ? rt_array_len(args) : 0;
    if (count < 0 || count > 32768) return 0;
    for (int64_t i = 0; i < count; i++) {
        int64_t value = rt_array_get(args, i);
        if (value == 3) continue;
        uint64_t size = rt_string_len(value);
        const uint8_t* data = rt_string_data(value);
        if (!data || size > 16777216 || memchr(data, 0, (size_t)size)) return 0;
    }
    return 1;
}

int64_t* rt_process_run_bounded_admitted_tuple_v1(const char* cmd, uint64_t length,
        SplArray* args, SplArray* environment, int64_t mode, int64_t timeout,
        int64_t cap, int64_t expires_at_unix_ms) {
    static _Thread_local int64_t block[4];
    block[0] = block[1] = 3; block[2] = -1; block[3] = 8 | 64;
    /* mode 2 inherits the trusted parent environment. No empty-env fallback. */
    if (mode != 2 || (environment && rt_array_len(environment) != 0) ||
            !cmd || !length || cmd[0] != '/' || length > 1048576 || memchr(cmd, 0, (size_t)length) ||
            timeout <= 0 || cap <= 0 || cap > 16777216 || expires_at_unix_ms <= 0) return block;
    if (!posix_bounded_args_valid(args)) return block;
    int64_t flags = 8 | 64;
    SplArray* result = posix_process_run_capture_admission_v1(cmd, length, args,
        timeout, cap, 0, expires_at_unix_ms, &flags);
    if (!result) { block[3] = 8; return block; }
    block[0] = rt_array_get(result, 0); block[1] = rt_array_get(result, 1);
    block[2] = rt_value_as_int(rt_array_get(result, 2)); block[3] = flags;
    rt_array_free(result);
    return block;
}

int64_t* rt_process_run_bounded_observed_tuple_v1(const char* cmd, uint64_t length,
        SplArray* args, int64_t timeout, int64_t cap) {
    static _Thread_local int64_t block[4];
    block[0] = block[1] = 3; block[2] = -1; block[3] = 8 | 64;
    if (!cmd || !length || length > 1048576 || memchr(cmd, 0, (size_t)length) ||
            timeout <= 0 || cap <= 0 || cap > 16777216) return block;
    if (!posix_bounded_args_valid(args)) return block;
    int64_t flags = 8;
    SplArray* result = posix_process_run_capture_admission_v1(cmd, length, args,
        timeout, cap, 0, 0, &flags);
    if (!result) { block[3] = 8; return block; }
    block[0] = rt_array_get(result, 0); block[1] = rt_array_get(result, 1);
    block[2] = rt_value_as_int(rt_array_get(result, 2)); block[3] = flags;
    rt_array_free(result); return block;
}

/* (cmd_ptr, cmd_len, args, timeout_ms) -> RuntimeValue (array), per
 * runtime_sffi.rs:1423, matching the canonical Rust definition
 * (sffi/env_process.rs:1094 -> RuntimeValue).
 *
 * The BODY was already correct -- posix_process_run_capture builds the result
 * with rt_array_new / rt_array_push / rt_string_new, so it carries
 * RT_VALUE_TAG_HEAP and the rt_core registry owns it. Measured through the ABI
 * the compiler emits, in all three C link orders: raw=0x...2e1, tag=1,
 * array_len=3. cmd_len is honoured and forwarded. Only the C RETURN TYPE was
 * spelled `SplArray*` where the compiler says I64, which is what the extern ABI
 * gate flagged; this is a signature correction, not a behaviour change. */
int64_t rt_process_run_timeout(const char* cmd, uint64_t cmd_len, SplArray* args, int64_t timeout_ms) {
    return (int64_t)(uintptr_t)posix_process_run_capture(cmd, cmd_len, args, timeout_ms, -1, 0);
}

/* Peak RSS (KiB) of the child reaped by the most recent run_timeout /
 * run_bounded call: wait4() ru_maxrss captured in runtime_fork.c. -1 = not
 * measured (0 is never a real peak). Shared fork-parent state, not per thread. */
int64_t rt_process_last_child_peak_rss_kib(void) {
    if (posix_wait_peak_is_latest) return posix_wait_peak_rss_kib;
    int64_t bytes = rt_fork_parent_peak_rss_bytes();
    return bytes > 0 ? bytes / 1024 : -1;
}

/* Peak commit (KiB) of the reaped child: a Windows-only measure
 * (PeakPagefileUsage). POSIX has no per-child peak commit at reap, so this is
 * always -1 (not measured); callers keep using the peak RSS above. */
int64_t rt_process_last_child_peak_commit_kib(void) {
    return -1;
}

/* User+system CPU (ms) of the same reaped child: wait4() ru_utime+ru_stime.
 * -1 = not measured (the fork capture recorded no rusage). */
int64_t rt_process_last_child_cpu_ms(void) {
    if (posix_wait_peak_is_latest) return posix_wait_cpu_ms;
    if (rt_fork_parent_peak_rss_bytes() <= 0) return -1;
    return (rt_fork_parent_user_cpu_micros() + rt_fork_parent_system_cpu_micros()) / 1000;
}

SplArray* rt_process_run_bounded(const char* cmd, uint64_t cmd_len, SplArray* args,
                                 int64_t timeout_ms, int64_t max_output_bytes) {
    if (max_output_bytes < 0 || (uint64_t)max_output_bytes > SIZE_MAX - 97U) {
        return process_timeout_result("", "", -1, 0, timeout_ms);
    }
    return posix_process_run_capture(cmd, cmd_len, args, timeout_ms, max_output_bytes, 0);
}

/* SPL_RUST_PEER_WEAK (runtime.h): strong beside the Rust archive, whose copy
 * reads `args` (a C SplArray) as a RuntimeValue and returns a Rust array. */
SPL_RUST_PEER_WEAK int64_t rt_process_run_bounded_bytes(const char* cmd, uint64_t cmd_len, SplArray* args,
                                                       int64_t timeout_ms, int64_t max_output_bytes) {
    return (int64_t)(uintptr_t)posix_process_run_capture(cmd, cmd_len, args, timeout_ms, max_output_bytes, 1);
}

static bool posix_apply_rlimit_v1(int resource, int64_t value) {
    if (value <= 0) return true;
    struct rlimit rl;
    rl.rlim_cur = (rlim_t)value;
    rl.rlim_max = (rlim_t)value;
    return setrlimit(resource, &rl) == 0;
}

SplArray* rt_process_run_with_limits(const char* cmd, uint64_t cmd_len, SplArray* args,
                                     int64_t timeout_ms, int64_t memory_bytes,
                                     int64_t cpu_seconds, int64_t max_fds,
                                     int64_t max_procs) {
    if (!cmd || cmd_len == 0 || cmd_len > SIZE_MAX - 1 || memchr(cmd, '\0', (size_t)cmd_len)) {
        return process_timeout_result("", "rt_process_run_with_limits: invalid command", -1, 0, timeout_ms);
    }
    if (args) {
        int64_t argc = rt_array_len(args);
        if (argc < 0 || argc > 32768) {
            return process_timeout_result("", "rt_process_run_with_limits: invalid args", -1, 0, timeout_ms);
        }
        for (int64_t i = 0; i < argc; i++) {
            int64_t item = rt_array_get(args, i);
            uint64_t len = rt_string_len(item);
            const uint8_t* data = rt_string_data(item);
            if (len > 0 && (!data || memchr(data, '\0', (size_t)len))) {
                return process_timeout_result("", "rt_process_run_with_limits: invalid arg", -1, 0, timeout_ms);
            }
        }
    }
    char* cmd_buf = (char*)malloc((size_t)cmd_len + 1);
    if (!cmd_buf) {
        return process_timeout_result("", "rt_process_run_with_limits: out of memory", -1, 0, timeout_ms);
    }
    memcpy(cmd_buf, cmd, (size_t)cmd_len);
    cmd_buf[cmd_len] = '\0';
    char** argv = posix_spawn_argv_v1(cmd_buf, args);
    if (!argv) {
        free(cmd_buf);
        return process_timeout_result("", "rt_process_run_with_limits: out of memory", -1, 0, timeout_ms);
    }
    int64_t pid = rt_fork_child_setup();
    if (pid < 0) {
        free(argv);
        free(cmd_buf);
        return process_timeout_result("", "rt_process_run_with_limits: fork failed", -1, 0, timeout_ms);
    }
    if (pid == 0) {
        bool ok = true;
#ifdef RLIMIT_AS
        if (ok && !posix_apply_rlimit_v1(RLIMIT_AS, memory_bytes)) ok = false;
#else
        if (memory_bytes > 0) ok = false;
#endif
#ifdef RLIMIT_CPU
        if (ok && !posix_apply_rlimit_v1(RLIMIT_CPU, cpu_seconds)) ok = false;
#else
        if (cpu_seconds > 0) ok = false;
#endif
#ifdef RLIMIT_NOFILE
        if (ok && !posix_apply_rlimit_v1(RLIMIT_NOFILE, max_fds)) ok = false;
#else
        if (max_fds > 0) ok = false;
#endif
#ifdef RLIMIT_NPROC
        if (ok && !posix_apply_rlimit_v1(RLIMIT_NPROC, max_procs)) ok = false;
#else
        if (max_procs > 0) ok = false;
#endif
        if (!ok) {
            perror("rt_process_run_with_limits setrlimit");
            _exit(126);
        }
        execvp(cmd_buf, argv);
        perror("rt_process_run_with_limits execvp");
        _exit(127);
    }
    int64_t code = rt_fork_parent_wait(pid, timeout_ms);
    const char* out = rt_fork_parent_stdout();
    const char* err = rt_fork_parent_stderr();
    bool timed_out = rt_fork_parent_timed_out();
    free(argv);
    free(cmd_buf);
    if (timed_out) {
        return process_timeout_result(out ? out : "", (err && *err) ? err : "TIMEOUT", -1, 0, timeout_ms);
    }
    if ((code == 127 && err && strstr(err, "rt_process_run_with_limits execvp") != NULL) ||
        (code == 126 && err && strstr(err, "rt_process_run_with_limits setrlimit") != NULL)) {
        code = -1;
    }
    SplArray* res = rt_array_new(3);
    rt_array_push(res, rt_string_new((const uint8_t*)(out ? out : ""), out ? (uint64_t)strlen(out) : 0));
    rt_array_push(res, rt_string_new((const uint8_t*)(err ? err : ""), err ? (uint64_t)strlen(err) : 0));
    rt_array_push(res, rt_value_int(code));
    return res;
}

int64_t rt_editor_spawn_simple_dap(void) {
    char* argv[] = {
        "src/compiler_rust/target/debug/simple",
        "run",
        "src/app/dap/simple_dap_main.spl",
        NULL
    };
    return rt_process_spawn_piped_argv(argv[0], argv, false, -1);
}

bool rt_editor_start_simple_dap(int64_t pid) {
    const char* init = "Content-Length: 84\r\n\r\n{\"seq\":1,\"type\":\"request\",\"command\":\"initialize\",\"arguments\":{\"adapterID\":\"simple\"}}";
    const char* launch = "Content-Length: 113\r\n\r\n{\"seq\":2,\"type\":\"request\",\"command\":\"launch\",\"arguments\":{\"program\":\"src/app/dap/simple_dap_main.spl\",\"cwd\":\".\"}}";
    return rt_process_write_stdin(pid, init) && rt_process_write_stdin(pid, launch);
}

bool rt_editor_wait_simple_dap_stopped(int64_t pid) {
    for (int i = 0; i < 40; i++) {
        if (rt_editor_poll_simple_dap_stopped(pid)) return true;
        usleep(100000);
    }
    return false;
}

/*
 * Write `data` to the process's stdin.
 * Returns true on success, false on error or unknown pid.
 */
static int64_t posix_core_rt_process_write_stdin_some(
    int64_t pid, const char* data, int64_t data_len,
    int64_t offset, int64_t max_bytes);

bool rt_process_write_stdin(int64_t pid, const char* data) {
    if (pid <= 0 || !data) return false;
    size_t length = strlen(data);
    if ((uint64_t)length > (uint64_t)INT64_MAX || pthread_mutex_lock(&s_proc_lock) != 0) return false;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    uint64_t generation = slot && !slot->closing && slot->stdin_fd >= 0
        ? slot->generation : 0;
    (void)pthread_mutex_unlock(&s_proc_lock);
    if (!generation) return false;
    int64_t offset = 0;
    while (offset < (int64_t)length) {
        if (pthread_mutex_lock(&s_proc_lock) != 0) return false;
        slot = proc_find((pid_t)pid);
        int64_t written = !slot || slot->closing || slot->generation != generation
            ? -1 : posix_core_rt_process_write_stdin_some(
                pid, data, (int64_t)length, offset, 4096);
        (void)pthread_mutex_unlock(&s_proc_lock);
        if (written < 0) return false;
        if (written == 0) {
            /* No descriptor escapes the lock, including into poll(). */
            struct timespec delay = {0, 1000000};
            (void)nanosleep(&delay, NULL);
        } else offset += written;
    }
    return true;
}

static int64_t posix_core_rt_process_write_stdin_some_slot(
        struct RtProcSlot* slot, const char* data, int64_t data_len,
        int64_t offset, int64_t max_bytes) {
    if (!data || data_len < 0 || offset < 0 ||
        offset > data_len || max_bytes <= 0) {
        return -1;
    }
    if (!slot || slot->closing || slot->stdin_fd < 0 || slot->input_controlled) return -1;
    if (offset == data_len) return 0;
    int64_t remaining = data_len - offset;
    uint64_t request64 = (uint64_t)(
        remaining < max_bytes ? remaining : max_bytes);
    if (request64 > 4096) request64 = 4096;
    size_t request = (size_t)request64;
    return (int64_t)proc_write_some_no_sigpipe(
        slot->stdin_fd, data + offset, request);
}
static int64_t posix_core_rt_process_write_stdin_some(int64_t pid, const char* data,
        int64_t data_len, int64_t offset, int64_t max_bytes) {
    if (pid <= 0) return -1;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    if (slot && slot->stream_ticket) return -1;
    return posix_core_rt_process_write_stdin_some_slot(slot, data, data_len, offset, max_bytes);
}
int64_t rt_process_write_stdin_some(int64_t pid,const char* data,int64_t data_len,int64_t offset,int64_t max_bytes) {
    if (pthread_mutex_lock(&s_proc_lock)!=0) return -1;
    int64_t result=posix_core_rt_process_write_stdin_some(pid,data,data_len,offset,max_bytes);
    (void)pthread_mutex_unlock(&s_proc_lock);return result;
}


/* Group-stream tickets use this registry only; lifecycle remains in the
 * independent cgroup broker. Native-private FD handoff is an owned duplicate. */
static int stream_dup_cloexec_v2(int fd) {
#ifdef F_DUPFD_CLOEXEC
    return fcntl(fd,F_DUPFD_CLOEXEC,6);
#else
    (void)fd;errno=ENOTSUP;return -1;
#endif
}
static struct RtProcSlot* stream_ticket_locked_v2(int64_t generation) {
    if (generation <= 0) return NULL;
    for (int i = 0; i < RT_PROC_MAX; i++)
        if (s_procs[i].pid && s_procs[i].stream_ticket &&
            s_procs[i].generation == (uint64_t)generation) return &s_procs[i];
    return NULL;
}
static int stream_binding_text_v2(const char* root, int64_t root_len,
        const char* identity, int64_t identity_len) {
    if (!root || root_len <= 0 || root_len >= 4096 || root[0] != '/' ||
        memchr(root, 0, (size_t)root_len) || root[root_len] != 0 ||
        !identity || identity_len != 64 || identity[64] != 0) return 0;
    for (int i = 0; i < 64; i++)
        if (!((identity[i] >= '0' && identity[i] <= '9') ||
              (identity[i] >= 'a' && identity[i] <= 'f'))) return 0;
    return 1;
}
static struct RtProcSlot* stream_bound_locked_v2(int64_t generation,
        const char* root, int64_t root_len, const char* identity, int64_t identity_len) {
    if (!stream_binding_text_v2(root, root_len, identity, identity_len)) return NULL;
    struct RtProcSlot* slot = stream_ticket_locked_v2(generation);
    return slot && !slot->closing && slot->stream_phase >= 1 &&
        strcmp(slot->stream_root, root) == 0 && strcmp(slot->stream_identity, identity) == 0
        ? slot : NULL;
}
int64_t rt_process_stream_reserve_v2(void) {
#ifndef __linux__
    return -1;
#else
    /* Establish origin before any export-eligible stream owner exists. A fork
     * child cannot later export its copied parent ticket through gateway IO. */
    if(!simple_local_unix_origin_v1())return -1;
    int input[2] = {-1,-1}, output[2] = {-1,-1};
    if (!proc_pipe_cloexec(input) || !proc_pipe_cloexec(output)) goto failed;
    int flags = fcntl(input[1], F_GETFL);
    if (flags < 0 || fcntl(input[1], F_SETFL, flags | O_NONBLOCK) < 0) goto failed;
    flags = fcntl(output[0], F_GETFL);
    if (flags < 0 || fcntl(output[0], F_SETFL, flags | O_NONBLOCK) < 0) goto failed;
    struct RtProcSlot* slot = proc_alloc(false);
    if (!slot) goto failed;
    /* pid==-1 is private reservation; no consumer can adopt it by PID. */
    if (pthread_mutex_lock(&s_proc_lock) != 0) { proc_free(slot); goto failed; }
    slot->stream_ticket = true; slot->stdin_fd = input[1]; slot->stdout_fd = output[0];
    slot->stream_child_in = input[0]; slot->stream_child_out = output[1];
    int64_t generation = (int64_t)slot->generation;
    pthread_mutex_unlock(&s_proc_lock); return generation;
failed:
    for (int i=0;i<2;i++) { if(input[i]>=0)close(input[i]); if(output[i]>=0)close(output[i]); }
    return -1;
#endif
}
int64_t rt_process_stream_bind_v2(int64_t generation, const char* root, int64_t root_len,
        const char* identity, int64_t identity_len) {
    if (!stream_binding_text_v2(root, root_len, identity, identity_len)) return -1;
    int root_fd = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    struct stat st;
    if (root_fd < 0) return -1;
    if (fstat(root_fd,&st) || !S_ISDIR(st.st_mode) || st.st_uid != geteuid() || (st.st_mode & 0022)) {
        close(root_fd); return -1;
    }
    if (pthread_mutex_lock(&s_proc_lock) != 0) { close(root_fd); return -1; }
    struct RtProcSlot* slot = stream_ticket_locked_v2(generation);
    int64_t result = -2;
    if (slot && !slot->closing && slot->stream_phase == 0) {
        memcpy(slot->stream_root,root,(size_t)root_len+1);
        memcpy(slot->stream_identity,identity,65);
        slot->stream_root_fd=root_fd; slot->stream_phase=1; root_fd=-1; result=0;
    }
    pthread_mutex_unlock(&s_proc_lock); if(root_fd>=0)close(root_fd); return result;
}
int64_t rt_process_stream_abandon_unlaunched_v2(int64_t generation, const char* root,
        int64_t root_len, const char* identity, int64_t identity_len) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = stream_ticket_locked_v2(generation);
    int64_t result = -2;
    if (slot && !slot->closing && slot->stream_phase < 2 &&
        (slot->stream_phase == 0 || stream_bound_locked_v2(generation,root,root_len,identity,identity_len)==slot)) {
        proc_free_locked(slot); result=0;
    }
    pthread_mutex_unlock(&s_proc_lock); return result;
}
/* Native-private bridge: duplicates, never borrowed FDs, leave this lock.
 * The caller owns returned FDs and must close them on every outcome. */
int rt_process_stream_claim_launch_v2(int64_t generation,const char* root,int64_t root_len,
        const char* identity,int64_t identity_len,int* input,int* output,int* root_fd) {
    if (!input || !output || !root_fd) return EINVAL;
    *input=-1; *output=-1; *root_fd=-1;
    if(pthread_mutex_lock(&s_proc_lock)!=0)return EIO;
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    int error=ESTALE;
    if(slot&&slot->stream_phase==1) {
        *input=stream_dup_cloexec_v2(slot->stream_child_in);
        *output=stream_dup_cloexec_v2(slot->stream_child_out);
        *root_fd=stream_dup_cloexec_v2(slot->stream_root_fd);
        if(*input>=0&&*output>=0&&*root_fd>=0){slot->stream_phase=2;error=0;}
        else {error=errno?errno:EIO;if(*input>=0)close(*input);if(*output>=0)close(*output);
            if(*root_fd>=0)close(*root_fd);
            *input=*output=*root_fd=-1;
        }
    }
    pthread_mutex_unlock(&s_proc_lock);return error;
}
/* Only the launcher calls this when fork itself failed: no helper exists. */
int rt_process_stream_launch_not_started_v2(int64_t generation,const char* root,int64_t root_len,
        const char* identity,int64_t identity_len) {
    if(pthread_mutex_lock(&s_proc_lock)!=0)return EIO;
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    int error=ESTALE;
    if(slot&&slot->stream_phase==2&&slot->pid==-1){slot->stream_phase=1;error=0;}
    pthread_mutex_unlock(&s_proc_lock);return error;
}
int rt_process_stream_publish_broker_v2(int64_t generation,const char* root,int64_t root_len,
        const char* identity,int64_t identity_len,int64_t broker_pid) {
    if(broker_pid<=0||broker_pid>INT_MAX)return EINVAL;
    if(pthread_mutex_lock(&s_proc_lock)!=0)return EIO;
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    int error=ESTALE;
    if(slot&&slot->stream_phase==2) {
        slot->pid=(pid_t)broker_pid;slot->stream_phase=3;
        close(slot->stream_child_in);close(slot->stream_child_out);
        slot->stream_child_in=slot->stream_child_out=-1;error=0;
    }
    pthread_mutex_unlock(&s_proc_lock);return error;
}
int64_t rt_process_stream_pid_v2(int64_t generation,const char* root,int64_t root_len,
        const char* identity,int64_t identity_len) {
    if(pthread_mutex_lock(&s_proc_lock)!=0)return -1;
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    int64_t result=slot&&slot->stream_phase==3?slot->pid:-2;
    pthread_mutex_unlock(&s_proc_lock);return result;
}
int64_t rt_process_stream_retire_v2(int64_t generation,const char* root,int64_t root_len,
        const char* identity,int64_t identity_len,const char* proof,int64_t proof_len) {
    if(!proof||proof_len<=0||proof_len>4096||memchr(proof,0,(size_t)proof_len))return -1;
    if(pthread_mutex_lock(&s_proc_lock)!=0)return -1;
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    int64_t result=-2;
    if(slot) {
        const char* marker="SIMPLE-GROUP-STREAM-UNLAUNCHED-2\n";
        const char* file=proof_len>=(int64_t)strlen(marker)&&memcmp(proof,marker,strlen(marker))==0
            ?"broker.stream.unlaunched.sdn":"broker.tree.sdn";
        int fd=openat(slot->stream_root_fd,file,O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
        struct stat st;char bytes[4097];ssize_t count=-1;
        if(fd>=0&&fstat(fd,&st)==0&&S_ISREG(st.st_mode)&&st.st_uid==geteuid()&&
           !(st.st_mode&0022)&&st.st_size==proof_len) {
            count=read(fd,bytes,sizeof(bytes));
            if(count==proof_len&&memcmp(bytes,proof,(size_t)proof_len)==0){proc_free_locked(slot);result=0;}
            else result=-1;
        } else result=-1;
        if(fd>=0)close(fd);
    }
    pthread_mutex_unlock(&s_proc_lock);return result;
}

/*
 * Non-blocking read from the process's stdout.
 * Returns available data (may be partial), or "" if nothing ready.
 * The returned pointer is valid until the next call.
 */
static const char* posix_core_rt_process_read_stdout_slot_count(struct RtProcSlot* slot,size_t* byte_count) {
    s_read_buf[0]=0;
    if(byte_count)*byte_count=0;
    if(slot&&!slot->closing&&slot->stdout_fd>=0&&slot->stdout_state==0) {
        slot->stdout_started=true;
        uint8_t raw[PIPED_RAW_CAP];ssize_t count=read(slot->stdout_fd,raw,sizeof(raw));int eof=count==0;
        if(count<0) {
            if(errno!=EAGAIN&&errno!=EWOULDBLOCK&&errno!=EINTR)slot->stdout_state=-1;
            count=0;
        }
        size_t written=0;
        if(!piped_utf8_frame(&slot->stdout_tail,raw,(size_t)count,eof,(uint8_t*)s_read_buf,PIPED_TEXT_CAP,&written))slot->stdout_state=-1;
        else {s_read_buf[written]=0;if(byte_count)*byte_count=written;if(eof&&slot->stdout_tail.len==0)slot->stdout_state=1;}
    }
    return s_read_buf;
}
static const char* posix_core_rt_process_read_stdout_slot(struct RtProcSlot* slot) {
    return posix_core_rt_process_read_stdout_slot_count(slot,NULL);
}
static const char* posix_core_rt_process_read_stdout(int64_t pid) {
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    if (slot && slot->stream_ticket) { s_read_buf[0] = 0; return s_read_buf; }
    return posix_core_rt_process_read_stdout_slot(slot);
}

const char* rt_process_read_stdout(int64_t pid) {
    s_read_buf[0] = 0;
    if (pid <= 0 || pthread_mutex_lock(&s_proc_lock) != 0) return s_read_buf;
    posix_core_rt_process_read_stdout(pid);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return s_read_buf;
}
const char* rt_process_read_stdout_ref_v1(int64_t pid, int64_t generation) {
    s_read_buf[0] = 0;
    if (pthread_mutex_lock(&s_proc_lock) != 0) return s_read_buf;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    if (slot && !slot->closing) posix_core_rt_process_read_stdout_slot(slot);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return s_read_buf;
}
int64_t rt_process_validate_piped_ref_v1(int64_t pid, int64_t generation) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : 0;
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}
int64_t rt_process_stdout_state_ref_v1(int64_t pid, int64_t generation) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : slot->stdout_state;
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}
int64_t rt_process_write_stdin_some_ref_v1(int64_t pid, int64_t generation,
        const char* data, int64_t data_len, int64_t offset, int64_t max_bytes) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 :
        posix_core_rt_process_write_stdin_some_slot(slot, data, data_len, offset, max_bytes);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

static struct RtProcSlot* stream_action_locked_v2(int64_t pid,int64_t generation,
        const char* root,int64_t root_len,const char* identity,int64_t identity_len) {
    struct RtProcSlot* slot=stream_bound_locked_v2(generation,root,root_len,identity,identity_len);
    return slot&&slot->stream_phase==3&&slot->pid==pid?slot:NULL;
}
const char* rt_process_read_stdout_owned_v2(int64_t pid,int64_t generation,const char* root,
        int64_t root_len,const char* identity,int64_t identity_len) {
    s_read_buf[0]=0;if(pthread_mutex_lock(&s_proc_lock)!=0)return s_read_buf;
    struct RtProcSlot* slot=stream_action_locked_v2(pid,generation,root,root_len,identity,identity_len);
    if(slot)posix_core_rt_process_read_stdout_slot(slot);
    pthread_mutex_unlock(&s_proc_lock);return s_read_buf;
}
int64_t rt_process_stdout_state_owned_v2(int64_t pid,int64_t generation,const char* root,
        int64_t root_len,const char* identity,int64_t identity_len) {
    if(pthread_mutex_lock(&s_proc_lock)!=0)return -1;
    struct RtProcSlot* slot=stream_action_locked_v2(pid,generation,root,root_len,identity,identity_len);
    int64_t result=slot?slot->stdout_state:-2;pthread_mutex_unlock(&s_proc_lock);return result;
}
int64_t rt_process_validate_piped_owned_v2(int64_t pid,int64_t generation,const char* root,
        int64_t root_len,const char* identity,int64_t identity_len) {
    if(pthread_mutex_lock(&s_proc_lock)!=0)return -1;
    struct RtProcSlot* slot=stream_action_locked_v2(pid,generation,root,root_len,identity,identity_len);
    int64_t result=slot?0:-2;pthread_mutex_unlock(&s_proc_lock);return result;
}
int64_t rt_process_write_stdin_some_owned_v2(int64_t pid,int64_t generation,const char* root,
        int64_t root_len,const char* identity,int64_t identity_len,const char* data,
        int64_t data_len,int64_t offset,int64_t max_bytes) {
#if defined(__linux__)
    if(!simple_local_unix_origin_v1())return -10;
#endif
    if(pthread_mutex_lock(&s_proc_lock)!=0)return -1;
    struct RtProcSlot* slot=stream_action_locked_v2(pid,generation,root,root_len,identity,identity_len);
    int64_t result=slot?posix_core_rt_process_write_stdin_some_slot(slot,data,data_len,offset,max_bytes):-2;
    pthread_mutex_unlock(&s_proc_lock);return result;
}

bool rt_process_is_alive(int64_t pid) {
    if (pid <= 0) return false;
    uint64_t generation = 0;
    for (;;) {
        if (pthread_mutex_lock(&s_proc_lock) != 0) return false;
        struct RtProcSlot* slot = proc_find((pid_t)pid);
        if (!slot || slot->closing || slot->stream_ticket || slot->leader_reaped ||
            (generation && slot->generation != generation)) {
            (void)pthread_mutex_unlock(&s_proc_lock);
            return false;
        }
        generation = slot->generation;
        int status = 0;
        pid_t result = waitpid(slot->pid, &status, WNOHANG);
        int wait_error = result < 0 ? errno : 0;
        bool alive = result == 0;
        if (result == slot->pid || (result < 0 && wait_error == ECHILD)) {
            slot->leader_reaped = true;
            slot->leader_status_valid = result == slot->pid;
            slot->leader_status = status;
            slot->tree_stopped = proc_signal_tree(slot->pid, SIGKILL, true);
        }
        (void)pthread_mutex_unlock(&s_proc_lock);
        if (result < 0 && wait_error == EINTR) {
            /* Do not invent alive/dead from EINTR or monopolize the registry. */
            struct timespec delay = {0, 1000000};
            (void)nanosleep(&delay, NULL);
            continue;
        }
        return alive;
    }
}

/* Registry generation is not a kernel child incarnation. Other canonical
 * reapers can retire the leader without updating this slot. Do not wait/reap
 * or signal a potentially reused PID from a Ref liveness query. */
int64_t rt_process_is_piped_alive_ref_v1(int64_t pid, int64_t generation) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : -3;
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

void simple_piped_owner_observe_v1(int64_t pid, int64_t collect_exit,
        struct SimplePipedObservationV1* out, int64_t out_size) {
    if (!out || out_size != (int64_t)sizeof(*out)) return;
    *out = (struct SimplePipedObservationV1){1, EINVAL, -1, -1, 0, 0};
    if (pid <= 0 || (int64_t)(pid_t)pid != pid || (collect_exit != 0 && collect_exit != 1)) return;
    int lock_error = pthread_mutex_lock(&s_proc_lock);
    if (lock_error != 0) { out->owner_error = lock_error; return; }
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    if (slot && !slot->closing && !slot->stream_ticket) {
        out->owner_error = 0;
        out->stdout_state = slot->stdout_state;
        out->exit_kind = 0;
        if (slot->stdout_state < 0) out->exit_error = EIO;
        else if (collect_exit && slot->stdout_state == 1) {
            if (!slot->leader_reaped) {
                int status = 0;
                pid_t waited = waitpid(slot->pid, &status, WNOHANG);
                if (waited == slot->pid) {
                    slot->leader_reaped = true;
                    slot->leader_status_valid = true;
                    slot->leader_status = status;
                } else if (waited < 0 && errno != EINTR) {
                    out->exit_kind = -1; out->exit_error = errno;
                }
            }
            if (slot->leader_reaped && slot->leader_status_valid) {
                int status = slot->leader_status;
                if (WIFEXITED(status)) { out->exit_kind = 1; out->exit_value = WEXITSTATUS(status); }
                else if (WIFSIGNALED(status)) { out->exit_kind = 2; out->exit_value = WTERMSIG(status); }
                else { out->exit_kind = -1; out->exit_error = EIO; }
            } else if (slot->leader_reaped) {
                out->exit_kind = -1; out->exit_error = ECHILD;
            }
        }
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
}

/* Split-stderr / byte-safe owner hooks; see the Windows twins above for the
 * contract. Every parent endpoint is O_NONBLOCK, so each hook is one bounded
 * syscall under the existing registry lock and never parks. */
int64_t simple_piped_owner_spawn_split_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    if (!piped_ref_spawn_input_valid_v1(cmd, cmd_len, args)) return -1;
    int64_t count = args ? rt_array_len(args) : 0;
    char* argv[PIPED_REF_MAX_ARGS_V1 + 2];
    argv[0] = (char*)cmd;
    for (int64_t i = 0; i < count; i++) argv[i+1] = (char*)rt_string_data(rt_array_get(args, i));
    argv[count+1] = NULL;
    return proc_spawn_piped_argv_owned_v1(cmd, argv, false, -1, NULL, NULL, true);
}

/* Caller holds s_proc_lock. */
static int64_t posix_piped_read_raw_slot(struct RtProcSlot* slot, int64_t stream,
        uint8_t* out, int64_t cap) {
    if (!slot || slot->closing || slot->stream_ticket) return -1;
    int fd = stream == 2 ? slot->stderr_fd : slot->stdout_fd;
    int* state = stream == 2 ? &slot->stderr_state : &slot->stdout_state;
    if (fd < 0) return -1;
    if (stream == 1) slot->stdout_started = true;
    int64_t count = piped_tail_take(stream == 2 ? &slot->stderr_tail : &slot->stdout_tail, out, cap);
    if (*state != 0 || count == cap) return count;
    ssize_t got = read(fd, out + count, (size_t)(cap - count));
    if (got == 0) *state = 1;
    else if (got < 0) {
        if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) *state = -1;
        got = 0;
    }
    return count + (int64_t)got;
}

int64_t simple_piped_owner_read_v1(int64_t pid, int64_t stream, uint8_t* out, int64_t cap) {
    if (pid <= 0 || (int64_t)(pid_t)pid != pid || (stream != 1 && stream != 2) ||
        !out || cap <= 0 || pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    int64_t count = posix_piped_read_raw_slot(proc_find((pid_t)pid), stream, out, cap);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return count;
}

int64_t simple_piped_owner_stream_state_v1(int64_t pid, int64_t stream) {
    if (pid <= 0 || (int64_t)(pid_t)pid != pid || (stream != 1 && stream != 2) ||
        pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    int64_t state = -1;
    if (slot && !slot->closing && !slot->stream_ticket) {
        if (stream == 1) state = slot->stdout_tail.len && slot->stdout_state == 1 ? 0 : slot->stdout_state;
        else if (slot->stderr_fd < 0) state = -2;
        else state = slot->stderr_tail.len && slot->stderr_state == 1 ? 0 : slot->stderr_state;
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    return state;
}

static _Thread_local char s_err_read_buf[PIPED_TEXT_CAP+1];
const char* simple_piped_owner_read_stderr_text_v1(int64_t pid) {
    s_err_read_buf[0] = 0;
    if (pid <= 0 || (int64_t)(pid_t)pid != pid || pthread_mutex_lock(&s_proc_lock) != 0)
        return s_err_read_buf;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    if (slot && !slot->closing && !slot->stream_ticket && slot->stderr_fd >= 0 &&
        slot->stderr_state == 0) {
        uint8_t raw[PIPED_RAW_CAP];
        ssize_t count = read(slot->stderr_fd, raw, sizeof(raw));
        int eof = count == 0;
        if (count < 0) {
            if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) slot->stderr_state = -1;
            count = 0;
        }
        size_t written = 0;
        if (slot->stderr_state == 0 && !piped_utf8_frame(&slot->stderr_tail, raw, (size_t)count, eof,
                (uint8_t*)s_err_read_buf, PIPED_TEXT_CAP, &written)) {
            slot->stderr_state = -1; written = 0;
        }
        s_err_read_buf[written] = 0;
        if (eof && slot->stderr_state == 0 && slot->stderr_tail.len == 0) slot->stderr_state = 1;
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    return s_err_read_buf;
}

int64_t simple_piped_owner_write_v1(int64_t pid, const uint8_t* data, int64_t data_len,
        int64_t offset, int64_t max_bytes) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    int64_t result = posix_core_rt_process_write_stdin_some(
        pid, (const char*)data, data_len, offset, max_bytes);
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

int64_t simple_piped_owner_close_stdin_v1(int64_t pid) {
    if (pid <= 0 || (int64_t)(pid_t)pid != pid ||
        pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    int64_t result = -1;
    if (slot && !slot->closing && !slot->stream_ticket && !slot->input_controlled) {
        if (slot->stdin_fd >= 0) {
            int fd = slot->stdin_fd;
            slot->stdin_fd = -1;
            result = close(fd) == 0 ? 0 : -1;
        } else {
            result = 0;
        }
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

#if !defined(SIMPLE_RUNTIME_RUST_PIPED_OBSERVER_V1)
SplArray* rt_process_piped_exit_status_value(int64_t pid) {
    if (pid <= 0) return piped_exit_status_receipt(-1, 0, EINVAL);
    int lock_error = pthread_mutex_lock(&s_proc_lock);
    if (lock_error != 0) return piped_exit_status_receipt(-1, 0, lock_error);
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    int64_t state = -1, code = 0, error = EINVAL;
    if (slot && !slot->closing && !slot->stream_ticket) {
        if (slot->stdout_state < 0) error = EIO;
        else if (slot->stdout_state != 1) { state = 0; error = 0; }
        else {
            if (!slot->leader_reaped) {
                int status = 0;
                pid_t waited = waitpid(slot->pid, &status, WNOHANG);
                if (waited == slot->pid) {
                    slot->leader_reaped = true;
                    slot->leader_status_valid = true;
                    slot->leader_status = status;
                } else if (waited == 0 || (waited < 0 && errno == EINTR)) {
                    state = 0; error = 0;
                } else {
                    /* ECHILD without a cached status is failure, never exit0. */
                    error = errno;
                }
            }
            if (slot->leader_reaped && slot->leader_status_valid) {
                int status = slot->leader_status;
                if (WIFEXITED(status)) { state = 1; code = WEXITSTATUS(status); error = 0; }
                else if (WIFSIGNALED(status)) { state = 1; code = 128 + WTERMSIG(status); error = 0; }
                else error = EIO;
            } else if (slot->leader_reaped) error = ECHILD;
        }
    }
    (void)pthread_mutex_unlock(&s_proc_lock);
    return piped_exit_status_receipt(state, code, error);
}

int64_t rt_process_stdout_state(int64_t pid) {
    if (pid <= 0 || pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    int64_t state = slot && !slot->closing && !slot->stream_ticket ? slot->stdout_state : -1;
    (void)pthread_mutex_unlock(&s_proc_lock); return state;
}
#endif /* C exports selected unless a bound Rust observer object is linked. */

/* Exclusive closing owner; no global mutex is held during waits/signals.
 * Other operations reject closing slots, and allocation cannot reuse them. */
static bool posix_core_rt_process_close_piped(struct RtProcSlot* slot) {
    if (slot->leader_reaped) {
        if (!slot->tree_stopped)
            slot->tree_stopped = proc_signal_tree(slot->pid, SIGKILL, true);
        return slot->tree_stopped;
    }

    if (slot->stdin_fd >= 0) {
        close(slot->stdin_fd);
        slot->stdin_fd = -1;
    }
    if (!proc_signal_tree(slot->pid, SIGTERM, false)) return false;

    int status = 0;
    bool leader_reaped = false;
    for (int waited_ms = 0; waited_ms < 100; waited_ms++) {
        pid_t result = waitpid(slot->pid, &status, WNOHANG);
        if (result == slot->pid || (result < 0 && errno == ECHILD)) {
            slot->leader_reaped = leader_reaped = true;
            slot->leader_status_valid = result == slot->pid;
            slot->leader_status = status;
            break;
        }
        if (result < 0 && errno != EINTR) return false;
        usleep(1000);
    }

    slot->tree_stopped = proc_signal_tree(slot->pid, SIGKILL, leader_reaped);
    if (!slot->tree_stopped) return false;
    if (!leader_reaped) {
        for (int waited_ms = 0; waited_ms < 5000; waited_ms++) {
            pid_t result = waitpid(slot->pid, &status, WNOHANG);
            if (result == slot->pid || (result < 0 && errno == ECHILD)) {
                slot->leader_reaped = leader_reaped = true;
                slot->leader_status_valid = result == slot->pid;
                slot->leader_status = status;
                break;
            }
            if (result < 0 && errno != EINTR) return false;
            usleep(1000);
        }
    }
    if (!leader_reaped) return false;
    return true;
}
bool rt_process_close_piped(int64_t pid) {
    if (pid <= 0 || pthread_mutex_lock(&s_proc_lock) != 0) return false;
    struct RtProcSlot* slot = proc_find((pid_t)pid);
    if (!slot || slot->closing || slot->stream_ticket) {
        (void)pthread_mutex_unlock(&s_proc_lock);
        return false;
    }
    slot->closing = true;
    (void)pthread_mutex_unlock(&s_proc_lock);
    bool result = posix_core_rt_process_close_piped(slot);
    /* A valid statically initialized mutex cannot fail here absent corruption. */
    if (pthread_mutex_lock(&s_proc_lock) != 0) return false;
    if (result) proc_free_locked(slot);
    else slot->closing = false; /* preserve descriptors/reaped state for retry */
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

/* Without an exact kernel group owner, a PID/PGID must not be signalled by
 * a generation reference. Even a live registry match is not group authority.
 * Retain all descriptors and slot metadata for draining/explicit future owner
 * integration; bounded capacity is RT_PROC_MAX, never report invented cleanup. */
int64_t rt_process_close_piped_ref_v1(int64_t pid, int64_t generation) {
    if (pthread_mutex_lock(&s_proc_lock) != 0) return -1;
    struct RtProcSlot* slot = proc_ref_v1(pid, generation);
    int64_t result = !slot || slot->closing ? -2 : -3;
    (void)pthread_mutex_unlock(&s_proc_lock);
    return result;
}

const char* rt_browser_renderer_read_stdin_some(int64_t max_bytes) {
    s_browser_renderer_stdin_buf[0] = '\0';
    if (max_bytes <= 0) return s_browser_renderer_stdin_buf;
    size_t request = max_bytes < RT_PROC_READ_BUF
        ? (size_t)max_bytes : RT_PROC_READ_BUF - 1;
    ssize_t read_count;
    do {
        read_count = read(
            STDIN_FILENO, s_browser_renderer_stdin_buf, request);
    } while (read_count < 0 && errno == EINTR);
    if (read_count <= 0) return s_browser_renderer_stdin_buf;
    s_browser_renderer_stdin_buf[read_count] = '\0';
    return s_browser_renderer_stdin_buf;
}

static int64_t posix_write_some(int fd, const char* data, int64_t data_len,
        int64_t offset, int64_t max_bytes) {
    if (!data || data_len < 0 || offset < 0 || offset > data_len ||
        max_bytes <= 0) return -1;
    if (offset == data_len) return 0;
    int64_t remaining = data_len - offset;
    if (max_bytes > 1048576) max_bytes = 1048576;
    size_t request = (size_t)(
        remaining < max_bytes ? remaining : max_bytes);
    ssize_t written;
    do {
        written = write(fd, data + offset, request);
    } while (written < 0 && errno == EINTR);
    return written < 0 ? -1 : (int64_t)written;
}

int64_t rt_browser_renderer_write_stdout_some(
        const char* data, int64_t data_len, int64_t offset,
        int64_t max_bytes) {
    return posix_write_some(STDOUT_FILENO, data, data_len, offset, max_bytes);
}

int64_t rt_browser_renderer_write_protocol_some(
        const char* data, int64_t data_len, int64_t offset,
        int64_t max_bytes) {
#if !defined(__linux__) && !defined(__APPLE__)
    (void)data;
    (void)data_len;
    (void)offset;
    (void)max_bytes;
    return -1;
#else
    return posix_write_some(STDIN_FILENO, data, data_len, offset, max_bytes);
#endif
}

#ifdef __linux__

#if defined(__x86_64__)
#define BROWSER_RENDERER_AUDIT_ARCH AUDIT_ARCH_X86_64
#elif defined(__aarch64__)
#define BROWSER_RENDERER_AUDIT_ARCH AUDIT_ARCH_AARCH64
#elif defined(__riscv) && __riscv_xlen == 64
#define BROWSER_RENDERER_AUDIT_ARCH AUDIT_ARCH_RISCV64
#elif defined(__i386__)
#define BROWSER_RENDERER_AUDIT_ARCH AUDIT_ARCH_I386
#elif defined(__arm__)
#define BROWSER_RENDERER_AUDIT_ARCH AUDIT_ARCH_ARM
#endif

#define BROWSER_RENDERER_DENY_SYSCALL(number) \
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (number), 0, 1), \
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA))

/* Allow-list entry: fall through to the next check unless the syscall
   number matches, in which case allow it. Anything that matches no entry
   reaches the filter's final default, SECCOMP_RET_KILL_PROCESS. */
#define BROWSER_RENDERER_ALLOW_SYSCALL(number) \
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (number), 0, 1), \
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)

static bool browser_renderer_set_limit(
        int resource, rlim_t current, rlim_t maximum) {
    struct rlimit limit = {current, maximum};
    return setrlimit(resource, &limit) == 0;
}

static bool browser_renderer_apply_landlock(void) {
#if !defined(SYS_landlock_create_ruleset) || \
    !defined(SYS_landlock_restrict_self)
    return false;
#else
    int abi = (int)syscall(
        SYS_landlock_create_ruleset, NULL, 0,
        LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 1) return false;
    __u64 access =
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM;
#ifdef LANDLOCK_ACCESS_FS_REFER
    if (abi >= 2) access |= LANDLOCK_ACCESS_FS_REFER;
#endif
#ifdef LANDLOCK_ACCESS_FS_TRUNCATE
    if (abi >= 3) access |= LANDLOCK_ACCESS_FS_TRUNCATE;
#endif
#ifdef LANDLOCK_ACCESS_FS_IOCTL_DEV
    if (abi >= 5) access |= LANDLOCK_ACCESS_FS_IOCTL_DEV;
#endif
    struct landlock_ruleset_attr ruleset = {
        .handled_access_fs = access
    };
    int ruleset_fd = (int)syscall(
        SYS_landlock_create_ruleset, &ruleset, sizeof(ruleset), 0);
    if (ruleset_fd < 0) return false;
    bool restricted =
        syscall(SYS_landlock_restrict_self, ruleset_fd, 0) == 0;
    close(ruleset_fd);
    return restricted;
#endif
}

static bool s_browser_renderer_preinit_active;

static bool browser_renderer_apply_startup_seccomp(void) {
#if !defined(BROWSER_RENDERER_AUDIT_ARCH) || !defined(SYS_seccomp)
    return false;
#else
    struct sock_filter filter[] = {
        BPF_STMT(
            BPF_LD | BPF_W | BPF_ABS,
            (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(
            BPF_JMP | BPF_JEQ | BPF_K,
            BROWSER_RENDERER_AUDIT_ARCH, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(
            BPF_LD | BPF_W | BPF_ABS,
            (uint32_t)offsetof(struct seccomp_data, nr)),
#if defined(__x86_64__)
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, 0x40000000U, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
#endif
#ifdef __NR_socket
        BROWSER_RENDERER_DENY_SYSCALL(__NR_socket),
#endif
#ifdef __NR_socketpair
        BROWSER_RENDERER_DENY_SYSCALL(__NR_socketpair),
#endif
#ifdef __NR_socketcall
        BROWSER_RENDERER_DENY_SYSCALL(__NR_socketcall),
#endif
#ifdef __NR_fork
        BROWSER_RENDERER_DENY_SYSCALL(__NR_fork),
#endif
#ifdef __NR_vfork
        BROWSER_RENDERER_DENY_SYSCALL(__NR_vfork),
#endif
#ifdef __NR_clone
        BROWSER_RENDERER_DENY_SYSCALL(__NR_clone),
#endif
#ifdef __NR_clone3
        BROWSER_RENDERER_DENY_SYSCALL(__NR_clone3),
#endif
#ifdef __NR_execve
        BROWSER_RENDERER_DENY_SYSCALL(__NR_execve),
#endif
#ifdef __NR_execveat
        BROWSER_RENDERER_DENY_SYSCALL(__NR_execveat),
#endif
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)
    };
    struct sock_fprog program = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter
    };
    return syscall(
        SYS_seccomp, SECCOMP_SET_MODE_FILTER,
        SECCOMP_FILTER_FLAG_TSYNC, &program) == 0;
#endif
}

/* Namespace flags are spelled out rather than pulled from <sched.h>, which
   would need _GNU_SOURCE for unshare(); the syscall is issued through
   syscall(SYS_unshare, ...) exactly like the landlock/seccomp calls above. */
#ifndef CLONE_NEWIPC
#define CLONE_NEWIPC 0x08000000
#endif
#ifndef CLONE_NEWUSER
#define CLONE_NEWUSER 0x10000000
#endif
#ifndef CLONE_NEWNET
#define CLONE_NEWNET 0x40000000
#endif

static bool browser_renderer_write_proc(const char* path, const char* data) {
    int fd = open(path, O_WRONLY | O_CLOEXEC);
    if (fd < 0) return false;
    size_t len = strlen(data);
    ssize_t written = write(fd, data, len);
    int saved = errno;
    close(fd);
    errno = saved;
    return written == (ssize_t)len;
}

static bool browser_renderer_sysctl_enabled(const char* path) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    char value[8] = {0};
    ssize_t count = read(fd, value, sizeof(value) - 1);
    close(fd);
    if (count <= 0) return false;
    for (ssize_t i = 0; i < count; i++) {
        if (value[i] == ' ' || value[i] == '\t' ||
            value[i] == '\r' || value[i] == '\n') {
            continue;
        }
        return value[i] == '1';
    }
    return false;
}

/* Unshare the user, network and IPC namespaces and drop to an unprivileged
   identity inside the new user namespace.

   This MUST run before browser_renderer_apply_landlock(). The landlock ruleset
   below declares handled_access_fs with NO allow rules, which denies
   LANDLOCK_ACCESS_FS_WRITE_FILE process-wide — so /proc/self/uid_map becomes
   unwritable the moment landlock is applied, and the uid/gid drop would be
   impossible afterwards. It must equally run before the seccomp filters, whose
   allow-list contains neither unshare nor openat.

   The network namespace is the load-bearing part: it removes the renderer's
   route to the network outright, instead of relying on every socket-creating
   syscall staying denied. seccomp already kills socket(), so the two are
   defence in depth, not duplicates — a future kernel syscall that reaches the
   network would defeat the filter but not an empty netns.

   PID namespace is deliberately NOT unshared: CLONE_NEWPID only takes effect
   for children created after the unshare, so it would change nothing for a
   worker that never forks (and the jail sets RLIMIT_NPROC=0 precisely so it
   cannot). Claiming it here would be theatre. */
#ifdef BROWSER_RENDERER_NAMESPACE_SELFCHECK
static bool s_browser_renderer_force_partial_namespace_failure_for_test;
#endif

static int browser_renderer_enter_namespaces(void) {
#if !defined(SYS_unshare)
    return 0;
#else
    uid_t uid = getuid();
    gid_t gid = getgid();
    uid_t euid = geteuid();
    gid_t egid = getegid();

    /* A one-entry mapping cannot preserve distinct real/effective identities.
       Refuse before unshare rather than silently turning either effective ID
       into the overflow identity. */
    if (uid != euid || gid != egid) return 0;

    /* Ubuntu's AppArmor restriction can allow CLONE_NEWUSER while denying the
       mapping/setup operations that must follow it.  Once unshare succeeds it
       cannot be rolled back, so reject that known policy before mutating the
       process.  Root is not subject to the unprivileged-userns restriction. */
    if (uid != 0 &&
#ifdef BROWSER_RENDERER_NAMESPACE_SELFCHECK
        !s_browser_renderer_force_partial_namespace_failure_for_test &&
#endif
        browser_renderer_sysctl_enabled(
            "/proc/sys/kernel/apparmor_restrict_unprivileged_userns")) {
        return 0;
    }

    /* The user namespace must come first and alone: it is what grants the
       privilege needed to unshare the remaining namespaces unprivileged. */
    if (syscall(SYS_unshare, CLONE_NEWUSER) != 0) {
#ifdef BROWSER_RENDERER_NAMESPACE_SELFCHECK
        if (s_browser_renderer_force_partial_namespace_failure_for_test) {
            return -1;
        }
#endif
        return 0;
    }
#ifdef BROWSER_RENDERER_NAMESPACE_SELFCHECK
    if (s_browser_renderer_force_partial_namespace_failure_for_test) return -1;
#endif

    /* setgroups must be denied BEFORE gid_map is writable, otherwise the
       kernel rejects the gid mapping for an unprivileged writer.  Failures
       from here are fatal: the process is already in an irreversible user
       namespace and must never continue with an overflow identity. */
    if (!browser_renderer_write_proc("/proc/self/setgroups", "deny\n")) {
        return -1;
    }

    char map[64];
    int n = snprintf(map, sizeof map, "%u %u 1\n", (unsigned)gid, (unsigned)gid);
    if (n <= 0 || (size_t)n >= sizeof map) return -1;
    if (!browser_renderer_write_proc("/proc/self/gid_map", map)) return -1;

    n = snprintf(map, sizeof map, "%u %u 1\n", (unsigned)uid, (unsigned)uid);
    if (n <= 0 || (size_t)n >= sizeof map) return -1;
    if (!browser_renderer_write_proc("/proc/self/uid_map", map)) return -1;

    /* Now unprivileged inside the new user namespace: take the rest. */
    if (syscall(SYS_unshare, CLONE_NEWNET | CLONE_NEWIPC) != 0) return -1;

    return 1;
#endif
}

static bool s_browser_renderer_namespaces_active = false;

/* Posture accessor. The namespace layer is REPORTED, never silently assumed:
   a caller or gate that wants to know whether this renderer actually lost its
   route to the network must read this rather than infer it from a successful
   sandbox_enter(). */
bool rt_browser_renderer_namespaces_active(void) {
    return s_browser_renderer_namespaces_active;
}

/* Public runtime.h compatibility accessor.  The sandbox-facing name is kept
 * stable for native callers; its value is the measured namespace posture,
 * never an inferred result from successful stage-two entry. */
bool rt_browser_renderer_sandbox_netns_active(void) {
    return rt_browser_renderer_namespaces_active();
}

typedef void (*BrowserRendererPreinitFn)(int, char**, char**);

static void browser_renderer_preinit(int argc, char** argv, char** envp) {
    static const char marker[] = "simple-browser-renderer";
    if (s_browser_renderer_preinit_active) {
        /* Idempotent: lanes that keep .preinit_array run this from the
           constructor before main, and the generated entry main also calls
           rt_browser_renderer_preinit_enter() for the same marker. The
           second call must be a no-op -- re-entering namespaces/Landlock/
           seccomp would _exit(126) on an already-jailed worker. */
        return;
    }
    if (argc <= 0 || !argv || !argv[0] || strcmp(argv[0], marker) != 0) {
        return;
    }
    if (!envp || envp[0] != NULL ||
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
        _exit(126);
    }

    /* Order is load-bearing: namespaces (needs openat + a writable /proc)
       before landlock (declares handled_access_fs with no allow rules, so all
       writes die) before seccomp (allow-list contains neither unshare nor
       openat).

       Namespace unavailability detected before CLONE_NEWUSER is recorded, not
       fatal. Ubuntu 24.04's AppArmor restriction is checked before that
       irreversible mutation, preserving a working seccomp+landlock jail. A
       failure after CLONE_NEWUSER is fatal because continuing could strand
       the worker under an overflow identity. The honest posture is: enter the
       strongest intact jail available and publish which layers were obtained
       via rt_browser_renderer_namespaces_active(). */
    int namespace_state = browser_renderer_enter_namespaces();
    if (namespace_state < 0) _exit(126);
    s_browser_renderer_namespaces_active = namespace_state > 0;

    if (!browser_renderer_apply_landlock() ||
        !browser_renderer_apply_startup_seccomp()) {
        _exit(126);
    }
    s_browser_renderer_preinit_active = true;
}

/* The Stage4 archive-core contract forbids constructor/destructor sections
 * (native_project/tools.rs forbidden_archive_sections; `.preinit_array` is
 * one), so the automatic registration is compiled out of the core-C
 * standalone archive. That lane is fail-closed, not silently unjailed:
 * rt_browser_renderer_sandbox_enter() refuses unless
 * s_browser_renderer_preinit_active was set here, so a core-C-built renderer
 * worker exits instead of running without its jail. The explicit startup
 * entry rt_browser_renderer_preinit_enter() below is the documented way out:
 * the generated native entry main (compile_entry_point_c) calls it before
 * runtime init, so the worker enters the same jail without a constructor.
 * Original gap: doc/08_tracking/bug/
 * core_c_lane_cannot_host_browser_renderer_preinit_2026-08-22.md. */
#if !defined(SIMPLE_CORE_C_STANDALONE)
__attribute__((section(".preinit_array"), used))
static BrowserRendererPreinitFn const browser_renderer_preinit_entry =
    browser_renderer_preinit;
#else
/* Constructorless lanes enter the jail through rt_browser_renderer_preinit_enter
   instead; this alias only keeps the function-typedef referenced so
   -Wunused-function stays clean for the selfchecks that call it directly. */
static BrowserRendererPreinitFn const browser_renderer_preinit_entry_unregistered
    __attribute__((used)) = browser_renderer_preinit;
#endif

bool rt_browser_renderer_preinit_active_for_test(void) {
    return s_browser_renderer_preinit_active;
}

/* Explicit startup entry for lanes where the .preinit_array registration is
 * compiled out (core-C standalone archive; the Stage4 capsule forbids
 * constructor sections). The generated native entry main calls this before
 * runtime init, forwarding argc/argv/envp, so a core-C-built renderer worker
 * enters the same jail the constructor would have entered. browser_renderer_preinit
 * refuses any argv[0] that is not the worker marker and is idempotent once
 * the jail is up, so ordinary binaries and constructor-hosted lanes are
 * unaffected. Non-Linux lanes get a no-op stub so the runtime.h symbol is
 * defined everywhere (the jail itself is Linux-only). */
void rt_browser_renderer_preinit_enter(int argc, char** argv, char** envp) {
    browser_renderer_preinit(argc, argv, envp);
}

static bool browser_renderer_apply_seccomp(void) {
#if !defined(BROWSER_RENDERER_AUDIT_ARCH) || !defined(SYS_seccomp)
    return false;
#else
    struct sock_filter filter[] = {
        BPF_STMT(
            BPF_LD | BPF_W | BPF_ABS,
            (uint32_t)offsetof(struct seccomp_data, arch)),
        BPF_JUMP(
            BPF_JMP | BPF_JEQ | BPF_K,
            BROWSER_RENDERER_AUDIT_ARCH, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(
            BPF_LD | BPF_W | BPF_ABS,
            (uint32_t)offsetof(struct seccomp_data, nr)),
#if defined(__x86_64__)
        BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, 0x40000000U, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
#endif
        /* ALLOW-list: only the syscalls the jailed renderer worker needs.
           Audited against hosted_browser_renderer_worker.spl's post-enter
           runtime: blocking read/write loops on the two inherited pipe fds,
           anonymous memory management for the JS/layout heap, futex-based
           runtime locks, clocks/sleeps, signal return paths, event polling
           on inherited fds, randomness, and clean exit. Everything else --
           including any future kernel syscall -- falls through to the
           default SECCOMP_RET_KILL_PROCESS below. Fail closed. */
#ifdef __NR_read
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_read),
#endif
#ifdef __NR_write
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_write),
#endif
#ifdef __NR_readv
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_readv),
#endif
#ifdef __NR_writev
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_writev),
#endif
#ifdef __NR_close
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_close),
#endif
#ifdef __NR_fstat
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_fstat),
#endif
#ifdef __NR_fstat64
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_fstat64),
#endif
#ifdef __NR_mmap
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_mmap),
#endif
#ifdef __NR_mmap2
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_mmap2),
#endif
#ifdef __NR_munmap
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_munmap),
#endif
#ifdef __NR_mprotect
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_mprotect),
#endif
#ifdef __NR_mremap
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_mremap),
#endif
#ifdef __NR_brk
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_brk),
#endif
#ifdef __NR_madvise
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_madvise),
#endif
#ifdef __NR_futex
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_futex),
#endif
#ifdef __NR_futex_time64
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_futex_time64),
#endif
#ifdef __NR_clock_gettime
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_clock_gettime),
#endif
#ifdef __NR_clock_gettime64
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_clock_gettime64),
#endif
#ifdef __NR_clock_nanosleep
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_clock_nanosleep),
#endif
#ifdef __NR_clock_nanosleep_time64
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_clock_nanosleep_time64),
#endif
#ifdef __NR_nanosleep
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_nanosleep),
#endif
#ifdef __NR_gettimeofday
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_gettimeofday),
#endif
#ifdef __NR_exit
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_exit),
#endif
#ifdef __NR_exit_group
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_exit_group),
#endif
#ifdef __NR_rt_sigreturn
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_rt_sigreturn),
#endif
#ifdef __NR_sigreturn
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_sigreturn),
#endif
#ifdef __NR_sigaltstack
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_sigaltstack),
#endif
#ifdef __NR_rt_sigaction
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_rt_sigaction),
#endif
#ifdef __NR_rt_sigprocmask
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_rt_sigprocmask),
#endif
#ifdef __NR_restart_syscall
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_restart_syscall),
#endif
#ifdef __NR_epoll_create1
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_epoll_create1),
#endif
#ifdef __NR_epoll_ctl
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_epoll_ctl),
#endif
#ifdef __NR_epoll_wait
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_epoll_wait),
#endif
#ifdef __NR_epoll_pwait
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_epoll_pwait),
#endif
#ifdef __NR_epoll_pwait2
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_epoll_pwait2),
#endif
#ifdef __NR_poll
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_poll),
#endif
#ifdef __NR_ppoll
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_ppoll),
#endif
#ifdef __NR_ppoll_time64
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_ppoll_time64),
#endif
#ifdef __NR_getrandom
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_getrandom),
#endif
#ifdef __NR_sched_yield
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_sched_yield),
#endif
#ifdef __NR_getpid
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_getpid),
#endif
#ifdef __NR_gettid
        BROWSER_RENDERER_ALLOW_SYSCALL(__NR_gettid),
#endif
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS)
    };
    struct sock_fprog program = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter
    };
    return syscall(
        SYS_seccomp, SECCOMP_SET_MODE_FILTER,
        SECCOMP_FILTER_FLAG_TSYNC, &program) == 0;
#endif
}

bool rt_browser_renderer_sandbox_enter(void) {
    if (!s_browser_renderer_preinit_active ||
        !browser_renderer_set_limit(RLIMIT_CORE, 0, 0) ||
        !browser_renderer_set_limit(
            RLIMIT_AS, 512U * 1024U * 1024U, 512U * 1024U * 1024U) ||
        !browser_renderer_set_limit(RLIMIT_CPU, 30, 30) ||
        !browser_renderer_set_limit(RLIMIT_FSIZE, 0, 0) ||
        !browser_renderer_set_limit(RLIMIT_NPROC, 0, 0) ||
        !browser_renderer_set_limit(RLIMIT_NOFILE, 4, 4) ||
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 ||
        !browser_renderer_apply_landlock() ||
        !browser_renderer_apply_seccomp()) {
        return false;
    }
    return true;
}

#elif defined(__APPLE__)

extern int sandbox_init(const char* profile, uint64_t flags, char** errorbuf);
extern void sandbox_free_error(char* errorbuf);

bool rt_browser_renderer_sandbox_enter(void) {
    static const char k_macos_renderer_profile[] =
        "(version 1)"
        "(deny default)"
        "(allow process-info* (target self))"
        "(allow sysctl-read)"
        "(allow file-read-metadata)"
        "(deny network*)"
        "(deny file-write*)"
        "(deny process-fork)"
        "(deny process-exec*)";
    char* errbuf = NULL;
    if (sandbox_init(k_macos_renderer_profile, 0, &errbuf) != 0) {
        if (errbuf) sandbox_free_error(errbuf);
        return false;
    }
    return true;
}

bool rt_browser_renderer_sandbox_netns_active(void) {
    return false;
}

void rt_browser_renderer_preinit_enter(int argc, char** argv, char** envp) {
    (void)argc; (void)argv; (void)envp;
}

#else

bool rt_browser_renderer_sandbox_enter(void) {
    return false;
}

bool rt_browser_renderer_sandbox_netns_active(void) {
    return false;
}

/* The jail is Linux-only; non-Linux POSIX lanes define the explicit entry so
   the runtime.h symbol resolves everywhere (no-op here). */
void rt_browser_renderer_preinit_enter(int argc, char** argv, char** envp) {
    (void)argc; (void)argv; (void)envp;
}

#endif

#endif /* POSIX */

bool rt_editor_poll_simple_dap_stopped(int64_t pid) {
    static char dap_buf[65536];
    static size_t dap_len = 0;
    for (int i = 0; i < 16; i++) {
        const char* chunk = rt_process_read_stdout(pid);
        if (!chunk || !*chunk) break;
        size_t n = strlen(chunk);
        if (dap_len + n >= sizeof(dap_buf)) {
            dap_len = 0;
        }
        memcpy(dap_buf + dap_len, chunk, n);
        dap_len += n;
        dap_buf[dap_len] = '\0';
    }
    return strstr(dap_buf, "\"type\":\"event\"") != NULL && strstr(dap_buf, "\"event\":\"stopped\"") != NULL;
}

/* The MCP CLI delegates to the installed wrapper while preserving protocol
 * stdin/stdout/stderr. The wrapper selection matches the Rust runtime: look
 * two directories above the executable directory, then beside the executable. */
#ifdef _WIN32
static bool rt_mcp_parent_w(wchar_t* path) {
    wchar_t* slash = wcsrchr(path, L'\\');
    wchar_t* forward = wcsrchr(path, L'/');
    if (forward && (!slash || forward > slash)) slash = forward;
    if (!slash) return false;
    if (slash == path + 2 && path[1] == L':') {
        if (path[3] == L'\0') return false;
        path[3] = L'\0';
    } else if (slash == path) {
        if (path[1] == L'\0') return false;
        path[1] = L'\0';
    } else {
        *slash = L'\0';
    }
    return true;
}

static bool rt_mcp_regular_w(const wchar_t* path) {
    DWORD attrs = GetFileAttributesW(path);
    return attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0;
}

static bool rt_mcp_wrapper_w(wchar_t* wrapper, size_t capacity) {
    wchar_t exe[32768];
    DWORD length = GetModuleFileNameW(NULL, exe, (DWORD)(sizeof(exe) / sizeof(exe[0])));
    if (length == 0 || length >= sizeof(exe) / sizeof(exe[0])) return false;
    if (!rt_mcp_parent_w(exe)) return false;
    wchar_t bin[32768];
    /* GetModuleFileNameW and parent trimming bound exe below both array capacities. */
    size_t exe_bytes = (wcslen(exe) + 1) * sizeof(*exe);
    memcpy(bin, exe, exe_bytes);
    if (!rt_mcp_parent_w(bin) || !rt_mcp_parent_w(bin)) memcpy(bin, exe, exe_bytes);
    const wchar_t* name = L"simple_mcp_server.cmd";
    int written = swprintf(wrapper, capacity, L"%ls\\%ls", bin, name);
    if (written < 0 || (size_t)written >= capacity) return false;
    if (!rt_mcp_regular_w(wrapper)) {
        written = swprintf(wrapper, capacity, L"%ls\\%ls", exe, name);
        if (written < 0 || (size_t)written >= capacity) return false;
    }
    return rt_mcp_regular_w(wrapper);
}

static wchar_t* rt_mcp_environment_w(const wchar_t* wrapper) {
    LPWCH source = GetEnvironmentStringsW();
    if (!source) return NULL;
    static const wchar_t hidden[] = L"_SIMPLE_STACK_SET=";
    static const wchar_t route[] = L"_SIMPLE_MCP_WRAPPER_PATH=";
    size_t count = 2 + wcslen(route) + wcslen(wrapper) + 1;
    for (const wchar_t* entry = source; *entry; entry += wcslen(entry) + 1) {
        if (_wcsnicmp(entry, hidden, sizeof(hidden) / sizeof(hidden[0]) - 1) == 0 ||
            _wcsnicmp(entry, route, sizeof(route) / sizeof(route[0]) - 1) == 0) continue;
        count += wcslen(entry) + 1;
    }
    wchar_t* result = (wchar_t*)malloc(count * sizeof(wchar_t));
    if (!result) {
        FreeEnvironmentStringsW(source);
        return NULL;
    }
    wchar_t* out = result;
    bool inserted = false;
    size_t route_length = wcslen(route);
    size_t wrapper_length = wcslen(wrapper);
    for (const wchar_t* entry = source; *entry; entry += wcslen(entry) + 1) {
        if (_wcsnicmp(entry, hidden, sizeof(hidden) / sizeof(hidden[0]) - 1) == 0 ||
            _wcsnicmp(entry, route, sizeof(route) / sizeof(route[0]) - 1) == 0) continue;
        if (!inserted && _wcsicmp(entry, route) > 0) {
            memcpy(out, route, route_length * sizeof(wchar_t));
            out += route_length;
            memcpy(out, wrapper, wrapper_length * sizeof(wchar_t));
            out += wrapper_length;
            *out++ = L'\0';
            inserted = true;
        }
        size_t length = wcslen(entry) + 1;
        memcpy(out, entry, length * sizeof(wchar_t));
        out += length;
    }
    if (!inserted) {
        memcpy(out, route, route_length * sizeof(wchar_t));
        out += route_length;
        memcpy(out, wrapper, wrapper_length * sizeof(wchar_t));
        out += wrapper_length;
        *out++ = L'\0';
    }
    *out++ = L'\0';
    FreeEnvironmentStringsW(source);
    return result;
}

struct RtMcpChild {
    DWORD pid;
    HANDLE process;
    bool waiting;
    struct RtMcpChild* next;
};

static SRWLOCK rt_mcp_children_lock = SRWLOCK_INIT;
static struct RtMcpChild* rt_mcp_children = NULL;

/* Core-C async spawn and wait share PID-keyed ownership. _spawnvp returns a
 * HANDLE, which cannot be consumed by rt_process_wait's registry contract. */
static bool rt_mcp_duplicate_std(DWORD which, HANDLE* duplicate);

/* GUI parents may have no standard handles. Give those streams NUL rather
 * than rejecting an otherwise valid asynchronous launch. */
static bool rt_mcp_async_std(DWORD which, HANDLE* duplicate) {
    HANDLE source = GetStdHandle(which);
    if (source && source != INVALID_HANDLE_VALUE)
        return rt_mcp_duplicate_std(which, duplicate);
    SECURITY_ATTRIBUTES security = {sizeof(security), NULL, TRUE};
    *duplicate = CreateFileW(L"NUL", which == STD_INPUT_HANDLE ? GENERIC_READ : GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE, &security, OPEN_EXISTING, 0, NULL);
    if (*duplicate == INVALID_HANDLE_VALUE) { *duplicate = NULL; return false; }
    return true;
}

static int64_t win_process_spawn_async_owned_environment_v1(const char* cmd, const char** args, int64_t arg_count, const wchar_t* environment) {
    if (!cmd || !*cmd || arg_count < 0 || (arg_count > 0 && !args)) return -1;
    wchar_t* wide_app = NULL;
    wchar_t* wide_line = NULL;
    if (!win_resolve_command_wide(cmd, args, arg_count, &wide_app, &wide_line)) return -1;
    struct RtMcpChild* owner = (struct RtMcpChild*)calloc(1, sizeof(*owner));
    if (!owner) { free(wide_app); free(wide_line); return -1; }
    HANDLE streams[3] = {NULL, NULL, NULL};
    SIZE_T attributes_size = 0;
    LPPROC_THREAD_ATTRIBUTE_LIST attributes = NULL;
    bool attributes_initialized = false;
    bool ready = rt_mcp_async_std(STD_INPUT_HANDLE, &streams[0]) &&
                 rt_mcp_async_std(STD_OUTPUT_HANDLE, &streams[1]) &&
                 rt_mcp_async_std(STD_ERROR_HANDLE, &streams[2]);
    if (ready) {
        (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attributes_size);
        attributes = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attributes_size);
        attributes_initialized = attributes &&
            InitializeProcThreadAttributeList(attributes, 1, 0, &attributes_size);
        ready = attributes_initialized;
    }
    if (ready) ready = UpdateProcThreadAttribute(attributes, 0,
        PROC_THREAD_ATTRIBUTE_HANDLE_LIST, streams, sizeof(streams), NULL, NULL) != 0;
    STARTUPINFOEXW startup = {0};
    PROCESS_INFORMATION process = {0};
    startup.StartupInfo.cb = sizeof(startup);
    startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    startup.StartupInfo.hStdInput = streams[0];
    startup.StartupInfo.hStdOutput = streams[1];
    startup.StartupInfo.hStdError = streams[2];
    startup.lpAttributeList = attributes;
    BOOL started = ready && CreateProcessW(wide_app, wide_line, NULL, NULL, TRUE,
        CREATE_NO_WINDOW | EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
        (LPVOID)environment, NULL, &startup.StartupInfo, &process);
    if (attributes) {
        if (attributes_initialized) DeleteProcThreadAttributeList(attributes);
        free(attributes);
    }
    for (size_t i = 0; i < 3; i++) if (streams[i]) CloseHandle(streams[i]);
    free(wide_app);
    free(wide_line);
    if (!started) { free(owner); return -1; }
    CloseHandle(process.hThread);
    owner->pid = process.dwProcessId;
    owner->process = process.hProcess;
    DWORD published_pid = owner->pid;
    AcquireSRWLockExclusive(&rt_mcp_children_lock);
    owner->next = rt_mcp_children;
    rt_mcp_children = owner;
    ReleaseSRWLockExclusive(&rt_mcp_children_lock);
    return (int64_t)published_pid;
}

int64_t rt_process_spawn_async_owned_windows(const char* cmd,const char** args,int64_t count) {
    return win_process_spawn_async_owned_environment_v1(cmd,args,count,NULL);
}

int64_t rt_process_spawn_async_environment_v1(const char* cmd,uint64_t cmd_len,
        SplArray* args,SplArray* environment,int64_t mode) {
    if(!cmd||!cmd_len||cmd_len>SIZE_MAX-1||memchr(cmd,0,(size_t)cmd_len))return -22;
    DWORD error=0;wchar_t* copied=win_child_env_array_v1(environment,mode,&error);
    if(!copied)return error==ERROR_NOT_ENOUGH_MEMORY?-1:-22;
    int64_t count=args?rt_array_len(args):0,pid=-1;char* command=NULL;const char** argv=NULL;
    if(count<0||count>32768)goto done;
    command=(char*)malloc((size_t)cmd_len+1);argv=(const char**)calloc((size_t)count+1,sizeof(char*));
    if(!command||!argv)goto done;memcpy(command,cmd,(size_t)cmd_len);command[cmd_len]=0;
    for(int64_t i=0;i<count;i++) {
        int64_t text=rt_array_get(args,i);const char* data=(const char*)rt_string_data(text);uint64_t length=rt_string_len(text);
        if(text==3){argv[i]="";continue;}
        if(!data||length>16777216||memchr(data,0,(size_t)length)){pid=-22;goto done;}argv[i]=data;
    }
    pid=win_process_spawn_async_owned_environment_v1(command,argv,count,copied);
 done:
    free(command);free(argv);free(copied);return pid;
}

static bool rt_mcp_duplicate_std(DWORD which, HANDLE* duplicate) {
    HANDLE source = GetStdHandle(which);
    *duplicate = NULL;
    return source && source != INVALID_HANDLE_VALUE &&
        DuplicateHandle(GetCurrentProcess(), source, GetCurrentProcess(),
                        duplicate, 0, TRUE, DUPLICATE_SAME_ACCESS) != 0;
}

int64_t rt_process_spawn_inherit(void) {
    wchar_t wrapper[32768];
    if (!rt_mcp_wrapper_w(wrapper, sizeof(wrapper) / sizeof(wrapper[0]))) return -1;
    wchar_t shell[32768];
    UINT shell_length = GetSystemDirectoryW(shell, (UINT)(sizeof(shell) / sizeof(shell[0])));
    if (shell_length == 0 || shell_length >= sizeof(shell) / sizeof(shell[0])) return -1;
    if (swprintf(shell + shell_length, sizeof(shell) / sizeof(shell[0]) - shell_length,
                 L"\\cmd.exe") < 0) return -1;
    /* Expand one child-only variable into the quoted command. cmd's /S
     * removes the outer pair while preserving the inner path quotes; /D and
     * /V:OFF exclude AutoRun and delayed-expansion surprises. */
    size_t line_capacity = wcslen(shell) + 96;
    wchar_t* line = (wchar_t*)malloc(line_capacity * sizeof(wchar_t));
    if (!line) return -1;
    if (swprintf(line, line_capacity,
                 L"\"%ls\" /D /V:OFF /S /C \"\"%%_SIMPLE_MCP_WRAPPER_PATH%%\"\"",
                 shell) < 0) {
        free(line);
        return -1;
    }
    wchar_t* environment = rt_mcp_environment_w(wrapper);
    struct RtMcpChild* owner = (struct RtMcpChild*)calloc(1, sizeof(*owner));
    if (!environment || !owner) {
        free(line);
        free(environment);
        free(owner);
        return -1;
    }
    HANDLE streams[3] = {NULL, NULL, NULL};
    LPPROC_THREAD_ATTRIBUTE_LIST attributes = NULL;
    SIZE_T attributes_size = 0;
    bool attributes_initialized = false;
    STARTUPINFOEXW startup = {0};
    PROCESS_INFORMATION child = {0};
    bool ready = rt_mcp_duplicate_std(STD_INPUT_HANDLE, &streams[0]) &&
                 rt_mcp_duplicate_std(STD_OUTPUT_HANDLE, &streams[1]) &&
                 rt_mcp_duplicate_std(STD_ERROR_HANDLE, &streams[2]);
    if (ready) {
        (void)InitializeProcThreadAttributeList(NULL, 1, 0, &attributes_size);
        attributes = (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attributes_size);
        attributes_initialized = attributes &&
            InitializeProcThreadAttributeList(attributes, 1, 0, &attributes_size);
        ready = attributes_initialized;
    }
    if (ready) ready = UpdateProcThreadAttribute(attributes, 0,
        PROC_THREAD_ATTRIBUTE_HANDLE_LIST, streams, sizeof(streams), NULL, NULL) != 0;
    startup.StartupInfo.cb = sizeof(startup);
    startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    startup.StartupInfo.hStdInput = streams[0];
    startup.StartupInfo.hStdOutput = streams[1];
    startup.StartupInfo.hStdError = streams[2];
    startup.lpAttributeList = attributes;
    BOOL started = FALSE;
    if (ready) started = CreateProcessW(shell, line, NULL, NULL, TRUE,
        EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
        environment, NULL, &startup.StartupInfo, &child);
    if (attributes) {
        if (attributes_initialized) DeleteProcThreadAttributeList(attributes);
        free(attributes);
    }
    for (size_t i = 0; i < 3; i++) if (streams[i]) CloseHandle(streams[i]);
    free(environment);
    free(line);
    if (!started) {
        free(owner);
        return -1;
    }
    CloseHandle(child.hThread);
    owner->pid = child.dwProcessId;
    owner->process = child.hProcess;
    DWORD published_pid = owner->pid;
    AcquireSRWLockExclusive(&rt_mcp_children_lock);
    owner->next = rt_mcp_children;
    rt_mcp_children = owner;
    ReleaseSRWLockExclusive(&rt_mcp_children_lock);
    return (int64_t)published_pid;
}
#else
static bool rt_mcp_parent(const char* path, char* output, size_t capacity) {
    const char* slash = strrchr(path, '/');
    if (!slash) return false;
    if (slash == path && path[1] == '\0') return false;
    size_t length = slash == path ? 1 : (size_t)(slash - path);
    if (length + 1 > capacity) return false;
    memcpy(output, path, length);
    output[length] = '\0';
    return true;
}

static bool rt_mcp_regular(const char* path) {
    struct stat info;
    return stat(path, &info) == 0 && S_ISREG(info.st_mode);
}

static bool rt_mcp_wrapper(char* wrapper, size_t capacity) {
    char exe[32768];
#if defined(__linux__)
    ssize_t length = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
    if (length <= 0 || (size_t)length >= sizeof(exe) - 1) return false;
    exe[length] = '\0';
#elif defined(__APPLE__)
    uint32_t length = sizeof(exe);
    if (_NSGetExecutablePath(exe, &length) != 0) return false;
#elif defined(__FreeBSD__)
    int mib[4] = {CTL_KERN, KERN_PROC, KERN_PROC_PATHNAME, -1};
    size_t length = sizeof(exe);
    if (sysctl(mib, 4, exe, &length, NULL, 0) != 0 || length == 0 || length >= sizeof(exe)) return false;
#else
    return false;
#endif
    char exe_dir[32768], bin_dir[32768], parent[32768];
    if (!rt_mcp_parent(exe, exe_dir, sizeof(exe_dir))) return false;
    if (!rt_mcp_parent(exe_dir, parent, sizeof(parent)) ||
        !rt_mcp_parent(parent, bin_dir, sizeof(bin_dir))) strcpy(bin_dir, exe_dir);
    int written = snprintf(wrapper, capacity, "%s/simple_mcp_server", bin_dir);
    if (written < 0 || (size_t)written >= capacity) return false;
    if (!rt_mcp_regular(wrapper)) {
        written = snprintf(wrapper, capacity, "%s/simple_mcp_server", exe_dir);
        if (written < 0 || (size_t)written >= capacity) return false;
    }
    return rt_mcp_regular(wrapper);
}

extern char** environ;
int64_t rt_process_spawn_inherit(void) {
    char wrapper[32768];
    if (!rt_mcp_wrapper(wrapper, sizeof(wrapper)) || access(wrapper, X_OK) != 0) return -1;
    static const char hidden[] = "_SIMPLE_STACK_SET=";
    size_t capacity = 16;
    char** environment = (char**)calloc(capacity, sizeof(char*));
    if (!environment) return -1;
    size_t used = 0;
    bool complete = true;
    for (char** entry = environ; *entry; entry++) {
        if (strncmp(*entry, hidden, sizeof(hidden) - 1) == 0) continue;
        if (used + 1 >= capacity) {
            if (capacity > SIZE_MAX / 2 / sizeof(char*)) {
                complete = false;
                break;
            }
            size_t next_capacity = capacity * 2;
            char** grown = (char**)realloc(environment, next_capacity * sizeof(char*));
            if (!grown) {
                complete = false;
                break;
            }
            environment = grown;
            capacity = next_capacity;
        }
        environment[used] = strdup(*entry);
        if (!environment[used]) {
            complete = false;
            break;
        }
        used++;
    }
    if (!complete) {
        for (size_t i = 0; i < used; i++) free(environment[i]);
        free(environment);
        return -1;
    }
    environment[used] = NULL;
    char* argv[] = {wrapper, NULL};
    pid_t child = 0;
    int error = posix_spawn(&child, wrapper, NULL, NULL, argv, environment);
    for (size_t i = 0; i < used; i++) free(environment[i]);
    free(environment);
    if (error != 0) return -1;
    return (int64_t)child;
}
#endif

/* Backfill: runtime.h prototype with no C definition (caught by the Stage4
   runtime-capsule gate). Mirrors env_process.rs rt_process_wait semantics:
   returns child exit code, -1 on error, -2 on timeout (child keeps running). */
#ifdef _WIN32
int64_t rt_process_wait(int64_t pid, int64_t timeout_ms) {
    if (pid <= 0 || pid > UINT32_MAX) return -1;
    AcquireSRWLockExclusive(&rt_mcp_children_lock);
    struct RtMcpChild* child = rt_mcp_children;
    while (child && child->pid != (DWORD)pid) child = child->next;
    if (!child || child->waiting) {
        ReleaseSRWLockExclusive(&rt_mcp_children_lock);
        return -1;
    }
    child->waiting = true;
    HANDLE process = child->process;
    ReleaseSRWLockExclusive(&rt_mcp_children_lock);

    DWORD limit = timeout_ms <= 0 ? INFINITE :
        timeout_ms >= (int64_t)(INFINITE - 1) ? INFINITE - 1 : (DWORD)timeout_ms;
    DWORD result = WaitForSingleObject(process, limit);
    if (result == WAIT_TIMEOUT) {
        AcquireSRWLockExclusive(&rt_mcp_children_lock);
        child->waiting = false;
        ReleaseSRWLockExclusive(&rt_mcp_children_lock);
        return -2;
    }
    DWORD exit_code = 0;
    bool completed = result == WAIT_OBJECT_0 && GetExitCodeProcess(process, &exit_code);
    /* Handle still open: record the child's own peak working set (R5). */
    win_last_child_peak_rss_kib = -1;
    win_last_child_peak_commit_kib = -1;
    win_last_child_cpu_ms = completed ? win_child_cpu_ms(process) : -1;
    PROCESS_MEMORY_COUNTERS child_counters = {0};
    child_counters.cb = (DWORD)sizeof(child_counters);
    if (completed &&K32GetProcessMemoryInfo(process, &child_counters, child_counters.cb)) {
        win_last_child_peak_rss_kib = (int64_t)(child_counters.PeakWorkingSetSize / 1024);
        /* PeakPagefileUsage = this process's peak private commit; the
         * shard pool prices Windows workers from it (commit admission). */
        if (child_counters.PeakPagefileUsage > 0)
            win_last_child_peak_commit_kib = (int64_t)(child_counters.PeakPagefileUsage / 1024);
    }
    AcquireSRWLockExclusive(&rt_mcp_children_lock);
    struct RtMcpChild** link = &rt_mcp_children;
    while (*link && *link != child) link = &(*link)->next;
    if (*link == child) *link = child->next;
    ReleaseSRWLockExclusive(&rt_mcp_children_lock);
    CloseHandle(process);
    free(child);
    return completed ? (int64_t)(int32_t)exit_code : -1;
}
#else
#include <sys/resource.h>
/* waitpid twin that keeps the reaped child's rusage, so
 * rt_process_last_child_peak_rss_kib can report it (supervised builder R5). */
static pid_t posix_wait_record_peak(pid_t pid, int* status, int options) {
    struct rusage usage;
    memset(&usage, 0, sizeof(usage));
    pid_t r = wait4(pid, status, options, &usage);
    if (r > 0) {
        int64_t kib = (int64_t)usage.ru_maxrss;
#if defined(__APPLE__)
        kib /= 1024; /* bytes on Darwin */
#endif
        posix_wait_peak_rss_kib = kib > 0 ? kib : -1;
        posix_wait_cpu_ms = ((int64_t)usage.ru_utime.tv_sec + (int64_t)usage.ru_stime.tv_sec) * 1000 +
            ((int64_t)usage.ru_utime.tv_usec + (int64_t)usage.ru_stime.tv_usec) / 1000;
        posix_wait_peak_is_latest = 1;
    }
    return r;
}

int64_t rt_process_wait(int64_t pid, int64_t timeout_ms) {
    if (pid <= 0 || pid > INT32_MAX) return -1;
    if (timeout_ms <= 0) {
        int status = 0;
        pid_t waited;
        do {
            waited = posix_wait_record_peak((pid_t)pid, &status, 0);
        } while (waited < 0 && errno == EINTR);
        if (waited < 0) return -1;
        if (WIFEXITED(status)) return (int64_t)WEXITSTATUS(status);
        /* Same rule as the WNOHANG path below, which is where this was fixed
           first: a bare -1 here discards WTERMSIG and renders every signal
           death as a bare 255 to the caller. The bootstrap then reports
           "worker was KILLED ... the signal number was discarded by an older
           runtime", which is indistinguishable from an OOM, a SIGSEGV and a
           wait failure -- and a Stage-3 kill could not be attributed because of
           it. Report -(128+signo) here too. */
        if (WIFSIGNALED(status)) return (int64_t)(-(128 + WTERMSIG(status)));
        return -1;
    }
    int64_t waited_ms = 0;
    for (;;) {
        int status = 0;
        pid_t r = posix_wait_record_peak((pid_t)pid, &status, WNOHANG);
        if (r < 0 && errno == EINTR) continue;
        if (r < 0) {
            /* A failed wait is NOT a signal death, and collapsing it to -1 made
               the two indistinguishable: the caller renders both as 255 and the
               bootstrap then reports "worker was KILLED ... signal number was
               discarded", which sent two investigations after an OOM that the
               cgroup counters say never happened (oom_kill 0). ECHILD here means
               the child was already reaped elsewhere -- its real exit status is
               simply lost, and the worker may well have SUCCEEDED. Say which. */
            fprintf(stderr, "[rt_process_wait] waitpid(%lld) failed: errno=%d (%s)\n",
                    (long long)pid, errno, strerror(errno));
            fflush(stderr);
            return -1;
        }
        if (r > 0) {
            if (WIFEXITED(status)) return (int64_t)WEXITSTATUS(status);
            /* Reaped but not normally exited => killed by a signal. Collapsing
               that to a bare -1 discarded WTERMSIG and made every signal death
               indistinguishable, which is precisely why a Stage-3 worker kill
               could not be attributed: no .ips, no JetsamEvent, and a status
               that carried no signal number. Report -(128+signo), the shell's
               own convention, so the caller can recover the signal. Callers
               that only test `== -1` still see a negative status. */
            if (WIFSIGNALED(status)) return (int64_t)(-(128 + WTERMSIG(status)));
            return -1;
        }
        if (waited_ms >= timeout_ms) return -2;
        usleep(10 * 1000);
        waited_ms += 10;
    }
}
#endif

/* C lane of rt_pty_is_running.
 *
 * HONEST SCOPE, stated rather than implied. On POSIX the rest of the rt_pty_*
 * family (open/spawn/read/write/close) has no C lane (only Windows has one,
 * below), so the POSIX branch is NOT a mirror of a C pty implementation. It is a
 * state-free liveness probe, and being state-free is exactly what lets it be
 * correct without the child table the Rust lane keeps.
 *
 * POSIX: `handle` is the pty MASTER fd, the same value the Rust unix lane in
 * src/compiler_rust/runtime/src/value/pty.rs takes. When the last descriptor
 * on the SLAVE side is closed -- which is what happens when the spawned child
 * exits, the parent having already closed its own slave copy in pty_process
 * ::spawn -- poll() on the master reports POLLHUP. "Does anyone still hold the
 * slave end" therefore answers "is the session still running" with no pid
 * table at all. Two divergences from the Rust unix lane, neither hidden:
 *   - this does NOT reap the child. The Rust lane's waitpid(WNOHANG) doubles
 *     as an eviction from CHILD_TABLE; with no table of ours to evict from,
 *     reaping a pid this lane never spawned is not ours to do.
 *   - a grandchild that inherited the slave keeps the session "running" after
 *     the direct child exits. That is the honest reading of the pty's state.
 * poll() on a pty master is a known soft spot outside Linux and was NOT
 * exercised on macOS or FreeBSD here.
 *
 * Windows: this lane owns a ConPTY session table (below), so open/spawn/read/
 * write/close exist here too and `handle` resolves to the spawned process
 * HANDLE, probed with WaitForSingleObject exactly like the Rust lane.
 */
#ifdef _WIN32
/* Windows C lane of the core rt_pty_* family over ConPTY. It mirrors the Rust
 * lane's `#[cfg(windows)] mod pty_process` (src/compiler_rust/runtime/src/value/pty.rs):
 * the same pipe pairing, CreatePseudoConsole flags, CreateProcessW launch of a
 * command LINE, PeekNamedPipe-polled read with a held-back UTF-8 tail, and the
 * same terminate -> ClosePseudoConsole -> close-pipes teardown. Native builds
 * link this lane, so without it rt_pty_open/spawn/read/write/close were link
 * stubs that aborted at the first call.
 *
 * Divergences, stated: invalid UTF-8 is passed through byte-for-byte instead
 * of being replaced with U+FFFD, and a second concurrent reader of the SAME
 * handle gets "" instead of queueing behind the first (one PTY has one
 * reader). Concurrency is lockless: slots are claimed by CAS, every operation
 * holds a use count, and close waits for that count to drain before releasing
 * any OS handle, so a racing read never touches a closed pipe.
 *
 * The ConPTY entry points are resolved from kernel32 at first use: the
 * toolchain headers in use declare them only for _WIN32_WINNT >= 0x0A00, and
 * a host without ConPTY (pre-1809) must answer -1, not fail to load. */
#ifndef PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE
#define PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE 0x00020016
#endif
#define WIN_PTY_SLOTS 64
#define WIN_PTY_READ_MAX 4096
typedef HRESULT (WINAPI *WinPtyCreateFn)(COORD, HANDLE, HANDLE, DWORD, void**);
typedef HRESULT (WINAPI *WinPtyResizeFn)(void*, COORD);
typedef void (WINAPI *WinPtyCloseFn)(void*);
struct WinPtySlot {
    volatile LONG state;   /* 0 free, 1 claimed, 2 open, 3 closing */
    volatile LONG users;
    volatile LONG id;
    volatile LONG spawned;
    volatile LONG reading;
    HANDLE input_write;
    HANDLE output_read;
    void* pseudo_console;
    HANDLE process;
    unsigned char pending[4];
    int pending_len;
};
static struct WinPtySlot win_pty_slots[WIN_PTY_SLOTS];
static volatile LONG win_pty_generation;
static volatile LONG win_pty_api_state; /* 0 unresolved, 1 ready, 2 unavailable */
static WinPtyCreateFn win_pty_create_fn;
static WinPtyResizeFn win_pty_resize_fn;
static WinPtyCloseFn win_pty_close_fn;
static _Thread_local char win_pty_read_buf[WIN_PTY_READ_MAX + 8];

static int win_pty_api(void) {
    LONG state = win_pty_api_state;
    if (state == 0) {
        HMODULE kernel = GetModuleHandleW(L"kernel32.dll");
        WinPtyCreateFn create = kernel ? (WinPtyCreateFn)(void*)GetProcAddress(kernel, "CreatePseudoConsole") : NULL;
        WinPtyResizeFn resize = kernel ? (WinPtyResizeFn)(void*)GetProcAddress(kernel, "ResizePseudoConsole") : NULL;
        WinPtyCloseFn close_fn = kernel ? (WinPtyCloseFn)(void*)GetProcAddress(kernel, "ClosePseudoConsole") : NULL;
        if (create && resize && close_fn) {
            win_pty_create_fn = create;
            win_pty_resize_fn = resize;
            win_pty_close_fn = close_fn;
            MemoryBarrier();
            InterlockedExchange(&win_pty_api_state, 1);
        } else {
            InterlockedExchange(&win_pty_api_state, 2);
        }
        state = win_pty_api_state;
    }
    return state == 1;
}

/* Pins the open slot named by `handle`; NULL for an unknown or closing one.
 * Every non-NULL result must be released with win_pty_release. */
static struct WinPtySlot* win_pty_acquire(int64_t handle) {
    if (handle <= 0 || handle > INT32_MAX) return NULL;
    struct WinPtySlot* slot = &win_pty_slots[handle % WIN_PTY_SLOTS];
    InterlockedIncrement(&slot->users);
    if (slot->state == 2 && slot->id == (LONG)handle) return slot;
    InterlockedDecrement(&slot->users);
    return NULL;
}

static void win_pty_release(struct WinPtySlot* slot) {
    InterlockedDecrement(&slot->users);
}

static int32_t win_pty_open(int32_t rows, int32_t cols) {
    if (!win_pty_api()) return -1;
    struct WinPtySlot* slot = NULL;
    int index = 0;
    for (; index < WIN_PTY_SLOTS; index++) {
        if (InterlockedCompareExchange(&win_pty_slots[index].state, 1, 0) == 0) {
            slot = &win_pty_slots[index];
            break;
        }
    }
    if (!slot) return -1;
    HANDLE input_read = NULL, input_write = NULL, output_read = NULL, output_write = NULL;
    void* console = NULL;
    COORD size;
    size.X = (SHORT)(cols < 1 ? 1 : (cols > 32767 ? 32767 : cols));
    size.Y = (SHORT)(rows < 1 ? 1 : (rows > 32767 ? 32767 : rows));
    if (!CreatePipe(&input_read, &input_write, NULL, 0)) goto fail;
    if (!CreatePipe(&output_read, &output_write, NULL, 0)) goto fail;
    if (FAILED(win_pty_create_fn(size, input_read, output_write, 0x2 | 0x4, &console)) || !console) goto fail;
    CloseHandle(input_read);
    CloseHandle(output_write);
    slot->input_write = input_write;
    slot->output_read = output_read;
    slot->pseudo_console = console;
    slot->process = NULL;
    slot->pending_len = 0;
    slot->spawned = 0;
    slot->reading = 0;
    /* A generation keeps a reused slot from answering a stale handle. */
    LONG generation = (InterlockedIncrement(&win_pty_generation) & 0x00FFFFFF) + 1;
    LONG id = generation * WIN_PTY_SLOTS + index;
    slot->id = id;
    MemoryBarrier();
    InterlockedExchange(&slot->state, 2);
    return (int32_t)id;
fail:
    if (input_read) CloseHandle(input_read);
    if (input_write) CloseHandle(input_write);
    if (output_read) CloseHandle(output_read);
    if (output_write) CloseHandle(output_write);
    InterlockedExchange(&slot->state, 0);
    return -1;
}

static wchar_t* win_pty_resolve_app_wide(const char* command) {
    if (!command) return NULL;
    const char* p = command;
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) return NULL;
    const char* start = p;
    size_t len = 0;
    if (*p == '"') {
        start = ++p;
        while (*p && *p != '"') p++;
        if (*p != '"' || p == start) return NULL;
        len = (size_t)(p - start);
    } else {
        while (*p && *p != ' ' && *p != '\t') p++;
        len = (size_t)(p - start);
    }
    if (len == 0) return NULL;
    char* token = (char*)malloc(len + 1);
    if (!token) return NULL;
    memcpy(token, start, len);
    token[len] = '\0';
    char* program = win_resolve_program(token);
    free(token);
    if (!program) return NULL;
    wchar_t* wide_app = win_resolve_widen(program);
    free(program);
    return wide_app;
}

static int64_t win_pty_spawn(int32_t handle, const char* command) {
    if (!command || !command[0]) return -1;
    struct WinPtySlot* slot = win_pty_acquire(handle);
    if (!slot) return -1;
    int64_t result = -1;
    if (InterlockedCompareExchange(&slot->spawned, 1, 0) != 0) {
        win_pty_release(slot);
        return -1;
    }
    wchar_t* wide_app = win_pty_resolve_app_wide(command);
    wchar_t* line = wide_app ? win_capture_command_wide(command) : NULL;
    SIZE_T attribute_bytes = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &attribute_bytes);
    LPPROC_THREAD_ATTRIBUTE_LIST attributes =
        attribute_bytes ? (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attribute_bytes) : NULL;
    if (wide_app && line && attributes && InitializeProcThreadAttributeList(attributes, 1, 0, &attribute_bytes)) {
        if (UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE,
                                      slot->pseudo_console, sizeof(void*), NULL, NULL)) {
            STARTUPINFOEXW startup;
            PROCESS_INFORMATION info;
            ZeroMemory(&startup, sizeof(startup));
            ZeroMemory(&info, sizeof(info));
            startup.StartupInfo.cb = sizeof(STARTUPINFOEXW);
            startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
            startup.StartupInfo.hStdInput = INVALID_HANDLE_VALUE;
            startup.StartupInfo.hStdOutput = INVALID_HANDLE_VALUE;
            startup.StartupInfo.hStdError = INVALID_HANDLE_VALUE;
            startup.lpAttributeList = attributes;
            if (CreateProcessW(wide_app, line, NULL, NULL, FALSE,
                               EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
                               NULL, NULL, &startup.StartupInfo, &info)) {
                CloseHandle(info.hThread);
                slot->process = info.hProcess;
                result = (int64_t)info.dwProcessId;
            }
        }
        DeleteProcThreadAttributeList(attributes);
    }
    free(attributes);
    free(wide_app);
    free(line);
    if (result < 0) InterlockedExchange(&slot->spawned, 0);
    win_pty_release(slot);
    return result;
}

static bool win_pty_write(int64_t handle, const char* data, size_t length) {
    struct WinPtySlot* slot = win_pty_acquire(handle);
    if (!slot) return false;
    bool ok = true;
    while (ok && length > 0) {
        DWORD chunk = length > 0x40000000u ? 0x40000000u : (DWORD)length;
        DWORD written = 0;
        ok = WriteFile(slot->input_write, data, chunk, &written, NULL) && written > 0;
        data += written;
        length -= written;
    }
    win_pty_release(slot);
    return ok;
}

/* Length of an incomplete UTF-8 sequence at the end of bytes[0..n) (0..3). */
static int win_pty_utf8_incomplete_tail(const unsigned char* bytes, int n) {
    for (int back = 1; back <= 3 && back <= n; back++) {
        unsigned char b = bytes[n - back];
        if ((b & 0xC0) != 0x80) {
            int need = (b & 0xE0) == 0xC0 ? 2 : (b & 0xF0) == 0xE0 ? 3 : (b & 0xF8) == 0xF0 ? 4 : 1;
            return need > back ? back : 0;
        }
    }
    return 0;
}

static const char* win_pty_read(int64_t handle, int64_t timeout_ms) {
    win_pty_read_buf[0] = 0;
    struct WinPtySlot* slot = win_pty_acquire(handle);
    if (!slot) return win_pty_read_buf;
    if (InterlockedCompareExchange(&slot->reading, 1, 0) != 0) {
        win_pty_release(slot);
        return win_pty_read_buf;
    }
    ULONGLONG deadline = GetTickCount64() + (ULONGLONG)(timeout_ms < 0 ? 0 : timeout_ms);
    for (;;) {
        DWORD available = 0;
        if (!PeekNamedPipe(slot->output_read, NULL, 0, NULL, &available, NULL)) break;
        if (available > 0) {
            int held = slot->pending_len;
            memcpy(win_pty_read_buf, slot->pending, (size_t)held);
            DWORD want = available > WIN_PTY_READ_MAX ? WIN_PTY_READ_MAX : available;
            DWORD got = 0;
            if (!ReadFile(slot->output_read, win_pty_read_buf + held, want, &got, NULL)) {
                win_pty_read_buf[0] = 0;
                break;
            }
            int total = held + (int)got;
            int cut = win_pty_utf8_incomplete_tail((const unsigned char*)win_pty_read_buf, total);
            memcpy(slot->pending, win_pty_read_buf + total - cut, (size_t)cut);
            slot->pending_len = cut;
            win_pty_read_buf[total - cut] = 0;
            break;
        }
        if (GetTickCount64() >= deadline) break;
        Sleep(10);
    }
    InterlockedExchange(&slot->reading, 0);
    win_pty_release(slot);
    return win_pty_read_buf;
}

static bool win_pty_close(int64_t handle) {
    if (handle <= 0 || handle > INT32_MAX) return true;
    struct WinPtySlot* slot = &win_pty_slots[handle % WIN_PTY_SLOTS];
    if (slot->id != (LONG)handle || InterlockedCompareExchange(&slot->state, 3, 2) != 2) {
        /* Unknown handle = already closed: idempotent success, as in the Rust lane. */
        return true;
    }
    while (slot->users != 0) Sleep(1);
    bool ok = true;
    if (slot->process) {
        bool exited = WaitForSingleObject(slot->process, 0) == WAIT_OBJECT_0;
        bool terminated = exited ||
            (TerminateProcess(slot->process, 1) && WaitForSingleObject(slot->process, 2000) == WAIT_OBJECT_0);
        ok = terminated && CloseHandle(slot->process);
        slot->process = NULL;
    }
    win_pty_close_fn(slot->pseudo_console);
    CloseHandle(slot->input_write);
    CloseHandle(slot->output_read);
    slot->pseudo_console = NULL;
    slot->input_write = NULL;
    slot->output_read = NULL;
    slot->id = 0;
    MemoryBarrier();
    InterlockedExchange(&slot->state, 0);
    return ok;
}

int32_t rt_pty_open(int32_t rows, int32_t cols) { return win_pty_open(rows, cols); }
/* `text` crosses this ABI as a RuntimeValue string (as in the Rust lane's
 * RuntimeValue parameters), not a C string: read it with rt_string_data/len and
 * build the read result with rt_string_new. */
int64_t rt_pty_spawn(int32_t handle, int64_t program) {
    int64_t length = rt_string_len(program);
    const uint8_t* bytes = rt_string_data(program);
    if (length <= 0 || !bytes) return -1;
    char* command = (char*)malloc((size_t)length + 1);
    if (!command) return -1;
    memcpy(command, bytes, (size_t)length);
    command[length] = 0;
    int64_t pid = strlen(command) == (size_t)length ? win_pty_spawn(handle, command) : -1;
    free(command);
    return pid;
}
int64_t rt_pty_write(int64_t handle, int64_t data) {
    int64_t length = rt_string_len(data);
    const uint8_t* bytes = rt_string_data(data);
    if (length < 0 || (length > 0 && !bytes)) return false;
    return win_pty_write(handle, (const char*)bytes, (size_t)length);
}
int64_t rt_pty_read(int64_t handle, int64_t timeout_ms) {
    const char* text = win_pty_read(handle, timeout_ms);
    return rt_string_new((const uint8_t*)text, (uint64_t)strlen(text));
}
int64_t rt_pty_close(int64_t handle) { return win_pty_close(handle); }

int64_t rt_pty_is_running(int64_t handle) {
    struct WinPtySlot* slot = win_pty_acquire(handle);
    if (!slot) return false;
    bool running = slot->process && WaitForSingleObject(slot->process, 0) == WAIT_TIMEOUT;
    win_pty_release(slot);
    return running;
}
#elif !defined(__linux__) && !defined(__APPLE__)
int32_t rt_pty_open(int32_t rows, int32_t cols) { (void)rows; (void)cols; return -1; }
int64_t rt_pty_spawn(int32_t handle, int64_t program) { (void)handle; (void)program; return -1; }
int64_t rt_pty_write(int64_t handle, int64_t data) { (void)handle; (void)data; return rt_value_bool(false); }
int64_t rt_pty_read(int64_t handle, int64_t timeout_ms) { (void)handle; (void)timeout_ms; return rt_string_new((const uint8_t*)"", 0); }
int64_t rt_pty_close(int64_t handle) { (void)handle; return rt_value_bool(false); }
int64_t rt_pty_is_running(int64_t handle) {
    if (handle < 0) return false;
    struct pollfd probe;
    probe.fd = (int)handle;
    probe.events = 0;
    probe.revents = 0;
    int ready = poll(&probe, 1, 0);
    if (ready < 0) return false;
    if (probe.revents & (POLLHUP | POLLERR | POLLNVAL)) return false;
    return true;
}
#endif

/* Windows resolves a ConPTY session. On non-Linux POSIX hosts this fallback
 * accepts a PTY master descriptor and lets the kernel deliver SIGWINCH. */
#ifdef _WIN32
bool rt_pty_resize(int64_t handle, int32_t rows, int32_t cols) {
    if (rows < 1 || rows > 32767 || cols < 1 || cols > 32767) return false;
    struct WinPtySlot* slot = win_pty_acquire(handle);
    if (!slot) return false;
    COORD size;
    size.X = (SHORT)cols;
    size.Y = (SHORT)rows;
    bool ok = SUCCEEDED(win_pty_resize_fn(slot->pseudo_console, size));
    win_pty_release(slot);
    return ok;
}
#elif !defined(__linux__) && !defined(__APPLE__)
bool rt_pty_resize(int64_t handle, int32_t rows, int32_t cols) {
    if (handle < 0 || rows < 1 || rows > 65535 || cols < 1 || cols > 65535) return false;
    struct winsize size;
    size.ws_row = (unsigned short)rows;
    size.ws_col = (unsigned short)cols;
    size.ws_xpixel = 0;
    size.ws_ypixel = 0;
    return ioctl((int)handle, TIOCSWINSZ, &size) == 0;
}
#endif

#if defined(__linux__) || defined(__APPLE__)
#include "runtime_linux_pty_private.h"
#else
/* C lane of rt_pty_hangup. Same scope as rt_pty_is_running above: the Rust
 * lane signals the child it spawned (SIGHUP to its session group) and stamps
 * its child-table record so the following rt_pty_close shares one grace
 * period across a batch teardown. This lane spawns no pty child and owns no
 * child table, so it has no child to signal and none whose grace to stamp; it
 * answers false ("no child signalled"), which callers treat as a no-op before
 * the close that still follows. Deliberately NOT a TIOCSIG/kill on anything
 * this lane did not spawn. */
bool rt_pty_hangup(int64_t handle) {
    (void)handle;
    return false;
}

/* C lane of the structured-launch / literal-byte / exit-status PTY family.
 * Same scope as rt_pty_hangup above: the Rust lane spawns on the slave it
 * recorded at rt_pty_open and owns the child/exit tables these answer from.
 * This lane spawns no pty child and owns no such tables, so it refuses
 * honestly (-1 spawn/write, -2 "no child") instead of exec'ing or writing on
 * a handle it cannot resolve. std.sys.pty surfaces these as Err. */
int64_t rt_pty_spawn_exec_v1(int32_t handle, const char* program, SplArray* args,
                             const char* cwd, SplArray* env) {
    (void)handle; (void)program; (void)args; (void)cwd; (void)env;
    return -1;
}

int64_t rt_pty_write_bytes_v1(int64_t handle, SplArray* data) {
    (void)handle; (void)data;
    return -1;
}

int64_t rt_pty_exit_code_v1(int64_t handle) {
    (void)handle;
    return -2;
}

#endif /* __linux__ || __APPLE__ */

#include "runtime_piped_byte_endpoint_v1_impl.h"
int64_t rt_process_validate_byte_endpoint_v1(int64_t generation,const char* binding,int64_t binding_bytes) {
    return byte_endpoint_validate_impl_v1(generation,binding,binding_bytes);
}
int64_t rt_process_byte_endpoint_state_v1(int64_t generation,const char* binding,int64_t binding_bytes) {
    return byte_endpoint_state_impl_v1(generation,binding,binding_bytes);
}
SplArray* rt_process_read_byte_endpoint_v1(int64_t generation,const char* binding,int64_t binding_bytes) {
    return byte_endpoint_read_impl_v1(generation,binding,binding_bytes);
}
SplArray* rt_process_close_byte_endpoint_v1(int64_t generation,const char* binding,int64_t binding_bytes) {
    return byte_endpoint_close_impl_v1(generation,binding,binding_bytes);
}

/* Revision barrier uses the canonical pipe slot and same write gate. Receipts
 * are allocated/prefilled before effects; every written integer is immediate. */
#define INPUT_IMMEDIATE_MAX_V1 INT64_C(1152921504606846975)
static int input_positive_v1(int64_t n){return n>0&&n<=INPUT_IMMEDIATE_MAX_V1;}
#if defined(__linux__)
static int input_now_v1(int64_t* out){
    struct timespec t;if(clock_gettime(CLOCK_MONOTONIC,&t)!=0||t.tv_sec<0||t.tv_nsec<0||t.tv_nsec>=1000000000L||
        (uint64_t)t.tv_sec>(uint64_t)INPUT_IMMEDIATE_MAX_V1/1000000000)return 0;
    int64_t n=(int64_t)t.tv_sec*1000000000+t.tv_nsec;
    if(!input_positive_v1(n))return 0;
    *out=n;
    return 1;
}
static int input_pair_v1(const char* t,int64_t tl,const char* n,int64_t nl){
    return byte_endpoint_binding_v1(t,tl)&&byte_endpoint_binding_v1(n,nl);
}
static int input_match_v1(struct RtProcSlot* s,const char* t,const char* n,int64_t r){
    return s->input_revision==r&&memcmp(s->input_target,t,64)==0&&memcmp(s->input_nonce,n,64)==0;
}
#endif
static SplArray* input_receipt_v1(int count){
#if defined(__linux__)
    if(!simple_local_unix_origin_v1())return NULL;
#endif
    return byte_endpoint_receipt_v1(count);
}
#define INPUT_REF_PASS pid,generation,root,root_bytes,identity,identity_bytes
/* Keep exported signatures explicit for the runtime ABI scanner. */
SplArray* rt_process_input_enable_v1(
        int64_t pid, int64_t generation, const char* root, int64_t root_bytes,
        const char* identity, int64_t identity_bytes){
    SplArray* a=input_receipt_v1(2);if(!a)return NULL;int status=-4;
#if defined(__linux__)
    status=byte_endpoint_lock_v1();if(!status){
        struct RtProcSlot* s=stream_action_locked_v2(INPUT_REF_PASS);
        if(!s)status=-2;
        else if(s->stdin_fd<0)status=-3;
        else{s->input_controlled=true;byte_endpoint_word_v1(a,1,1);}
        pthread_mutex_unlock(&s_proc_lock);
    }
#else
    (void)pid;(void)generation;(void)root;(void)root_bytes;(void)identity;(void)identity_bytes;
#endif
    byte_endpoint_word_v1(a,0,status);return a;
}
SplArray* rt_process_input_install_v1(
        int64_t pid, int64_t generation, const char* root, int64_t root_bytes,
        const char* identity, int64_t identity_bytes,
        const char* target,int64_t target_bytes,
        const char* nonce,int64_t nonce_bytes,int64_t revision,int64_t expires){
    SplArray* a=input_receipt_v1(2);if(!a)return NULL;int status=-4;
#if defined(__linux__)
    if(!input_pair_v1(target,target_bytes,nonce,nonce_bytes)||!input_positive_v1(revision)||!input_positive_v1(expires))status=-1;
    else if(!(status=byte_endpoint_lock_v1())){
        struct RtProcSlot* s=stream_action_locked_v2(INPUT_REF_PASS);int64_t now;
        if(!s)status=-2;
        else if(!s->input_controlled)status=-11;
        else if(!input_now_v1(&now))status=-16;
        else if(expires<=now)status=-14;
        else if(revision==s->input_revision){
            if(!s->input_active||!input_match_v1(s,target,nonce,revision)||s->input_expires!=expires)status=-13;
            else byte_endpoint_word_v1(a,1,1);
        }else if(revision<s->input_revision)status=-13;
        else{
            s->input_revision=revision;s->input_expires=expires;s->input_sequence=0;s->input_active=true;
            memcpy(s->input_target,target,64);memcpy(s->input_nonce,nonce,64);
            byte_endpoint_word_v1(a,1,1);
        }
        pthread_mutex_unlock(&s_proc_lock);
    }
#else
    (void)pid;(void)generation;(void)root;(void)root_bytes;(void)identity;(void)identity_bytes;
    (void)target;(void)target_bytes;(void)nonce;(void)nonce_bytes;(void)revision;(void)expires;
#endif
    byte_endpoint_word_v1(a,0,status);return a;
}
SplArray* rt_process_input_revoke_v1(
        int64_t pid, int64_t generation, const char* root, int64_t root_bytes,
        const char* identity, int64_t identity_bytes,
        const char* target,int64_t target_bytes,
        const char* nonce,int64_t nonce_bytes,int64_t revision){
    SplArray* a=input_receipt_v1(2);if(!a)return NULL;int status=-4;
#if defined(__linux__)
    if(!input_pair_v1(target,target_bytes,nonce,nonce_bytes)||!input_positive_v1(revision))status=-1;
    else if(!(status=byte_endpoint_lock_v1())){
        struct RtProcSlot* s=stream_action_locked_v2(INPUT_REF_PASS);
        if(!s)status=-2;else if(!s->input_controlled)status=-11;
        else if(!input_match_v1(s,target,nonce,revision))status=-13;
        else{s->input_active=false;byte_endpoint_word_v1(a,1,1);}
        pthread_mutex_unlock(&s_proc_lock);
    }
#else
    (void)pid;(void)generation;(void)root;(void)root_bytes;(void)identity;(void)identity_bytes;
    (void)target;(void)target_bytes;(void)nonce;(void)nonce_bytes;(void)revision;
#endif
    byte_endpoint_word_v1(a,0,status);return a;
}
SplArray* rt_process_input_state_v1(
        int64_t pid, int64_t generation, const char* root, int64_t root_bytes,
        const char* identity, int64_t identity_bytes){
    SplArray* a=input_receipt_v1(268);if(!a)return NULL;int status=-4;
#if defined(__linux__)
    status=byte_endpoint_lock_v1();if(!status){
        struct RtProcSlot* s=stream_action_locked_v2(INPUT_REF_PASS);
        if(!s)status=-2;
        else{
            int64_t w[11]={s->input_controlled,s->input_active,s->input_revision,s->input_expires,
                s->input_sequence,s->input_last_sequence,s->input_last_accepted,s->input_last_status,
                s->input_last_disposition,s->input_last_revision,s->input_last_expires};
            for(int i=0;i<11;i++)byte_endpoint_word_v1(a,i+1,w[i]);
            for(int i=0;i<64;i++){
                byte_endpoint_word_v1(a,12+i,(unsigned char)s->input_target[i]);
                byte_endpoint_word_v1(a,76+i,(unsigned char)s->input_nonce[i]);
                byte_endpoint_word_v1(a,140+i,(unsigned char)s->input_last_target[i]);
                byte_endpoint_word_v1(a,204+i,(unsigned char)s->input_last_nonce[i]);
            }
        }
        pthread_mutex_unlock(&s_proc_lock);
    }
#else
    (void)pid;(void)generation;(void)root;(void)root_bytes;(void)identity;(void)identity_bytes;
#endif
    byte_endpoint_word_v1(a,0,status);return a;
}
SplArray* rt_process_input_write_some_v1(
        int64_t pid, int64_t generation, const char* root, int64_t root_bytes,
        const char* identity, int64_t identity_bytes,
        const char* target,int64_t target_bytes,
        const char* nonce,int64_t nonce_bytes,int64_t revision,int64_t attempt,
        const char* data,int64_t data_bytes,int64_t offset,int64_t maximum){
    SplArray* a=input_receipt_v1(4);if(!a)return NULL;int status=-4;
    byte_endpoint_word_v1(a,2,input_positive_v1(attempt)?attempt:0);
#if defined(__linux__)
    if(!input_pair_v1(target,target_bytes,nonce,nonce_bytes)||!input_positive_v1(revision)||!input_positive_v1(attempt)||
        !data||data_bytes<0||offset<0||offset>data_bytes||maximum<1||maximum>4096)status=-1;
    else if(!(status=byte_endpoint_lock_v1())){
        struct RtProcSlot* s=stream_action_locked_v2(INPUT_REF_PASS);
        if(!s)status=-2;else if(!s->input_controlled)status=-11;else if(!s->input_active)status=-12;
        else if(!input_match_v1(s,target,nonce,revision))status=-13;
        else if(s->input_sequence>=INPUT_IMMEDIATE_MAX_V1||attempt!=s->input_sequence+1)status=-15;
        else if(s->stdin_fd<0)status=-3;
        else{
            sigset_t block,old,pending;int64_t now;
            sigemptyset(&block);sigaddset(&block,SIGPIPE);
            int mask_error=pthread_sigmask(SIG_BLOCK,&block,&old);
            if(mask_error)status=-17;
            else{
                bool restore_mask=true;
                if(sigpending(&pending)!=0)status=-17;
                else if(!input_now_v1(&now))status=-16;
                else if(now>=s->input_expires)status=-14;
                else{
                    /* Consume exact attempt immediately before ONE nonblocking write.
                     * Metadata checks, revoke and actual syscall share this gate. */
                    s->input_sequence=attempt;
                    int64_t count=data_bytes-offset;if(count>maximum)count=maximum;
                    ssize_t written=write(s->stdin_fd,data+offset,(size_t)count);
                    int error=written<0?errno:0;
                    int64_t accepted=written>=0?written:0;
                    status=error==0||error==EAGAIN||error==EWOULDBLOCK||error==EINTR?0:-3;
                    if(error==EPIPE&&sigismember(&pending,SIGPIPE)!=1){
                        struct timespec zero={0,0};
                        int drained=sigtimedwait(&block,NULL,&zero);
                        if(drained!=SIGPIPE&&!(drained<0&&errno==EAGAIN)){status=-17;restore_mask=false;}
                        /* On uncertain drain, keep SIGPIPE blocked rather than
                         * unmasking a possibly pending fatal signal. Report it. */
                    }
                    /* This syscall's count is known even if mask restoration fails. */
                    s->input_last_sequence=attempt;s->input_last_accepted=accepted;
                    s->input_last_disposition=1;s->input_last_status=status;
                    s->input_last_revision=revision;s->input_last_expires=s->input_expires;
                    memcpy(s->input_last_target,target,64);memcpy(s->input_last_nonce,nonce,64);
                    byte_endpoint_word_v1(a,1,1);byte_endpoint_word_v1(a,3,accepted);
                }
                if(!restore_mask||pthread_sigmask(SIG_SETMASK,&old,NULL)!=0){
                    status=-17;
                    if(s->input_last_revision==revision&&s->input_last_sequence==attempt&&s->input_sequence==attempt)
                        s->input_last_status=status;
                }
            }
        }
        pthread_mutex_unlock(&s_proc_lock);
    }
#else
    (void)pid;(void)generation;(void)root;(void)root_bytes;(void)identity;(void)identity_bytes;
    (void)target;(void)target_bytes;(void)nonce;(void)nonce_bytes;(void)revision;
    (void)data;(void)data_bytes;(void)offset;(void)maximum;
#endif
    byte_endpoint_word_v1(a,0,status);return a;
}
#undef INPUT_REF_PASS

#ifdef _WIN32
/* Text-ABI twin of rt_process_spawn_async_environment_v1 (ptr, len): same
 * private UTF-16 overlay and the same async registry consumed by wait/kill. */
int64_t simple_process_spawn_async_environment_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    if (!cmd || !*cmd) return PIPED_ENV_INVALID_V1;
    return rt_process_spawn_async_environment_v1(cmd, (uint64_t)strlen(cmd), args, environment, mode);
}
#endif

/* Public explicit-environment / bounded-readiness exports. The Rust piped
 * observer (src/compiler_rust/runtime/src/piped_process_observer.rs) supplies
 * the same names over the simple_* core contract when it is linked. */
#if !defined(SIMPLE_RUNTIME_RUST_PIPED_OBSERVER_V1)
int64_t rt_process_spawn_piped_environment_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    return simple_piped_owner_spawn_environment_v1(cmd, args, environment, mode);
}
int64_t rt_process_wait_readable_v1(int64_t pid, int64_t stream, int64_t timeout_ms) {
    return simple_piped_owner_wait_readable_v1(pid, stream, timeout_ms);
}
#endif
/* Both lanes own this name independently (the Rust runtime twin lives in
 * runtime/src/value/sffi/process_environment_v1.rs); it is not an observer. */
int64_t rt_process_spawn_async_env_v1(const char* cmd, SplArray* args,
        SplArray* environment, int64_t mode) {
    return simple_process_spawn_async_environment_v1(cmd, args, environment, mode);
}

/* ===== Split-stderr / byte-safe piped exports (C lane) =====
 * Rust twin: src/compiler_rust/runtime/src/piped_process_observer.rs, selected
 * with SIMPLE_RUNTIME_RUST_PIPED_OBSERVER_V1. Both lanes apply the same policy
 * over the simple_piped_owner_*_v1 hooks:
 *   - every read/write is one nonblocking step; no export ever parks, so a
 *     caller that polls stdout and stderr in turn (process_piped_pump_bytes_v1)
 *     cannot deadlock against a child filling the other pipe;
 *   - a byte read returns at most min(max_bytes, PIPED_BYTES_CAP_V1) bytes and
 *     an empty array when nothing is buffered (state tells EOF from "not yet");
 *   - a byte write takes [u8] at an explicit offset and returns the count
 *     accepted (0 = pipe full / overlapped write still pending), -1 on error.
 *     Retry a pending write with the same offset and max_bytes. */
#define PIPED_BYTES_CAP_V1 65536
#define PIPED_WRITE_CHUNK_V1 4096

SplArray* simple_piped_bytes_new_v1(const uint8_t* data, int64_t len) {
    if (len < 0 || (len > 0 && !data)) return NULL;
    SplArray* result = rt_byte_array_new_len((uint64_t)len);
    if (!result) return NULL;
    uint8_t* dest = (uint8_t*)(uintptr_t)rt_array_bytes_basis_ptr(result);
    if (len > 0) {
        if (!dest) return NULL;
        memcpy(dest, data, (size_t)len);
    }
    return result;
}

#if !defined(SIMPLE_RUNTIME_RUST_PIPED_OBSERVER_V1)
int64_t rt_process_spawn_piped_split_v1(const char* cmd, int64_t cmd_len, SplArray* args) {
    return simple_piped_owner_spawn_split_v1(cmd, cmd_len, args);
}

static SplArray* piped_read_bytes_export_v1(int64_t pid, int64_t stream, int64_t max_bytes) {
    uint8_t buffer[PIPED_BYTES_CAP_V1];
    int64_t cap = max_bytes <= 0 ? 0 : (max_bytes < PIPED_BYTES_CAP_V1 ? max_bytes : PIPED_BYTES_CAP_V1);
    int64_t count = pid > 0 && cap > 0 ? simple_piped_owner_read_v1(pid, stream, buffer, cap) : -1;
    return simple_piped_bytes_new_v1(buffer, count > 0 ? count : 0);
}
SplArray* rt_process_read_stdout_bytes_v1(int64_t pid, int64_t max_bytes) {
    return piped_read_bytes_export_v1(pid, 1, max_bytes);
}
SplArray* rt_process_read_stderr_bytes_v1(int64_t pid, int64_t max_bytes) {
    return piped_read_bytes_export_v1(pid, 2, max_bytes);
}
const char* rt_process_read_stderr(int64_t pid) {
    return simple_piped_owner_read_stderr_text_v1(pid);
}
int64_t rt_process_stderr_state_v1(int64_t pid) {
    return simple_piped_owner_stream_state_v1(pid, 2);
}

int64_t rt_process_write_stdin_bytes_some_v1(int64_t pid, SplArray* data, int64_t offset, int64_t max_bytes) {
    if (pid <= 0 || !data || offset < 0 || max_bytes <= 0) return -1;
    int64_t packed_len = rt_array_bytes_basis_len(data);
    if (packed_len >= 0) {
        /* Packed [u8]: hand the owner the live buffer and absolute offset so a
         * Windows overlapped retry is matched against the same bytes. */
        const uint8_t* bytes = (const uint8_t*)(uintptr_t)rt_array_bytes_basis_ptr(data);
        if (offset > packed_len) return -1;
        if (offset == packed_len) return 0;
        if (!bytes) return -1;
        return simple_piped_owner_write_v1(pid, bytes, packed_len, offset, max_bytes);
    }
    /* Boxed element array: copy one bounded chunk; values outside 0..255 are
     * refused rather than truncated. */
    int64_t total = rt_array_len(data);
    if (offset > total) return -1;
    if (offset == total) return 0;
    uint8_t chunk[PIPED_WRITE_CHUNK_V1];
    int64_t want = total - offset;
    if (want > max_bytes) want = max_bytes;
    if (want > PIPED_WRITE_CHUNK_V1) want = PIPED_WRITE_CHUNK_V1;
    for (int64_t i = 0; i < want; i++) {
        int64_t value = rt_value_as_int(rt_array_get(data, offset + i));
        if (value < 0 || value > 255) return -1;
        chunk[i] = (uint8_t)value;
    }
    return simple_piped_owner_write_v1(pid, chunk, want, 0, want);
}
int64_t rt_process_close_stdin_v1(int64_t pid) {
    return pid > 0 ? simple_piped_owner_close_stdin_v1(pid) : -1;
}
#endif /* C exports selected unless a bound Rust observer object is linked. */
