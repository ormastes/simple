/* Win32 process observation V4 provider selfcheck. Run from the repo root:
 *   CC=~/.simple/toolchains/llvm-mingw-*-ucrt-x86_64/bin/x86_64-w64-mingw32-clang
 *   $CC -O0 -Wall -Wextra -Isrc/runtime -Isrc/runtime/include \
 *     src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c \
 *     src/runtime/runtime_process_owned.c -o build/pov4w_selfcheck.exe
 *   build/pov4w_selfcheck.exe      -> "PASS: 0 failure(s)"
 * The test binary is also its own child (argv[1] = child mode). It covers:
 * capabilities, exe pin refusing write/delete/rename while the loader can
 * still start the pinned image, exact env + pinned cwd, frozen collect/ack
 * digest, ProcessGroup tree kill via the job at the execution deadline, and
 * leader-only deadline expiry. clang only (llvm-mingw UCRT). */
#if !defined(_WIN32)
#include <stdio.h>
int main(void) { puts("runtime_process_observation_v4_win32_selfcheck: SKIP (requires Windows)"); return 77; }
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include "../runtime.h"
#include <ctype.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- minimal SplArray runtime (same shape as the Darwin harness) ---- */
SplArray* rt_array_new(int64_t capacity) {
    SplArray* a = calloc(1, sizeof(*a));
    a->cap = capacity > 0 ? capacity : 1;
    a->items = calloc((size_t)a->cap, sizeof(*a->items));
    return a;
}
int64_t rt_array_len(SplArray* a) { return a ? a->len : -1; }
int64_t rt_array_get(SplArray* a, int64_t i) { return a && i >= 0 && i < a->len ? a->items[i].as_int : 0; }
int8_t rt_array_push(SplArray* a, int64_t v) {
    if (!a) return 0;
    if (a->len >= a->cap) {
        a->cap *= 2; a->items = realloc(a->items, (size_t)a->cap * sizeof(*a->items));
    }
    a->items[a->len++].as_int = v; return 1;
}
int8_t rt_array_set(SplArray* a, int64_t i, int64_t v) {
    if (!a || i < 0 || i >= a->len) return 0;
    a->items[i].as_int = v; return 1;
}
void rt_array_free(SplArray* a) { if (a) { free(a->items); free(a); } }
int64_t rt_value_int(int64_t v) { return v; }
int64_t rt_value_as_int(int64_t v) { return v; }
int64_t rt_array_bytes_validate(int64_t value) {
    SplArray* a = (SplArray*)(uintptr_t)value;
    if (!a) return -1;
    for (int64_t i = 0; i < a->len; i++) if (a->items[i].as_int < 0 || a->items[i].as_int > 255) return -1;
    return a->len;
}
int64_t rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t cap) {
    int64_t n = rt_array_bytes_validate(value);
    if (n < 0 || n > cap) return -1;
    SplArray* a = (SplArray*)(uintptr_t)value;
    for (int64_t i = 0; i < n; i++) out[i] = (uint8_t)a->items[i].as_int;
    return n;
}

/* Referenced by other owned families in the same TU; unused by V4. */
int64_t rt_free_deep(int64_t v) { (void)v; return 1; }
int64_t rt_string_len(int64_t v) { (void)v; return -1; }
const uint8_t* rt_string_data(int64_t v) { (void)v; return NULL; }
int64_t rt_string_new(const uint8_t* b, uint64_t n) { (void)b; (void)n; return 0; }
int64_t rt_tuple_new(int64_t n) { (void)n; return 0; }
int8_t rt_tuple_set(int64_t t, int64_t i, int64_t v) { (void)t; (void)i; (void)v; return 0; }

static int failures;
#define CHECK(c) do { if (!(c)) { failures++; printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); } } while (0)

/* ---- child modes ---- */
static int child(int argc, char** argv) {
    if (!strcmp(argv[1], "out")) {
        char cwd[MAX_PATH]; GetCurrentDirectoryA(MAX_PATH, cwd);
        const char* v = getenv("POV4W_TEST");
        printf("env=%s path=%s cwd=%s\n", v ? v : "(none)", getenv("PATH") ? "set" : "unset", cwd);
        fprintf(stderr, "err-line\n");
        return 7;
    }
    if (!strcmp(argv[1], "sleep")) { Sleep(60000); return 0; }
    if (!strcmp(argv[1], "tree") && argc > 2) {
        STARTUPINFOA si; PROCESS_INFORMATION pi; memset(&si, 0, sizeof(si)); si.cb = sizeof(si);
        char cmd[MAX_PATH * 2]; snprintf(cmd, sizeof(cmd), "\"%s\" sleep", argv[2]);
        if (!CreateProcessA(argv[2], cmd, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) return 3;
        printf("grandchild=%lu\n", (unsigned long)pi.dwProcessId); fflush(stdout);
        Sleep(60000); return 0;
    }
    return 2;
}

/* ---- request codec ---- */
typedef struct Buf { uint8_t* b; size_t n, cap; } Buf;
static void put(Buf* o, const void* p, size_t n) {
    if (o->n + n > o->cap) { o->cap = (o->n + n) * 2 + 64; o->b = realloc(o->b, o->cap); }
    memcpy(o->b + o->n, p, n); o->n += n;
}
static void u64(Buf* o, uint64_t v) { uint8_t b[8]; for (int i = 0; i < 8; i++) b[i] = (uint8_t)(v >> (8 * i)); put(o, b, 8); }
static void text(Buf* o, const char* s) { u64(o, strlen(s)); put(o, s, strlen(s)); }

static SplArray* bytes_value(const uint8_t* b, size_t n) {
    SplArray* a = rt_array_new((int64_t)n);
    for (size_t i = 0; i < n; i++) rt_array_push(a, b[i]);
    return a;
}
static void digest_of(SplArray* v, uint8_t out[32]) { CHECK(rt_array_bytes_copy_checked((int64_t)(uintptr_t)v, out, 32) == 32); }

static SplArray* request(int64_t exe, const uint8_t exe_digest[32], const char* cwd, int64_t cwd_pin,
                         const uint8_t cwd_digest[32], uint64_t wall_ns, uint64_t descendant,
                         int argc, const char** argv, const char* env_value) {
    Buf o = {0};
    put(&o, "POV4REQ", 8);
    u64(&o, 1); u64(&o, 1); u64(&o, wall_ns); u64(&o, 50000000); u64(&o, 2000000000);
    u64(&o, 65536); u64(&o, 65536); u64(&o, 0); u64(&o, 1); u64(&o, descendant); u64(&o, 10000000);
    u64(&o, (uint64_t)exe); put(&o, exe_digest, 32);
    text(&o, cwd); text(&o, cwd); u64(&o, (uint64_t)cwd_pin); put(&o, cwd_digest, 32);
    u64(&o, (uint64_t)argc); for (int i = 0; i < argc; i++) text(&o, argv[i]);
    if (env_value) { u64(&o, 1); text(&o, "POV4W_TEST"); text(&o, env_value); } else u64(&o, 0);
    SplArray* v = bytes_value(o.b, o.n); free(o.b); return v;
}

static int64_t w(SplArray* t, int i) { return rt_array_get((SplArray*)(uintptr_t)rt_array_get(t, 3), i); }
static SplArray* part(SplArray* t, int i) { return (SplArray*)(uintptr_t)rt_array_get(t, i); }
static void text_of(SplArray* a, char* out, size_t cap) {
    size_t n = (size_t)rt_array_len(a); if (n >= cap) n = cap - 1;
    for (size_t i = 0; i < n; i++) out[i] = (char)rt_array_get(a, (int64_t)i);
    out[n] = 0;
}
static void slash(char* s) { for (; *s; s++) if (*s == '\\') *s = '/'; }

int main(int argc, char** argv) {
    if (argc > 1) return child(argc, argv);
    setvbuf(stdout, NULL, _IONBF, 0);

    /* Capabilities: exactly the Win32 set; every monitor-group gap closed. */
    SplArray* caps = rt_process_observation_v4_capabilities_value();
    CHECK(rt_array_len(caps) == 8 && rt_array_get(caps, 0) == 4 && rt_array_get(caps, 2) == 1 && rt_array_get(caps, 7) == 0);
    int64_t bits = rt_array_get(caps, 3);
    CHECK(bits == (2 | 8 | 16 | 32 | 128 | 256 | 2048 | 4096 | 8192));
    CHECK((bits & (1 | 4 | 64)) == 0); /* no sealed memfd, ptrace or RLIMIT_AS */

    /* Workspace: tmp/pov4w-<pid>/{child.exe, cwd/} */
    char tmp[MAX_PATH], root[MAX_PATH], exe[MAX_PATH], cwd_dir[MAX_PATH], self[MAX_PATH];
    GetTempPathA(MAX_PATH, tmp);
    snprintf(root, sizeof(root), "%spov4w-%lu", tmp, GetCurrentProcessId());
    CreateDirectoryA(root, NULL);
    snprintf(cwd_dir, sizeof(cwd_dir), "%s\\cwd", root); CreateDirectoryA(cwd_dir, NULL);
    snprintf(exe, sizeof(exe), "%s\\child.exe", root);
    GetModuleFileNameA(NULL, self, MAX_PATH);
    CHECK(CopyFileA(self, exe, FALSE));
    /* Canonical native form: final path, forward slashes, "\\?\" stripped. */
    char canon_cwd[MAX_PATH], canon_exe[MAX_PATH];
    HANDLE h = CreateFileA(cwd_dir, FILE_READ_ATTRIBUTES, 7, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    GetFinalPathNameByHandleA(h, canon_cwd, MAX_PATH, 0); CloseHandle(h);
    memmove(canon_cwd, canon_cwd + 4, strlen(canon_cwd + 4) + 1); slash(canon_cwd);
    canon_cwd[0] = (char)tolower(canon_cwd[0]);
    h = CreateFileA(exe, FILE_READ_ATTRIBUTES, 7, NULL, OPEN_EXISTING, 0, NULL);
    GetFinalPathNameByHandleA(h, canon_exe, MAX_PATH, 0); CloseHandle(h);
    memmove(canon_exe, canon_exe + 4, strlen(canon_exe + 4) + 1); slash(canon_exe);

    /* Executable pin: no write, delete or rename while pinned. */
    int64_t pin = rt_process_pin_executable_owned_value((const uint8_t*)canon_exe, strlen(canon_exe));
    CHECK(pin > 0);
    HANDLE wr = CreateFileA(exe, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, 0, NULL);
    CHECK(wr == INVALID_HANDLE_VALUE && GetLastError() == ERROR_SHARING_VIOLATION);
    if (wr != INVALID_HANDLE_VALUE) CloseHandle(wr);
    CHECK(!DeleteFileA(exe));
    char moved[MAX_PATH]; snprintf(moved, sizeof(moved), "%s\\moved.exe", root);
    CHECK(!MoveFileA(exe, moved));
    char root_moved[MAX_PATH]; snprintf(root_moved, sizeof(root_moved), "%s-moved", root);
    CHECK(!MoveFileA(root, root_moved)); /* ancestors held: the path cannot be redirected */
    uint8_t exe_digest[32];
    SplArray* d = rt_process_pinned_executable_sha256_value(pin); CHECK(d != NULL); digest_of(d, exe_digest);

    /* Cwd pin: digest present; the pinned directory cannot be removed/renamed. */
    int64_t cwd_pin = rt_process_observation_v4_pin_cwd_value(canon_cwd, strlen(canon_cwd));
    CHECK(cwd_pin > 0);
    uint8_t cwd_digest[32]; digest_of(rt_process_observation_v4_cwd_digest_value(cwd_pin), cwd_digest);
    char cwd_moved[MAX_PATH]; snprintf(cwd_moved, sizeof(cwd_moved), "%s\\cwd2", root);
    CHECK(!MoveFileA(cwd_dir, cwd_moved));
    CHECK(rt_process_observation_v4_pin_cwd_value("/not/a/drive", 12) == 0);

    /* 1. Ticket lifecycle: exact env, pinned cwd, exit code, frozen + ack. */
    {
        const char* av[] = {canon_exe, "out"};
        SplArray* req = request(pin, exe_digest, canon_cwd, cwd_pin, cwd_digest, 5000000000ULL, 2, 2, av, "exact");
        SplArray* t = rt_process_observation_v4_start_pinned_value(pin, cwd_pin, req);
        CHECK(t && w(t, 3) == 1 && w(t, 15) > 0 && (w(t, 9) & 2) && w(t, 22) >= w(t, 21));
        SplArray* ticket = rt_array_new(5);
        rt_array_push(ticket, 4);
        for (int i = 4; i <= 7; i++) rt_array_push(ticket, w(t, i));
        SplArray* frozen = NULL;
        for (int turn = 0; turn < 200 && !frozen; turn++) {
            SplArray* r = rt_process_observation_v4_collect_value(ticket, 50000000);
            if (r && w(r, 1) == 2) frozen = r;
        }
        CHECK(frozen != NULL);
        if (frozen) {
            char out[512]; text_of(part(frozen, 0), out, sizeof(out));
            CHECK(strstr(out, "env=exact path=unset") != NULL);
            CHECK(strstr(out, "\\cwd") != NULL);
            char err[64]; text_of(part(frozen, 1), err, sizeof(err));
            CHECK(strstr(err, "err-line") != NULL);
            CHECK(w(frozen, 17) == 7 && w(frozen, 47) == 1 && w(frozen, 48) == 1 && w(frozen, 24) >= 0);
            CHECK(w(frozen, 3) == 2 && w(frozen, 8) == 7 && (w(frozen, 9) & 128) && rt_array_len(part(frozen, 2)) == 32);
            CHECK(w(frozen, 53) == w(frozen, 52) && w(frozen, 49) == 2 && w(frozen, 54) == 2);
            CHECK(w(frozen, 38) == w(frozen, 36) + w(frozen, 37) && (w(frozen, 9) & 8));
            SplArray* bad = bytes_value((const uint8_t*)"0123456789abcdef0123456789abcdef", 32);
            SplArray* rej = rt_process_observation_v4_ack_collect_value(ticket, bad);
            CHECK(rej && w(rej, 3) == 3);
            SplArray* ack = rt_process_observation_v4_ack_collect_value(ticket, part(frozen, 2));
            CHECK(ack && w(ack, 1) == 3 && w(ack, 8) == 8);
            SplArray* gone = rt_process_observation_v4_poll_value(ticket, 0);
            CHECK(gone && w(gone, 3) == 3); /* slot released after ack */
        }
    }

    /* 2. ProcessGroup tree kill via job at the execution deadline (reserved API). */
    {
        const char* av[] = {canon_exe, "tree", canon_exe};
        SplArray* req = request(pin, exe_digest, canon_cwd, cwd_pin, cwd_digest, 400000000ULL, 2, 3, av, "tree");
        int64_t token = rt_process_observation_v4_reserve_value();
        CHECK(token > 0);
        CHECK(rt_process_observation_v4_reserved_start_pinned_value(token, pin, cwd_pin, req) == 1);
        CHECK(rt_process_observation_v4_reserved_state_value(token) == 4);
        CHECK(rt_process_observation_v4_reserved_start_pinned_value(token, pin, cwd_pin, req) == -EALREADY);
        SplArray* frozen = NULL; unsigned long grandchild = 0;
        for (int turn = 0; turn < 200 && !frozen; turn++) {
            SplArray* r = rt_process_observation_v4_reserved_observe_value(token, 50000000, 0);
            if (r && w(r, 1) == 2) frozen = r;
        }
        CHECK(frozen != NULL);
        if (frozen) {
            char out[256]; text_of(part(frozen, 0), out, sizeof(out));
            CHECK(sscanf(out, "grandchild=%lu", &grandchild) == 1);
            CHECK(w(frozen, 10) == 2 && w(frozen, 11) == 7); /* EXECUTION / EXEC_DEADLINE */
            CHECK(w(frozen, 28) == 1 && w(frozen, 29) == 1 && w(frozen, 48) == 1 && w(frozen, 46) == 1);
            CHECK(w(frozen, 24) >= w(frozen, 25));
            HANDLE g = grandchild ? OpenProcess(SYNCHRONIZE, FALSE, (DWORD)grandchild) : NULL;
            CHECK(!g || WaitForSingleObject(g, 0) == WAIT_OBJECT_0); /* grandchild retired with the job */
            if (g) CloseHandle(g);
            CHECK(rt_process_observation_v4_reserved_confirm_release_value(token) == -EBUSY);
            CHECK(rt_process_observation_v4_reserved_ack_value(token, part(frozen, 2)) != NULL);
            CHECK(rt_process_observation_v4_reserved_state_value(token) == 5);
            CHECK(rt_process_observation_v4_reserved_confirm_release_value(token) == 1);
        }
    }

    /* 3. Leader-only deadline expiry, then cancel path through abandon. */
    {
        const char* av[] = {canon_exe, "sleep"};
        SplArray* req = request(pin, exe_digest, canon_cwd, cwd_pin, cwd_digest, 200000000ULL, 1, 2, av, NULL);
        int64_t token = rt_process_observation_v4_reserve_value();
        CHECK(rt_process_observation_v4_reserved_start_pinned_value(token, pin, cwd_pin, req) == 1);
        SplArray* frozen = NULL;
        for (int turn = 0; turn < 200 && !frozen; turn++) {
            SplArray* r = rt_process_observation_v4_reserved_observe_value(token, 50000000, 0);
            if (r && w(r, 1) == 2) frozen = r;
        }
        CHECK(frozen && w(frozen, 12) == ETIMEDOUT && w(frozen, 47) == 1 && w(frozen, 48) == 0 && w(frozen, 46) == 0);
        CHECK(rt_process_observation_v4_reserved_abandon_value(token) == 1);
        /* Abandon of a live child: job kill. */
        token = rt_process_observation_v4_reserve_value();
        SplArray* req2 = request(pin, exe_digest, canon_cwd, cwd_pin, cwd_digest, 0, 2, 2, av, NULL);
        CHECK(rt_process_observation_v4_reserved_start_pinned_value(token, pin, cwd_pin, req2) == 1);
        SplArray* r = rt_process_observation_v4_reserved_observe_value(token, 1000000, 0);
        int64_t pid = r ? w(r, 15) : 0;
        CHECK(rt_process_observation_v4_reserved_abandon_value(token) == 1);
        HANDLE p = pid ? OpenProcess(SYNCHRONIZE, FALSE, (DWORD)pid) : NULL;
        CHECK(!p || WaitForSingleObject(p, 0) == WAIT_OBJECT_0);
        if (p) CloseHandle(p);
    }

    /* 4. Binding mismatch: wrong executable digest is rejected, no child. */
    {
        uint8_t wrong[32]; memcpy(wrong, exe_digest, 32); wrong[0] ^= 1;
        const char* av[] = {canon_exe, "out"};
        SplArray* req = request(pin, wrong, canon_cwd, cwd_pin, cwd_digest, 1000000000ULL, 2, 2, av, NULL);
        SplArray* t = rt_process_observation_v4_start_pinned_value(pin, cwd_pin, req);
        CHECK(t && w(t, 3) == 3 && w(t, 11) == 11 && w(t, 15) == 0);
    }

    /* Release pins: the file becomes deletable again. */
    CHECK(rt_process_observation_v4_close_cwd_value(cwd_pin) == 1);
    CHECK(rt_process_close_pinned_executable_owned_value(pin) == 1);
    CHECK(DeleteFileA(exe));
    RemoveDirectoryA(cwd_dir); RemoveDirectoryA(root);
    printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
}
#endif
