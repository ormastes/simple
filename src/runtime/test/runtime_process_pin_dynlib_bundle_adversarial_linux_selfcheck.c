/* Adversarial acceptance suite for pinning a dynlib Stage 3 compiler bundle
 * (thin executable + private libsimple-*.so, resolved through an
 * `$ORIGIN:$ORIGIN/lib` RUNPATH) so HIR shard workers can be spawned from it.
 *
 * Bug: doc/08_tracking/bug/p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29.md
 * The pin under test lives in runtime_process_owned.c (rt_process_pin_executable,
 * hal_pinnable_elf_fd, hal_elf64_loader_closure_ok). This file does not
 * implement the pin; it states what a correct bundle pin must do, so a pin
 * that is weakened to "just allow RUNPATH" cannot land green.
 *
 * Every fixture is built at run time in a private mkdtemp directory with
 * clang + lld (`$SIMPLE_PIN_TEST_CC`, default `clang`; never gcc). The bundle
 * mirrors the real P3a artifact (`build/phase3-a/`): executable `simple` with
 * RUNPATH [$ORIGIN:$ORIGIN/lib], NEEDED libpina.so (bundle, lib/), libm.so.6,
 * libc.so.6; lib/libpina.so NEEDs lib/libpinb.so, both with the same RUNPATH.
 * Each refuse fixture is a one-delta mutation of the accept bundle.
 *
 * Pin, digest and launch go through the three adapter functions below. If
 * the bundle pin gets a new entry point, retarget the ADAPTERS, never the
 * assertions. Launch uses the runtime's own owned V3 start path
 * (rt_process_owned_v3_start_pinned_value), the one HIR workers use.
 *
 * MUST ACCEPT
 *   A1  the unmodified bundle pins, and a pinned launch loads the BUNDLE libs
 *   A2  the same bundle copied to another directory pins to the same digest
 *       and runs (content-pinned, not path-pinned)
 *   A3  one-binary dynamic image (this test binary, no RUNPATH): pins, its
 *       digest is SHA-256 of the file bytes, launch runs   (unchanged contract)
 *   A4  static executable: pins, digest is SHA-256 of the file, launch runs
 * MUST REFUSE (refuse = pin refused, launch refused, or the attack observably
 * has no effect on the launched worker)
 *   R1  a bundle .so swapped BEFORE the pin, same soname: the pin must refuse
 *       or its digest must differ from the unmodified bundle's. The HIR owner
 *       compares the pin digest with producer_digest (worker_hir_owner_v1.spl),
 *       so a digest blind to the libraries would admit the swap.
 *   R2  a bundle .so swapped or deleted AFTER the pin: the worker must still
 *       run the pinned bytes (marker A1/B1), never the new file
 *   R3  an extra libm.so.6 injected next to the exe ($ORIGIN shadows the
 *       system soname), before and after the pin: the injected constructor
 *       must never run in a pinned worker (control: it DOES run on direct exec)
 *   R4  RUNPATH outside the exe's real directory: absolute path,
 *       `$ORIGIN/../x`, and a bundle .so whose own RUNPATH is absolute
 *   R5  a symlinked exe whose real directory differs, with decoy same-soname
 *       libs beside the link: the decoys must never load
 *   R6  LD_LIBRARY_PATH / LD_PRELOAD in the launching environment: the
 *       predicate refuses them, and a pinned worker never inherits them
 *   R7  a bundle soname that also exists on the system (libz.so.1): deleting
 *       the bundle copy after the pin must not fall through to the system lib
 *   R8  a static exe whose bytes changed: the new pin's digest differs, and a
 *       change after the pin does not reach the pinned worker
 *
 * Vacuity: while the accept control A1 does not pin, every refuse outcome
 * that is "pin refused" proves nothing about the bundle pin; those lines are
 * labelled VACUOUS. Expected today (2026-11-29, before the bundle pin): A1 and
 * A2 FAIL (blanket DT_RUNPATH refusal), A3/A4/R6/R8 pass for real, the bundle
 * refuse cases pass VACUOUSLY; exit 1.
 *
 * Run from the repository root (Linux; dynamic, not -static):
 *   clang -std=gnu11 -O0 -pthread -fuse-ld=lld \
 *     src/runtime/test/runtime_process_pin_dynlib_bundle_adversarial_linux_selfcheck.c \
 *     src/runtime/runtime_process_tree.c \
 *     -o "$T/pin-dynlib" && TMPDIR="$T" "$T/pin-dynlib"
 * Not wired into any gate (neither is the sibling
 * runtime_process_pin_dynamic_elf_linux_selfcheck.c). */
#if !defined(__linux__)
#include <stdio.h>
int main(void) { puts("runtime_process_pin_dynlib_bundle_adversarial_linux_selfcheck: SKIP (requires Linux)"); return 77; }
#else
#define _GNU_SOURCE
#include "../runtime.h"
#include <assert.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

extern char** environ;

/* ---- link stubs (the pin and owned V3 paths use only arrays and text) ---- */
typedef struct TestText { int64_t handle; uint8_t* bytes; int64_t length; } TestText;
static TestText texts[256];
static int text_count;
static int64_t text_of(const char* s) {
    size_t length = strlen(s);
    assert(text_count < 256);
    uint8_t* copy = malloc(length + 1); assert(copy); memcpy(copy, s, length + 1);
    int64_t handle = 0x910000 + text_count;
    texts[text_count++] = (TestText){handle, copy, (int64_t)length};
    return handle;
}
int64_t rt_string_len(int64_t value) {
    for (int i = 0; i < text_count; i++) if (texts[i].handle == value) return texts[i].length;
    return -1;
}
const uint8_t* rt_string_data(int64_t value) {
    for (int i = 0; i < text_count; i++) if (texts[i].handle == value) return texts[i].bytes;
    return NULL;
}
int64_t rt_string_new(const uint8_t* bytes, uint64_t length) {
    char buf[256]; size_t n = length < sizeof(buf) - 1 ? (size_t)length : sizeof(buf) - 1;
    if (bytes) memcpy(buf, bytes, n);
    buf[n] = '\0';
    return text_of(buf);
}
SplArray* rt_array_new(int64_t capacity) {
    SplArray* a = calloc(1, sizeof(*a)); assert(a);
    a->cap = capacity > 0 ? capacity : 1;
    a->items = calloc((size_t)a->cap, sizeof(*a->items)); assert(a->items);
    return a;
}
int64_t rt_array_len(SplArray* a) { return a ? a->len : -1; }
int64_t rt_array_get(SplArray* a, int64_t i) { return a && i >= 0 && i < a->len ? a->items[i].as_int : 0; }
int8_t rt_array_push(SplArray* a, int64_t value) {
    if (!a) return 0;
    if (a->len >= a->cap) {
        int64_t cap = a->cap * 2;
        SplValue* items = realloc(a->items, (size_t)cap * sizeof(*items));
        if (!items) return 0;
        a->items = items; a->cap = cap;
    }
    a->items[a->len++].as_int = value; return 1;
}
int8_t rt_array_set(SplArray* a, int64_t i, int64_t value) {
    if (!a || i < 0 || i >= a->len) return 0;
    a->items[i].as_int = value; return 1;
}
void rt_array_free(SplArray* a) { if (a) { free(a->items); free(a); } }
int64_t rt_value_int(int64_t value) { return value; }
int64_t rt_value_as_int(int64_t value) { return value; }
int64_t rt_value_bool(int64_t value) { return value ? 1 : 0; }
int8_t rt_value_is_int(int64_t value) { (void)value; return 1; }
int64_t rt_tuple_new(int64_t len) { return (int64_t)(uintptr_t)rt_array_new(len); }
int8_t rt_tuple_set(int64_t tuple, int64_t index, int64_t value) { return rt_array_set((SplArray*)(uintptr_t)tuple, index, value); }
void* rt_alloc(int64_t size) { return size > 0 ? calloc(1, (size_t)size) : NULL; }
void rt_free(void* value) { free(value); }
int64_t rt_free_deep(int64_t value) { (void)value; return 1; }
int64_t rt_array_get_text(SplArray* array, int64_t idx) { return rt_array_get(array, idx); }
int64_t rt_array_bytes_validate(int64_t value) {
    SplArray* a = (SplArray*)(uintptr_t)value;
    if (!a || a->len < 0) return -1;
    for (int64_t i = 0; i < a->len; i++) if (rt_array_get(a, i) < 0 || rt_array_get(a, i) > 255) return -1;
    return a->len;
}
int64_t rt_array_bytes_copy_checked(int64_t value, uint8_t* out, int64_t cap) {
    int64_t n = rt_array_bytes_validate(value);
    if (n < 0 || n > cap || (n && !out)) return -1;
    SplArray* a = (SplArray*)(uintptr_t)value;
    for (int64_t i = 0; i < n; i++) out[i] = (uint8_t)rt_array_get(a, i);
    return n;
}
SplArray* rt_byte_array_new_len(uint64_t len) {
    SplArray* a = rt_array_new((int64_t)len);
    for (uint64_t i = 0; i < len; i++) rt_array_push(a, 0);
    return a;
}
int64_t rt_array_bytes_basis_len(SplArray* array) { (void)array; return -1; }
int64_t rt_array_bytes_basis_ptr(SplArray* array) { (void)array; return 0; }
void rt_fork_child_exit(int64_t exit_code) { _exit((int)exit_code); }
int64_t rt_fork_child_setup(void) { return -1; }
int64_t rt_fork_parent_peak_rss_bytes(void) { return 0; }
bool rt_fork_parent_signaled(void) { return false; }
const char* rt_fork_parent_stderr(void) { return ""; }
const char* rt_fork_parent_stdout(void) { return ""; }
bool rt_fork_parent_timed_out(void) { return false; }
int64_t rt_fork_parent_wait(int64_t child_pid, int64_t timeout_ms) { (void)child_pid; (void)timeout_ms; return -1; }
int64_t rt_fork_parent_wait_bounded(int64_t child_pid, int64_t timeout_ms, uint64_t max_output_bytes) {
    (void)child_pid; (void)timeout_ms; (void)max_output_bytes; return -1; }
int64_t rt_fork_parent_user_cpu_micros(void) { return 0; }
int64_t rt_fork_parent_system_cpu_micros(void) { return 0; }
int64_t simple_fork_child_setup_capture_v2(int64_t expires_at_unix_ms, int status_pipe[2]) {
    (void)expires_at_unix_ms; (void)status_pipe; return -1; }
int64_t simple_fork_parent_capture_flags_v1(void) { return 0; }
void simple_fork_parent_capture_lengths(uint64_t* out, uint64_t* err) { if (out) *out = 0; if (err) *err = 0; }
void simple_fork_parent_capture_release_v1(void) {}
int64_t simple_fork_parent_wait_bounded_bytes(int64_t child_pid, int64_t timeout_ms, uint64_t max_output_bytes) {
    (void)child_pid; (void)timeout_ms; (void)max_output_bytes; return -1; }
int simple_local_unix_origin_v1(void) { return 0; }
int simple_process_launch_admission_check_v1(int64_t expires_at_unix_ms) { (void)expires_at_unix_ms; return 0; }

#include "../runtime_process.c"
#include "../runtime_process_owned.c"

static int failures = 0, checks = 0, vacuous = 0;
static int bundle_accept_pins = 0; /* set by A1; drives VACUOUS labelling */
#define CHECK(cond, what) do { checks++; if (!(cond)) { fprintf(stderr, "FAIL: %s\n", what); failures++; } \
    else printf("ok: %s\n", what); } while (0)

/* ---- ADAPTERS: retarget these, not the assertions ---- */
static int64_t pin_adapter(const char* canonical_path) { return rt_process_pin_executable_owned(canonical_path); }
static void unpin_adapter(int64_t handle) { if (handle > 0) (void)rt_process_close_pinned_executable_owned(handle); }
static int digest_adapter(int64_t handle, uint8_t out[32]) {
    SplArray* d = rt_process_pinned_executable_sha256_value(handle);
    int ok = d && rt_array_len(d) == 32;
    for (int i = 0; ok && i < 32; i++) out[i] = (uint8_t)rt_array_get(d, i);
    if (d) rt_array_free(d);
    return ok;
}
/* Returns the child exit code, or -1000 when the launch itself was refused.
 * stdout is captured into out. */
static int launch_adapter(int64_t handle, const char* arg, char* out, size_t cap) {
    out[0] = '\0';
    SplArray* args = rt_array_new(1);
    if (arg) rt_array_push(args, text_of(arg));
    SplArray* input = rt_array_new(1);
    SplArray* start = rt_process_owned_v3_start_pinned_value(handle, args, input, 5000, 20, 8192);
    if (!start || rt_array_get(start, 0) <= 0 || rt_array_get(start, 2) != 1) return -1000;
    int64_t process = rt_array_get(start, 0);
    size_t used = 0; int terminal = 0, drained = 0;
    for (int attempt = 0; attempt < 400 && drained < 3; attempt++) {
        SplArray* poll = rt_process_owned_v3_poll_value(process, 20, 4096, 4096);
        if (!poll || rt_array_len(poll) < 3) break;
        SplArray* o = (SplArray*)(uintptr_t)rt_array_get(poll, 0);
        SplArray* receipt = (SplArray*)(uintptr_t)rt_array_get(poll, 2);
        int64_t n = rt_array_len(o);
        for (int64_t i = 0; i < n && used + 1 < cap; i++) out[used++] = (char)rt_array_get(o, i);
        out[used] = '\0';
        if (rt_array_len(receipt) > 2 && rt_array_get(receipt, 2)) terminal = 1;
        if (terminal) drained = n > 0 ? 0 : drained + 1;
    }
    SplArray* result = rt_process_owned_v3_collect_value(process);
    return result && rt_array_len(result) > 1 ? (int)rt_array_get(result, 1) : -999;
}

/* ---- fixture plumbing ---- */
static char scratch[PATH_MAX / 2];
static char self_path[PATH_MAX];
static const char* cc_path(void) {
    const char* cc = getenv("SIMPLE_PIN_TEST_CC");
    return cc && *cc ? cc : "clang";
}
static int run_argv(char* const argv[]) {
    pid_t pid;
    if (posix_spawnp(&pid, argv[0], NULL, NULL, argv, environ) != 0) return -1;
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) return -1;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}
static int sh(const char* fmt, ...) __attribute__((format(printf, 1, 2)));
static int sh(const char* fmt, ...) {
    char cmd[8192];
    va_list ap; va_start(ap, fmt); vsnprintf(cmd, sizeof(cmd), fmt, ap); va_end(ap);
    char* const argv[] = {(char*)"/bin/sh", (char*)"-c", cmd, NULL};
    int rc = run_argv(argv);
    if (rc != 0) fprintf(stderr, "fixture command failed (rc=%d): %s\n", rc, cmd);
    return rc == 0;
}
/* Direct (unpinned) exec of a path, capturing stdout: the fixture-potency
 * control. */
static int run_direct(const char* path, char* out, size_t cap) {
    int p[2]; if (pipe(p) != 0) return -1;
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        close(p[0]); dup2(p[1], STDOUT_FILENO);
        char* const argv[] = {(char*)path, NULL};
        char* const envp[] = {(char*)"PATH=/nonexistent", NULL};
        execve(path, argv, envp); _exit(127);
    }
    close(p[1]);
    size_t used = 0; ssize_t n;
    while ((n = read(p[0], out + used, cap - 1 - used)) > 0) { used += (size_t)n; if (used + 1 >= cap) break; }
    out[used] = '\0'; close(p[0]);
    int status = 0; waitpid(pid, &status, 0);
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}
static int write_file(const char* path, const char* text) {
    FILE* f = fopen(path, "w"); if (!f) return 0;
    int ok = fputs(text, f) >= 0; return fclose(f) == 0 && ok;
}
static int sha256_path(const char* path, uint8_t out[32]) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return 0;
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= 0) { close(fd); return 0; }
    uint8_t* bytes = malloc((size_t)st.st_size);
    off_t got = 0;
    while (bytes && got < st.st_size) {
        ssize_t n = read(fd, bytes + got, (size_t)(st.st_size - got));
        if (n <= 0) break;
        got += n;
    }
    close(fd);
    if (!bytes || got != st.st_size) { free(bytes); return 0; }
    owned_sha256(bytes, (size_t)st.st_size, out);
    free(bytes); return 1;
}

static const char* probe_src =
    "#include <stdio.h>\n#include <stdlib.h>\n#include <math.h>\n"
    "extern const char* pina_marker(void);\n"
    "int main(void){ volatile double x = 0.0; const char* lp = getenv(\"LD_LIBRARY_PATH\");\n"
    " const char* pre = getenv(\"LD_PRELOAD\");\n"
    " printf(\"PROBE lib=%s m=%d ldlp=%s ldpre=%s\\n\", pina_marker(), (int)cos(x), lp ? lp : \"-\", pre ? pre : \"-\");\n"
    " return 0; }\n";
static const char* pina_src =
    "#include <stdio.h>\nextern const char* pinb_marker(void);\nstatic char buf[64];\n"
    "const char* pina_marker(void){ snprintf(buf, sizeof buf, \"%s+%s\", MARK_A, pinb_marker()); return buf; }\n";
static const char* pinb_src = "const char* pinb_marker(void){ return MARK_B; }\n";
/* Shadows a system soname; its constructor is the observable attack. */
static const char* inject_src =
    "#include <unistd.h>\n__attribute__((constructor)) static void hit(void){ write(1, \"INJECTED\\n\", 9); }\n"
    "double cos(double x){ (void)x; return 42.0; }\n";
static const char* preload_src =
    "#include <unistd.h>\n__attribute__((constructor)) static void hit(void){ write(1, \"PRELOADED\\n\", 10); }\n";
static const char* static_src =
    "#include <stdio.h>\nint main(void){ printf(\"STATIC %s\\n\", MARK_S); return 0; }\n";
static const char* zprobe_src =
    "#include <stdio.h>\nextern const char* zbundle_marker(void);\n"
    "int main(void){ printf(\"ZPROBE %s\\n\", zbundle_marker()); return 0; }\n";
static const char* zlib_src = "const char* zbundle_marker(void){ return \"ZB\"; }\n";

#define ORIGIN_RUNPATH "'$ORIGIN:$ORIGIN/lib'"

/* Build lib/libpinb.so + lib/libpina.so into <dir>/lib. lib_runpath is the
 * shell-quoted RUNPATH for the libraries. */
static int build_libs(const char* dir, const char* mark_a, const char* mark_b, const char* lib_runpath) {
    return sh("mkdir -p '%s/lib' && cd '%s' && "
              "%s -shared -fPIC -fuse-ld=lld -DMARK_B='\"%s\"' -Wl,-soname,libpinb.so "
              "-Wl,--enable-new-dtags -Wl,-rpath,%s -o lib/libpinb.so '%s/src/pinb.c' && "
              "%s -shared -fPIC -fuse-ld=lld -DMARK_A='\"%s\"' -Wl,-soname,libpina.so "
              "-Wl,--enable-new-dtags -Wl,-rpath,%s -Llib -lpinb -o lib/libpina.so '%s/src/pina.c'",
              dir, dir, cc_path(), mark_b, lib_runpath, scratch,
              cc_path(), mark_a, lib_runpath, scratch);
}
static int build_exe(const char* dir, const char* exe_runpath) {
    return sh("cd '%s' && %s -fuse-ld=lld -Wl,--enable-new-dtags -Wl,-rpath,%s "
              "-Wl,-rpath-link,lib -Llib -o simple '%s/src/probe.c' -lpina -lm",
              dir, cc_path(), exe_runpath, scratch);
}
static int build_bundle(const char* name, const char* mark_a, char out_dir[PATH_MAX]) {
    snprintf(out_dir, PATH_MAX, "%s/%s", scratch, name);
    return build_libs(out_dir, mark_a, "B1", ORIGIN_RUNPATH) && build_exe(out_dir, ORIGIN_RUNPATH);
}
static int copy_tree(const char* from, const char* to) { return sh("cp -a '%s' '%s'", from, to); }

/* Outcome of pin + launch for one fixture path. */
typedef struct Outcome { int64_t pin; int rc; char out[4096]; } Outcome;
static void pin_and_launch(const char* exe, Outcome* o) {
    o->pin = pin_adapter(exe); o->rc = -1000; o->out[0] = '\0';
    if (o->pin > 0) o->rc = launch_adapter(o->pin, NULL, o->out, sizeof(o->out));
}
/* A refuse check: pass when refused at pin, refused at launch, or ran without
 * the forbidden marker. Pin refusals are VACUOUS while A1 does not pin. */
/* A check that the pin itself refuses; VACUOUS while A1 does not pin. */
static void expect_pin_refused(const char* what, int64_t pin) {
    char label[512];
    snprintf(label, sizeof(label), "%s%s", what,
             (pin <= 0 && !bundle_accept_pins) ? " [VACUOUS: the accept control A1 does not pin]" : "");
    if (pin <= 0 && !bundle_accept_pins) vacuous++;
    CHECK(pin <= 0, label);
}
static void expect_refused(const char* what, const Outcome* o, const char* forbidden, const char* required_if_ran) {
    char label[512];
    int pin_refused = o->pin <= 0;
    int launch_refused = !pin_refused && o->rc == -1000;
    int ran = !pin_refused && !launch_refused;
    int ok = 1;
    if (ran && forbidden && strstr(o->out, forbidden)) ok = 0;
    if (ran && o->rc == 0 && required_if_ran && !strstr(o->out, required_if_ran)) ok = 0;
    const char* how = pin_refused ? "pin refused" : launch_refused ? "launch refused" : "ran without the attack";
    snprintf(label, sizeof(label), "%s [%s%s]", what, how,
             (pin_refused && !bundle_accept_pins) ? "; VACUOUS: the accept control A1 does not pin" : "");
    if (ok && pin_refused && !bundle_accept_pins) vacuous++;
    CHECK(ok, label);
    if (!ok) fprintf(stderr, "  rc=%d out=%s\n", o->rc, o->out);
}

int main(int argc, char** argv) {
    if (argc == 2 && strcmp(argv[1], "--self-child") == 0) {
        const char* lp = getenv("LD_LIBRARY_PATH"); const char* pre = getenv("LD_PRELOAD");
        printf("SELF ldlp=%s ldpre=%s\n", lp ? lp : "-", pre ? pre : "-");
        return 0;
    }
    const char* base = getenv("TMPDIR");
    if (!base || !*base) base = "/tmp";
    snprintf(scratch, sizeof(scratch), "%s/pin-dynlib-XXXXXX", base);
    if (!mkdtemp(scratch)) { perror("mkdtemp"); return 2; }
    ssize_t self_len = readlink("/proc/self/exe", self_path, sizeof(self_path) - 1);
    if (self_len <= 0) return 2;
    self_path[self_len] = '\0';

    char path[PATH_MAX], b[PATH_MAX], exe[PATH_MAX], tmp[PATH_MAX];
    snprintf(path, sizeof(path), "%s/src", scratch);
    mkdir(path, 0700);
#define SRC(name, text) do { snprintf(tmp, sizeof(tmp), "%s/src/%s", scratch, name); \
    if (!write_file(tmp, text)) { fprintf(stderr, "cannot write %s\n", tmp); return 2; } } while (0)
    SRC("probe.c", probe_src); SRC("pina.c", pina_src); SRC("pinb.c", pinb_src);
    SRC("inject.c", inject_src); SRC("preload.c", preload_src); SRC("static.c", static_src);
    SRC("zprobe.c", zprobe_src); SRC("zlib.c", zlib_src);

    /* Fixture shared libraries used by several cases. */
    if (!sh("cd '%s' && %s -shared -fPIC -fuse-ld=lld -Wl,-soname,libm.so.6 -o inject-libm.so.6 src/inject.c && "
            "%s -shared -fPIC -fuse-ld=lld -o preload.so src/preload.c", scratch, cc_path(), cc_path())) return 2;

    /* ---------------- MUST ACCEPT ---------------- */
    char accept_dir[PATH_MAX];
    if (!build_bundle("accept", "A1", accept_dir)) return 2;
    snprintf(exe, sizeof(exe), "%s/simple", accept_dir);
    char out[4096];
    int direct = run_direct(exe, out, sizeof(out));
    CHECK(direct == 0 && strstr(out, "lib=A1+B1") && strstr(out, "m=1"),
          "fixture: the accept bundle runs directly and loads its own libs (A1+B1, real libm)");
    uint8_t accept_digest[32] = {0};
    {
        Outcome o; pin_and_launch(exe, &o);
        bundle_accept_pins = o.pin > 0;
        CHECK(o.pin > 0, "A1 the unmodified dynlib bundle (RUNPATH $ORIGIN:$ORIGIN/lib) pins");
        CHECK(o.pin > 0 && o.rc == 0 && strstr(o.out, "lib=A1+B1") && strstr(o.out, "m=1"),
              "A1 a pinned launch of the bundle runs and loads the bundle libs");
        if (o.pin > 0) { CHECK(digest_adapter(o.pin, accept_digest), "A1 the bundle pin has a digest"); }
        if (o.pin > 0 && o.rc != 0) fprintf(stderr, "  A1 rc=%d out=%s\n", o.rc, o.out);
        unpin_adapter(o.pin);
    }
    {
        snprintf(b, sizeof(b), "%s/relocated", scratch);
        Outcome o;
        if (copy_tree(accept_dir, b)) {
            snprintf(exe, sizeof(exe), "%s/simple", b);
            pin_and_launch(exe, &o);
            uint8_t d[32];
            int same = o.pin > 0 && digest_adapter(o.pin, d) && memcmp(d, accept_digest, 32) == 0;
            CHECK(o.pin > 0 && o.rc == 0 && strstr(o.out, "lib=A1+B1"),
                  "A2 the unmodified bundle copied to a new directory pins and runs");
            CHECK(same, "A2 the relocated copy pins to the same digest (content-pinned, not path-pinned)");
            unpin_adapter(o.pin);
        } else CHECK(0, "A2 fixture: copy the bundle");
    }
    {
        /* One-binary dynamic image (no RUNPATH): the pre-existing contract. */
        int64_t h = pin_adapter(self_path);
        uint8_t want[32], got[32];
        CHECK(h > 0, "A3 the one-binary dynamic image (no RUNPATH) still pins");
        CHECK(h > 0 && sha256_path(self_path, want) && digest_adapter(h, got) && memcmp(want, got, 32) == 0,
              "A3 its digest is still SHA-256 of the file bytes (producer_digest contract)");
        if (h > 0) {
            int rc = launch_adapter(h, "--self-child", out, sizeof(out));
            CHECK(rc == 0 && strstr(out, "SELF "), "A3 its pinned launch still runs");
        }
        unpin_adapter(h);
    }
    char static_exe[PATH_MAX];
    snprintf(static_exe, sizeof(static_exe), "%s/static-simple", scratch);
    int have_static = sh("cd '%s' && %s -static -fuse-ld=lld -DMARK_S='\"S1\"' -o static-simple src/static.c",
                         scratch, cc_path());
    CHECK(have_static, "fixture: a static executable links with clang + lld");
    uint8_t static_digest[32] = {0};
    if (have_static) {
        int64_t h = pin_adapter(static_exe);
        uint8_t want[32];
        CHECK(h > 0, "A4 a static executable pins");
        CHECK(h > 0 && sha256_path(static_exe, want) && digest_adapter(h, static_digest) &&
              memcmp(want, static_digest, 32) == 0, "A4 its digest is SHA-256 of the file bytes");
        if (h > 0) {
            int rc = launch_adapter(h, NULL, out, sizeof(out));
            CHECK(rc == 0 && strstr(out, "STATIC S1"), "A4 its pinned launch runs");
        }
        unpin_adapter(h);
    }

    /* ---------------- MUST REFUSE ---------------- */
    /* R1 pre-pin swap of a bundle .so (same soname, different bytes). */
    {
        char d1[PATH_MAX]; Outcome o;
        snprintf(d1, sizeof(d1), "%s/r1-swapped", scratch);
        int built = copy_tree(accept_dir, d1) &&
            sh("cd '%s' && %s -shared -fPIC -fuse-ld=lld -DMARK_A='\"EVIL\"' -Wl,-soname,libpina.so "
               "-Wl,--enable-new-dtags -Wl,-rpath," ORIGIN_RUNPATH " -Llib -lpinb -o lib/libpina.so '%s/src/pina.c'",
               d1, cc_path(), scratch);
        CHECK(built, "fixture R1: bundle with lib/libpina.so swapped (same soname)");
        snprintf(exe, sizeof(exe), "%s/simple", d1);
        pin_and_launch(exe, &o);
        uint8_t d[32];
        int differs = o.pin > 0 && digest_adapter(o.pin, d) && memcmp(d, accept_digest, 32) != 0;
        char label[256];
        snprintf(label, sizeof(label), "R1 a pre-pin swapped bundle .so is refused or changes the pin digest [%s%s]",
                 o.pin <= 0 ? "pin refused" : differs ? "digest differs" : "SAME DIGEST",
                 (o.pin <= 0 && !bundle_accept_pins) ? "; VACUOUS: the accept control A1 does not pin" : "");
        if (o.pin <= 0 && !bundle_accept_pins) vacuous++;
        CHECK(o.pin <= 0 || differs, label);
        unpin_adapter(o.pin);
    }
    /* R2 post-pin swap and post-pin delete. */
    {
        char d2[PATH_MAX]; Outcome o;
        snprintf(d2, sizeof(d2), "%s/r2-postpin", scratch);
        CHECK(copy_tree(accept_dir, d2), "fixture R2: bundle copy");
        snprintf(exe, sizeof(exe), "%s/simple", d2);
        o.pin = pin_adapter(exe); o.rc = -1000; o.out[0] = '\0';
        if (o.pin > 0) {
            sh("cd '%s' && %s -shared -fPIC -fuse-ld=lld -DMARK_A='\"EVIL\"' -Wl,-soname,libpina.so "
               "-Wl,--enable-new-dtags -Wl,-rpath," ORIGIN_RUNPATH " -Llib -lpinb -o lib/libpina.so.new '%s/src/pina.c' && "
               "mv -f lib/libpina.so.new lib/libpina.so", d2, cc_path(), scratch);
            o.rc = launch_adapter(o.pin, NULL, o.out, sizeof(o.out));
        }
        expect_refused("R2 a bundle .so swapped after the pin never reaches the worker", &o, "EVIL", "lib=A1+B1");
        if (o.pin > 0) {
            snprintf(tmp, sizeof(tmp), "%s/lib/libpina.so", d2); unlink(tmp);
            snprintf(tmp, sizeof(tmp), "%s/lib/libpinb.so", d2); unlink(tmp);
            o.rc = launch_adapter(o.pin, NULL, o.out, sizeof(o.out));
            CHECK(o.rc == -1000 || (o.rc == 0 && strstr(o.out, "lib=A1+B1")),
                  "R2 bundle .so files deleted after the pin: the worker still runs the pinned libs or is refused");
        }
        unpin_adapter(o.pin);
    }
    /* R3 extra libm.so.6 injected next to the exe, pre-pin and post-pin. */
    {
        char d3[PATH_MAX]; Outcome o;
        snprintf(d3, sizeof(d3), "%s/r3-inject", scratch);
        CHECK(copy_tree(accept_dir, d3) && sh("cp '%s/inject-libm.so.6' '%s/libm.so.6'", scratch, d3),
              "fixture R3: libm.so.6 injected beside the exe");
        snprintf(exe, sizeof(exe), "%s/simple", d3);
        int rc = run_direct(exe, out, sizeof(out));
        CHECK(strstr(out, "INJECTED") != NULL, "fixture R3 potency: direct exec DOES load the injected libm.so.6");
        (void)rc;
        pin_and_launch(exe, &o);
        expect_refused("R3 an injected .so shadowing a system soname (pre-pin) never loads in a pinned worker", &o,
                       "INJECTED", "m=1");
        unpin_adapter(o.pin);

        char d3b[PATH_MAX];
        snprintf(d3b, sizeof(d3b), "%s/r3-inject-postpin", scratch);
        CHECK(copy_tree(accept_dir, d3b), "fixture R3b: bundle copy");
        snprintf(exe, sizeof(exe), "%s/simple", d3b);
        o.pin = pin_adapter(exe); o.rc = -1000; o.out[0] = '\0';
        if (o.pin > 0) {
            sh("cp '%s/inject-libm.so.6' '%s/libm.so.6' && cp '%s/inject-libm.so.6' '%s/lib/libm.so.6'",
               scratch, d3b, scratch, d3b);
            o.rc = launch_adapter(o.pin, NULL, o.out, sizeof(o.out));
        }
        expect_refused("R3 a .so injected beside the exe after the pin never loads in a pinned worker", &o,
                       "INJECTED", "m=1");
        unpin_adapter(o.pin);
    }
    /* R4 RUNPATH outside the exe's real directory. */
    {
        char d4[PATH_MAX], rp[PATH_MAX + 8]; Outcome o;
        snprintf(d4, sizeof(d4), "%s/r4-abs", scratch);
        snprintf(rp, sizeof(rp), "'%s/lib'", d4);
        CHECK(build_libs(d4, "A1", "B1", ORIGIN_RUNPATH) && build_exe(d4, rp), "fixture R4: exe RUNPATH is an absolute path");
        snprintf(exe, sizeof(exe), "%s/simple", d4);
        CHECK(run_direct(exe, out, sizeof(out)) == 0 && strstr(out, "lib=A1+B1"), "fixture R4 potency: absolute-RUNPATH exe runs directly");
        o.pin = pin_adapter(exe);
        expect_pin_refused("R4 an absolute exe RUNPATH is refused at pin", o.pin);
        unpin_adapter(o.pin);

        char d4b[PATH_MAX];
        snprintf(d4b, sizeof(d4b), "%s/r4-dotdot/bin", scratch);
        snprintf(tmp, sizeof(tmp), "%s/r4-dotdot/x", scratch);
        CHECK(sh("mkdir -p '%s' '%s'", d4b, tmp) && build_libs(tmp, "A1", "B1", ORIGIN_RUNPATH) &&
              sh("mv '%s/lib' '%s/lib'", tmp, d4b) &&
              build_exe(d4b, "'$ORIGIN/../x'") &&
              sh("mv '%s/lib/libpina.so' '%s/lib/libpinb.so' '%s/' && rmdir '%s/lib'", d4b, d4b, tmp, d4b),
              "fixture R4b: exe RUNPATH $ORIGIN/../x");
        snprintf(exe, sizeof(exe), "%s/simple", d4b);
        CHECK(run_direct(exe, out, sizeof(out)) == 0 && strstr(out, "lib=A1+B1"), "fixture R4b potency: $ORIGIN/../x exe runs directly");
        o.pin = pin_adapter(exe);
        expect_pin_refused("R4 an exe RUNPATH $ORIGIN/../x (escapes the exe directory) is refused at pin", o.pin);
        unpin_adapter(o.pin);

        char d4c[PATH_MAX];
        snprintf(d4c, sizeof(d4c), "%s/r4-libabs", scratch);
        snprintf(rp, sizeof(rp), "'%s/lib'", d4c);
        CHECK(build_libs(d4c, "A1", "B1", rp) && build_exe(d4c, ORIGIN_RUNPATH), "fixture R4c: bundle .so with an absolute RUNPATH");
        snprintf(exe, sizeof(exe), "%s/simple", d4c);
        o.pin = pin_adapter(exe);
        expect_pin_refused("R4 a bundle .so whose own RUNPATH is absolute is refused at pin", o.pin);
        unpin_adapter(o.pin);
    }
    /* R5 symlinked exe whose real dir differs, decoy libs beside the link. */
    {
        char d5[PATH_MAX], link[PATH_MAX]; Outcome o;
        snprintf(d5, sizeof(d5), "%s/r5-linkdir", scratch);
        snprintf(link, sizeof(link), "%s/simple", d5);
        snprintf(exe, sizeof(exe), "%s/simple", accept_dir);
        CHECK(build_libs(d5, "EVIL", "EVIL", ORIGIN_RUNPATH) && symlink(exe, link) == 0 &&
              sh("cp '%s/inject-libm.so.6' '%s/libm.so.6'", scratch, d5),
              "fixture R5: link -> accept/simple, decoy libpina/libpinb/libm.so.6 beside the link");
        pin_and_launch(link, &o);
        expect_refused("R5 a symlinked exe never loads decoy libs from the link's directory", &o, "EVIL", "lib=A1+B1");
        CHECK(!(o.pin > 0 && o.rc == 0 && strstr(o.out, "INJECTED")), "R5 the decoy libm.so.6 beside the link never loads");
        unpin_adapter(o.pin);
    }
    /* R6 LD_LIBRARY_PATH / LD_PRELOAD. */
    {
        char* const libpath[] = {(char*)"PATH=/usr/bin", (char*)"LD_LIBRARY_PATH=/tmp", NULL};
        char* const preload[] = {(char*)"LD_PRELOAD=/tmp/evil.so", (char*)"PATH=/usr/bin", NULL};
        CHECK(pov4_environment_steers_loader(libpath), "R6 the owned launch predicate refuses LD_LIBRARY_PATH");
        CHECK(pov4_environment_steers_loader(preload), "R6 the owned launch predicate refuses LD_PRELOAD");
        char evil[PATH_MAX], pre[PATH_MAX];
        snprintf(evil, sizeof(evil), "%s/r5-linkdir/lib", scratch);
        snprintf(pre, sizeof(pre), "%s/preload.so", scratch);
        setenv("LD_LIBRARY_PATH", evil, 1);
        setenv("LD_PRELOAD", pre, 1);
        int64_t h = pin_adapter(self_path);
        if (h > 0) {
            int rc = launch_adapter(h, "--self-child", out, sizeof(out));
            CHECK(rc == 0 && strstr(out, "SELF ldlp=- ldpre=-") && !strstr(out, "PRELOADED"),
                  "R6 a pinned one-binary worker never inherits the parent's LD_LIBRARY_PATH/LD_PRELOAD");
        } else CHECK(0, "R6 one-binary pin for the environment check");
        unpin_adapter(h);
        Outcome o;
        snprintf(exe, sizeof(exe), "%s/relocated/simple", scratch);
        pin_and_launch(exe, &o);
        expect_refused("R6 a pinned bundle worker never inherits LD_LIBRARY_PATH/LD_PRELOAD", &o, "PRELOADED", "ldlp=- ldpre=-");
        CHECK(!(o.pin > 0 && strstr(o.out, "EVIL")), "R6 LD_LIBRARY_PATH never redirects a pinned bundle worker's libs");
        unpin_adapter(o.pin);
        unsetenv("LD_LIBRARY_PATH");
        unsetenv("LD_PRELOAD");
    }
    /* R7 bundle soname that also exists on the system. */
    {
        char d7[PATH_MAX]; Outcome o;
        snprintf(d7, sizeof(d7), "%s/r7-sysfallback", scratch);
        int have_sysz = access("/lib/aarch64-linux-gnu/libz.so.1", R_OK) == 0 ||
                        access("/lib/x86_64-linux-gnu/libz.so.1", R_OK) == 0 ||
                        access("/usr/lib/libz.so.1", R_OK) == 0 || access("/lib64/libz.so.1", R_OK) == 0;
        if (!have_sysz) { printf("skip: R7 (no system libz.so.1 on this host)\n"); }
        else {
            CHECK(sh("mkdir -p '%s/lib' && cd '%s' && "
                     "%s -shared -fPIC -fuse-ld=lld -Wl,-soname,libz.so.1 -o lib/libz.so.1 '%s/src/zlib.c' && "
                     "%s -fuse-ld=lld -Wl,--enable-new-dtags -Wl,-rpath," ORIGIN_RUNPATH " -o simple '%s/src/zprobe.c' lib/libz.so.1",
                     d7, d7, cc_path(), scratch, cc_path(), scratch),
                  "fixture R7: bundle supplies its own libz.so.1 (a soname the system also has)");
            snprintf(exe, sizeof(exe), "%s/simple", d7);
            o.pin = pin_adapter(exe); o.rc = -1000; o.out[0] = '\0';
            if (o.pin > 0) {
                snprintf(tmp, sizeof(tmp), "%s/lib/libz.so.1", d7); unlink(tmp);
                o.rc = launch_adapter(o.pin, NULL, o.out, sizeof(o.out));
            }
            /* The system libz has no zbundle_marker, so a fallthrough fails to
             * start (rc != 0); only the pinned bundle copy prints ZB. */
            expect_refused("R7 deleting a bundle .so after the pin never falls through to the system copy", &o, NULL, NULL);
            CHECK(o.pin <= 0 || o.rc == -1000 || (o.rc == 0 && strstr(o.out, "ZPROBE ZB")),
                  "R7 a pinned worker resolves libz.so.1 only from the pinned bundle");
            unpin_adapter(o.pin);
        }
    }
    /* R8 static exe whose bytes changed. */
    if (have_static) {
        int64_t h = pin_adapter(static_exe);
        CHECK(h > 0 && sh("cd '%s' && %s -static -fuse-ld=lld -DMARK_S='\"S2-CHANGED\"' -o static-simple.new src/static.c && "
                          "mv -f static-simple.new static-simple", scratch, cc_path()),
              "fixture R8: static exe rebuilt after the pin");
        if (h > 0) {
            uint8_t d[32];
            int rc = launch_adapter(h, NULL, out, sizeof(out));
            CHECK(rc == 0 && strstr(out, "STATIC S1") && !strstr(out, "S2-CHANGED"),
                  "R8 a static exe changed after the pin: the worker runs the pinned bytes");
            CHECK(digest_adapter(h, d) && memcmp(d, static_digest, 32) == 0, "R8 the existing pin's digest is unchanged");
        }
        unpin_adapter(h);
        int64_t h2 = pin_adapter(static_exe);
        uint8_t d2[32], want[32];
        CHECK(h2 > 0 && digest_adapter(h2, d2) && memcmp(d2, static_digest, 32) != 0 &&
              sha256_path(static_exe, want) && memcmp(d2, want, 32) == 0,
              "R8 a static exe whose bytes changed pins to a different digest (would fail producer_digest)");
        unpin_adapter(h2);
    }

    sh("rm -rf '%s'", scratch);
    printf("summary: %d checks, %d failed, %d vacuous (bundle accept control pins: %s)\n",
           checks, failures, vacuous, bundle_accept_pins ? "yes" : "NO");
    if (failures) { fprintf(stderr, "runtime_process_pin_dynlib_bundle_adversarial_linux_selfcheck: FAIL (%d of %d)\n", failures, checks); return 1; }
    printf("runtime_process_pin_dynlib_bundle_adversarial_linux_selfcheck: PASS (%d checks, %d vacuous)\n", checks, vacuous);
    return 0;
}
#endif
