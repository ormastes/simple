/* Windows argv quoting + batch-file metacharacter gate selfcheck.
 *
 * Pins src/runtime/platform/windows_command_line_private.h (win_cmd_build_line,
 * used by runtime_process.c and platform_win.h) and
 * src/runtime/platform/windows_batch_args_private.h (also used by the owned
 * bounded/async spawns in runtime_process_owned.c):
 *
 *  1. every argument round-trips through the REAL CommandLineToArgvW
 *     (backslash runs before quotes, trailing backslashes, empty args, tabs,
 *     newlines, embedded quotes);
 *  2. a .bat/.cmd target (any case, trailing dots/spaces) with an argument
 *     holding & | < > ^ % ! " CR or LF is refused (NULL / EINVAL), never
 *     escaped, while a .exe target keeps such arguments as literal argv;
 *  3. a real .cmd child: a safe argument reaches it unchanged, and a hostile
 *     argument is refused by both spawn paths with no sentinel file created.
 *
 * Build and run (clang only; links the core owned-process runtime, no Simple
 * runtime):
 *
 *   clang -DRT_PROCESS_OWNED_CORE_ONLY -I src/runtime -I src/runtime/include \
 *       -o build/rt_windows_command_line_quoting_selfcheck.exe \
 *       src/runtime/test/rt_windows_command_line_quoting_selfcheck.c \
 *       src/runtime/runtime_process_owned.c -lshell32
 *   ./build/rt_windows_command_line_quoting_selfcheck.exe
 *
 * Verdict is the last line of stdout: "PASS: <n> check(s), 0 failure(s)"
 * (exit 0) or "FAIL: ..." (exit 1). On a non-Windows host it checks nothing
 * and says so (exit 2), so it is never mistaken for Windows evidence.
 *
 * Bug: doc/08_tracking/bug/mcp_lazy_query_tools_shell_injection_2026-11-30.md
 */

#if defined(_WIN32)

#include <windows.h>
#include <shellapi.h>

#include "runtime.h"
#include "platform/windows_command_line_private.h"

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;
static int checks = 0;

static void check(const char* name, int cond, const char* detail) {
    checks++;
    if (cond) {
        printf("  ok   %s\n", name);
    } else {
        printf("  FAIL %s (%s)\n", name, detail ? detail : "");
        failures++;
    }
}

/* Parse `line` with the real CommandLineToArgvW and compare argv[1..] with
 * `args` (ASCII fixtures, so a byte-wise compare of the narrowed result is
 * exact). */
static int roundtrips(const char* line, const char** args, int argc) {
    int wlen = MultiByteToWideChar(CP_UTF8, 0, line, -1, NULL, 0);
    WCHAR* wline = (WCHAR*)malloc((size_t)wlen * sizeof(WCHAR));
    if (!wline) return 0;
    MultiByteToWideChar(CP_UTF8, 0, line, -1, wline, wlen);
    int n = 0;
    LPWSTR* parsed = CommandLineToArgvW(wline, &n);
    free(wline);
    if (!parsed) return 0;
    int ok = (n == argc + 1);
    for (int i = 0; ok && i < argc; i++) {
        char buf[512];
        WideCharToMultiByte(CP_UTF8, 0, parsed[i + 1], -1, buf, sizeof(buf), NULL, NULL);
        if (strcmp(buf, args[i]) != 0) {
            printf("       arg %d: want [%s] got [%s]\n", i, args[i], buf);
            ok = 0;
        }
    }
    LocalFree(parsed);
    return ok;
}

static void test_quoting_roundtrip(void) {
    static const char* const table[] = {
        "plain", "", "a b", "a\tb", "a\nb", "a\vb", "a\"b", "\"", "\"\"",
        "a\\b", "a\\\\b", "trailing\\", "trailing\\\\", "sp ace\\", "a\\\"b",
        "a\\\\\"b", "\\\"", "\\\\", "C:\\Program Files\\x\\", "--flag=\"v\\\"\"",
        "needle'; touch PWNED; '", "$(touch PWNED)", "a&b|c<d>e^f%PATH%!x!",
    };
    int n = (int)(sizeof(table) / sizeof(table[0]));
    char name[96];
    for (int i = 0; i < n; i++) {
        const char* one[1] = {table[i]};
        char* line = win_cmd_build_line("C:\\tools\\prog.exe", one, 1);
        snprintf(name, sizeof(name), "roundtrip #%d", i);
        check(name, line != NULL && roundtrips(line, one, 1), line ? line : "NULL line");
        free(line);
    }
    /* All at once: separators between quoted/unquoted neighbours hold. */
    char* line = win_cmd_build_line("C:\\tools\\prog.exe", (const char**)table, n);
    check("roundtrip whole table in one line", line != NULL && roundtrips(line, (const char**)table, n),
          line ? line : "NULL line");
    free(line);
}

static void test_batch_detection(void) {
    check("x.bat is batch", win_cmd_is_batch_target("C:\\d\\x.bat"), NULL);
    check("X.CMD is batch", win_cmd_is_batch_target("C:\\d\\X.CMD"), NULL);
    check("x.Bat. is batch (trailing dot stripped)", win_cmd_is_batch_target("x.Bat."), NULL);
    check("x.cmd<sp><sp> is batch", win_cmd_is_batch_target("x.cmd  "), NULL);
    check("x.cmd.. . is batch", win_cmd_is_batch_target("x.cmd.. ."), NULL);
    check("x.exe is not batch", !win_cmd_is_batch_target("x.exe"), NULL);
    check("x.bat.exe is not batch", !win_cmd_is_batch_target("x.bat.exe"), NULL);
    check("xbat is not batch", !win_cmd_is_batch_target("xbat"), NULL);
    check("bare cmd is not batch", !win_cmd_is_batch_target("cmd"), NULL);
}

static void test_batch_refusal(void) {
    static const char* const bad[] = {
        "a&b", "a|b", "a<b", "a>b", "a^b", "%PATH%", "!x!", "a\"b", "a\rb", "a\nb",
        "x\" & echo PWNED > s & \"",
    };
    char name[96];
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); i++) {
        const char* args[2] = {"safe", bad[i]};
        char* bat = win_cmd_build_line("C:\\d\\shim.cmd", args, 2);
        snprintf(name, sizeof(name), "batch refuses metachar #%u", (unsigned)i);
        check(name, bat == NULL, bat);
        free(bat);
        char* dotted = win_cmd_build_line("C:\\d\\shim.BAT.", args, 2);
        snprintf(name, sizeof(name), "batch (.BAT.) refuses metachar #%u", (unsigned)i);
        check(name, dotted == NULL, dotted);
        free(dotted);
        char* exe = win_cmd_build_line("C:\\d\\tool.exe", args, 2);
        snprintf(name, sizeof(name), ".exe keeps metachar #%u literal", (unsigned)i);
        check(name, exe != NULL && roundtrips(exe, args, 2), exe ? exe : "NULL");
        free(exe);
        const char* owned_argv[3] = {"C:\\d\\shim.cmd", bad[i], NULL};
        snprintf(name, sizeof(name), "owned gate refuses metachar #%u", (unsigned)i);
        check(name, !win_cmd_batch_args_allowed("C:\\d\\shim.cmd", owned_argv, -1), NULL);
    }
    const char* ok_args[3] = {"hello world", "C:\\a b\\c.spl", ""};
    char* line = win_cmd_build_line("C:\\d\\shim.cmd", ok_args, 3);
    check("batch keeps safe args (spaces, backslashes, empty)", line != NULL && roundtrips(line, ok_args, 3),
          line ? line : "NULL");
    free(line);
    const char* bad_target[1] = {"x"};
    char* t = win_cmd_build_line("C:\\d%x%\\shim.cmd", bad_target, 1);
    check("batch target path with % refused", t == NULL, t);
    free(t);
    /* The explicit cmd.exe /c shell form is the caller's opt-in to cmd
     * semantics and stays available. */
    const char* shell[2] = {"/c", "echo \"a\" & echo b"};
    char* sl = win_cmd_build_line("cmd.exe", shell, 2);
    check("explicit cmd.exe /c payload still built", sl != NULL, NULL);
    free(sl);
}

static int write_text(const char* path, const char* body) {
    FILE* f = fopen(path, "wb");
    if (!f) return 0;
    fputs(body, f);
    fclose(f);
    return 1;
}

static void test_real_cmd_child(void) {
    char tmp[MAX_PATH];
    char dir[MAX_PATH];
    char probe[MAX_PATH];
    char probe_dot[MAX_PATH];
    char out_file[MAX_PATH];
    char sentinel[MAX_PATH];
    DWORD tl = GetTempPathA(sizeof(tmp), tmp);
    check("temp path", tl > 0 && tl < sizeof(tmp), NULL);
    if (tl == 0 || tl >= sizeof(tmp)) return;
    snprintf(dir, sizeof(dir), "%srt_wincmdq_%lu_%lu", tmp, (unsigned long)GetCurrentProcessId(),
             (unsigned long)GetTickCount());
    check("private temp dir", CreateDirectoryA(dir, NULL) != 0, dir);
    snprintf(probe, sizeof(probe), "%s\\probe.cmd", dir);
    snprintf(probe_dot, sizeof(probe_dot), "%s\\probe.cmd.", dir);
    snprintf(out_file, sizeof(out_file), "%s\\out.txt", dir);
    snprintf(sentinel, sizeof(sentinel), "%s\\PWNED", dir);
    check("write probe.cmd",
          write_text(probe, "@echo off\r\necho arg=[%~1]\r\n>\"%~dp0out.txt\" echo arg=[%~1]\r\n"), probe);

    /* (a) win_cmd_build_line + CreateProcessA, safe argument. */
    const char* safe[1] = {"hello world"};
    char* line = win_cmd_build_line(probe, safe, 1);
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = sizeof(si);
    BOOL started = line && CreateProcessA(NULL, line, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi);
    DWORD code = 99;
    if (started) {
        WaitForSingleObject(pi.hProcess, 20000);
        GetExitCodeProcess(pi.hProcess, &code);
        CloseHandle(pi.hThread);
        CloseHandle(pi.hProcess);
    }
    free(line);
    char got[256] = {0};
    FILE* f = fopen(out_file, "rb");
    if (f) {
        size_t r = fread(got, 1, sizeof(got) - 1, f);
        got[r] = '\0';
        fclose(f);
    }
    check("build_line .cmd child ran with safe arg", started && code == 0, NULL);
    check("build_line .cmd child saw the arg unchanged", strstr(got, "arg=[hello world]") != NULL, got);

    /* (b) win_cmd_build_line, hostile argument: refused, nothing spawned. */
    char hostile[MAX_PATH * 2];
    /* Before the gate this exact argument, quoted by win_cmd_build_line and
     * spawned with CreateProcessA, made cmd.exe create the sentinel: cmd
     * ends the quoted region at `\"` and runs the `&` command (verified on
     * the 2026-12-01 Windows host). */
    snprintf(hostile, sizeof(hostile), "x\" & echo PWNED > %s & rem", sentinel);
    const char* bad[1] = {hostile};
    char* bad_line = win_cmd_build_line(probe, bad, 1);
    check("build_line refuses hostile .cmd arg", bad_line == NULL, bad_line);
    free(bad_line);

    /* (c) owned bounded runner: safe arg runs, hostile arg is EINVAL. */
    char out[4096];
    char err[4096];
    RtOwnedProcessReceipt rec;
    const char* argv_ok[3] = {probe, "hello world", NULL};
    bool ok = rt_process_run_owned_bounded(probe, argv_ok, 20000, sizeof(out) - 1, out, sizeof(out),
                                           err, sizeof(err), &rec);
    check("owned .cmd child ran with safe arg", ok && rec.runtime_error == 0 && rec.exit_code == 0, err);
    check("owned .cmd child saw the arg unchanged", strstr(out, "arg=[hello world]") != NULL, out);
    const char* targets[2] = {probe, probe_dot};
    for (int i = 0; i < 2; i++) {
        const char* argv_bad[3] = {targets[i], hostile, NULL};
        ok = rt_process_run_owned_bounded(targets[i], argv_bad, 20000, sizeof(out) - 1, out, sizeof(out),
                                          err, sizeof(err), &rec);
        check(i == 0 ? "owned refuses hostile .cmd arg (EINVAL)" : "owned refuses hostile arg to probe.cmd.",
              !ok && rec.runtime_error == EINVAL, NULL);
    }
    check("no sentinel file was created", GetFileAttributesA(sentinel) == INVALID_FILE_ATTRIBUTES, sentinel);

    DeleteFileA(out_file);
    DeleteFileA(probe);
    DeleteFileA(sentinel);
    RemoveDirectoryA(dir);
}

int main(void) {
    printf("rt_windows_command_line_quoting_selfcheck\n");
    test_quoting_roundtrip();
    test_batch_detection();
    test_batch_refusal();
    test_real_cmd_child();
    if (failures == 0) {
        printf("PASS: %d check(s), 0 failure(s)\n", checks);
        return 0;
    }
    printf("FAIL: %d check(s), %d failure(s)\n", checks, failures);
    return 1;
}

#else

#include <stdio.h>

int main(void) {
    printf("ERROR: rt_windows_command_line_quoting_selfcheck checked nothing (not a Windows host)\n");
    return 2;
}

#endif
