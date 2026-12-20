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
 *     argument is refused by both spawn paths with no sentinel file created;
 *  4. rt_process_run_inherit's spawn (win_run_inherit): a probe.bat planted
 *     in the current directory is not resolved for a bare name, and on PATH
 *     the gate sees the RESOLVED .bat (the old `_spawnvp` path searched cwd,
 *     joined argv unquoted and ran `x&echo INJECTED`);
 *  5. the owned spawns resolve a bare name over PATH only: an exe planted in
 *     the current directory is ENOENT, a PATH program still runs.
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
#include "platform/windows_program_resolve_private.h"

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
     * semantics and stays available, while CR/LF payloads (even quote-free
     * or trailing-dot/space cmd spellings) are rejected fail-closed. */
    const char* shell[2] = {"/c", "echo \"a\" & echo b"};
    char* sl = win_cmd_build_line("cmd.exe", shell, 2);
    check("explicit cmd.exe /c payload still built", sl != NULL, NULL);
    check("explicit cmd.exe /c emits /D /S", sl != NULL && strstr(sl, " /D /S /c ") != NULL, sl ? sl : "NULL");
    free(sl);
    const char* shell_d[3] = {"/D", "/c", "echo \"a\" & echo b"};
    char* sld = win_cmd_build_line("cmd.exe", shell_d, 3);
    check("explicit cmd.exe /D /c payload built with /D /S", sld != NULL && strstr(sld, " /D /S /c ") != NULL, sld ? sld : "NULL");
    free(sld);
    const char* shell_dash_d[3] = {"-d", "/C", "echo \"a\""};
    char* sld2 = win_cmd_build_line("cmd.exe", shell_dash_d, 3);
    check("explicit cmd.exe -d /C payload built with /D /S", sld2 != NULL && strstr(sld2, " /D /S /C ") != NULL, sld2 ? sld2 : "NULL");
    free(sld2);
    const char* qfree_lf[2] = {"/c", "echo hi\necho PWNED"};
    const char* qfree_cr[2] = {"/c", "echo hi\recho PWNED"};
    const char* dotted_lf[2] = {"/c", "echo \"hi\"\necho PWNED"};
    const char* switch_lf[3] = {"/D", "/c", "echo hi\necho PWNED"};
    check("quote-free cmd.exe /c LF rejected", win_cmd_build_line("cmd.exe", qfree_lf, 2) == NULL, NULL);
    check("quote-free cmd.exe /c CR rejected", win_cmd_build_line("cmd.exe", qfree_cr, 2) == NULL, NULL);
    check("trailing-dot cmd.exe. rejects LF", win_cmd_build_line("cmd.exe.", dotted_lf, 2) == NULL, NULL);
    check("trailing-space cmd  rejects LF", win_cmd_build_line("cmd  ", qfree_lf, 2) == NULL, NULL);
    check("drive-relative C:cmd.exe. rejects LF", win_cmd_build_line("C:cmd.exe.", qfree_lf, 2) == NULL, NULL);
    check("cmd.exe /D /c LF rejected", win_cmd_build_line("cmd.exe", switch_lf, 3) == NULL, NULL);
    check("trailing backslash dir does not probe .EXE", win_resolve_program("C:\\Windows\\") == NULL, NULL);
    check("trailing slash dir does not probe .EXE", win_resolve_program("C:/Windows/") == NULL, NULL);
    check("bare drive prefix does not probe .EXE", win_resolve_program("C:") == NULL, NULL);
    check("trailing dot dir does not probe .EXE", win_resolve_program("C:\\Windows\\.") == NULL, NULL);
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

static void test_inherit_resolved_gate(void) {
    char tmp[MAX_PATH], dir[MAX_PATH], probe[MAX_PATH], out_file[MAX_PATH], sentinel[MAX_PATH];
    char old_cwd[MAX_PATH], hostile[MAX_PATH * 2];
    DWORD tl = GetTempPathA(sizeof(tmp), tmp);
    if (tl == 0 || tl >= sizeof(tmp) || !GetCurrentDirectoryA(sizeof(old_cwd), old_cwd)) {
        check("inherit: temp/cwd", 0, NULL);
        return;
    }
    snprintf(dir, sizeof(dir), "%srt_wininh_%lu_%lu", tmp, (unsigned long)GetCurrentProcessId(),
             (unsigned long)GetTickCount());
    check("inherit: private dir", CreateDirectoryA(dir, NULL) != 0, dir);
    snprintf(probe, sizeof(probe), "%s\\probe.bat", dir);
    snprintf(out_file, sizeof(out_file), "%s\\inh_out.txt", dir);
    snprintf(sentinel, sizeof(sentinel), "%s\\INJECTED", dir);
    check("inherit: write probe.bat",
          write_text(probe, "@echo off\r\n>\"%~dp0inh_out.txt\" echo arg=[%~1]\r\n"), probe);
    /* The reviewer's reproduction: _spawnvp joined this unquoted and cmd.exe
     * ran the `echo INJECTED` half. */
    snprintf(hostile, sizeof(hostile), "x&echo INJECTED> %s", sentinel);
    const char* bad[1] = {hostile};
    const char* safe[1] = {"hello world"};

    /* (a) planted in cwd, not on PATH: a bare name must not resolve to it. */
    SetCurrentDirectoryA(dir);
    char* r0 = win_resolve_program("probe");
    check("inherit: cwd-planted probe.bat not resolved", r0 == NULL, r0);
    free(r0);
    check("inherit: cwd-planted probe.bat with hostile arg not run", win_run_inherit("probe", bad, 1) == -1, NULL);
    check("inherit: no INJECTED sentinel (cwd plant)", GetFileAttributesA(sentinel) == INVALID_FILE_ATTRIBUTES,
          sentinel);

    /* (b) on PATH: resolves to the .bat; hostile refused, safe arg runs. */
    char* old_path = win_resolve_env(L"PATH");
    size_t plen = strlen(dir) + 2 + (old_path ? strlen(old_path) : 0);
    char* new_path = (char*)malloc(plen);
    if (new_path) {
        snprintf(new_path, plen, "%s;%s", dir, old_path ? old_path : "");
        SetEnvironmentVariableA("PATH", new_path);
    }
    SetCurrentDirectoryA(old_cwd);
    char* r1 = win_resolve_program("probe");
    check("inherit: PATH probe resolves to probe.bat", r1 != NULL && _stricmp(r1, probe) == 0, r1 ? r1 : "NULL");
    free(r1);
    check("inherit: hostile arg to resolved .bat refused", win_run_inherit("probe", bad, 1) == -1, NULL);
    check("inherit: no INJECTED sentinel (PATH)", GetFileAttributesA(sentinel) == INVALID_FILE_ATTRIBUTES, sentinel);
    check("inherit: safe arg runs the resolved .bat", win_run_inherit("probe", safe, 1) == 0, NULL);
    char got[256] = {0};
    FILE* f = fopen(out_file, "rb");
    if (f) {
        size_t r = fread(got, 1, sizeof(got) - 1, f);
        got[r] = '\0';
        fclose(f);
    }
    check("inherit: .bat saw the arg unchanged", strstr(got, "arg=[hello world]") != NULL, got);
    check("inherit: missing program is -1", win_run_inherit("simple_no_such_prog_p3", safe, 1) == -1, NULL);
    SetEnvironmentVariableA("PATH", old_path);
    free(new_path);
    free(old_path);
    DeleteFileA(out_file);
    DeleteFileA(probe);
    DeleteFileA(sentinel);
    RemoveDirectoryA(dir);
}

/* owned_win_resolve_exe used to probe `cwd\name` and `cwd\name.exe` before
 * anything else and then let CreateProcessW / SearchPathW search the current
 * directory, so an exe planted next to the process shadowed a bare name. */
static void test_owned_bare_name_skips_cwd(void) {
    char tmp[MAX_PATH], dir[MAX_PATH], plant[MAX_PATH], sys_dir[MAX_PATH], donor[MAX_PATH], old_cwd[MAX_PATH];
    DWORD tl = GetTempPathA(sizeof(tmp), tmp);
    UINT sl = GetSystemDirectoryA(sys_dir, sizeof(sys_dir));
    if (tl == 0 || tl >= sizeof(tmp) || sl == 0 || sl >= sizeof(sys_dir) ||
        !GetCurrentDirectoryA(sizeof(old_cwd), old_cwd)) {
        check("owned: temp/system/cwd", 0, NULL);
        return;
    }
    snprintf(dir, sizeof(dir), "%srt_winown_%lu_%lu", tmp, (unsigned long)GetCurrentProcessId(),
             (unsigned long)GetTickCount());
    CreateDirectoryA(dir, NULL);
    snprintf(donor, sizeof(donor), "%s\\hostname.exe", sys_dir);
    snprintf(plant, sizeof(plant), "%s\\rtplant_p3.exe", dir);
    check("owned: plant an exe in the new cwd", CopyFileA(donor, plant, FALSE) != 0, plant);
    SetCurrentDirectoryA(dir);
    char out[4096];
    char err[4096];
    RtOwnedProcessReceipt rec;
    const char* argv_plant[2] = {"rtplant_p3", NULL};
    bool ok = rt_process_run_owned_bounded("rtplant_p3", argv_plant, 20000, sizeof(out) - 1, out, sizeof(out),
                                           err, sizeof(err), &rec);
    check("owned: cwd-planted bare name is ENOENT, not run", !ok && rec.runtime_error == ENOENT, out);
    char* p_bare = win_resolve_program("rtplant_p3");
    char* p_ext = win_resolve_program("rtplant_p3.exe");
    check("resolve: cwd-planted exe (bare) skipped", p_bare == NULL, p_bare);
    check("resolve: cwd-planted exe (.exe) skipped", p_ext == NULL, p_ext);
    free(p_bare);
    free(p_ext);
    WCHAR* cw_app = NULL;
    WCHAR* cw_line = NULL;
    check("resolve_wide: cwd-planted exe (bare) fails closed",
          !win_resolve_command_wide("rtplant_p3", NULL, 0, &cw_app, &cw_line) && !cw_app && !cw_line, NULL);
    check("resolve_wide: cwd-planted exe (.exe) fails closed",
          !win_resolve_command_wide("rtplant_p3.exe", NULL, 0, &cw_app, &cw_line) && !cw_app && !cw_line, NULL);
    check("inherit: cwd-planted exe (.exe) not run", win_run_inherit("rtplant_p3.exe", argv_plant, 1) == -1, NULL);
    const char* argv_cmd[4] = {"cmd", "/c", "echo pathok", NULL};
    ok = rt_process_run_owned_bounded("cmd", argv_cmd, 20000, sizeof(out) - 1, out, sizeof(out), err,
                                      sizeof(err), &rec);
    check("owned: bare PATH name still resolves", ok && rec.exit_code == 0 && strstr(out, "pathok") != NULL, err);
    SetCurrentDirectoryA(old_cwd);
    DeleteFileA(plant);
    RemoveDirectoryA(dir);
}

int main(void) {
    printf("rt_windows_command_line_quoting_selfcheck\n");
    test_quoting_roundtrip();
    test_batch_detection();
    test_batch_refusal();
    test_real_cmd_child();
    test_inherit_resolved_gate();
    test_owned_bare_name_skips_cwd();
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
