#ifndef SIMPLE_WINDOWS_PROGRAM_RESOLVE_PRIVATE_H
#define SIMPLE_WINDOWS_PROGRAM_RESOLVE_PRIVATE_H

/* Windows program resolution + inherited-stdio synchronous spawn.
 *
 * win_resolve_program mirrors `_windows_resolve_cmd`
 * (src/lib/nogc_sync_mut/io/process_ops.spl): a name with a path separator is
 * probed as given and then with each PATHEXT extension; a bare name is looked
 * up in each PATH directory, extensions in PATHEXT order. Unlike cmd.exe,
 * `_spawnvp` and CreateProcess, the current directory and the application
 * directory are NOT searched, so a planted `./rg.bat` can never shadow `rg`.
 *
 * win_run_inherit replaces the `_spawnvp(_P_WAIT, ...)` that
 * rt_process_run_inherit used: `_spawnvp` searched cwd first, tried
 * .com/.exe/.bat/.cmd itself and joined argv UNQUOTED, so the batch gate,
 * which only saw the unresolved name, was bypassable (`probe` -> ./probe.bat
 * with `x&echo INJECTED` ran the injected command). Here the gate sees the
 * RESOLVED program, because win_cmd_build_line (which applies
 * win_cmd_batch_args_allowed) is called on it.
 *
 * Requires <windows.h>; win_run_inherit is only defined when
 * windows_command_line_private.h was included first. Bug: doc/08_tracking/bug/mcp_lazy_query_tools_shell_injection_2026-11-30.md
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static inline WCHAR* win_resolve_widen(const char* s) {
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (n <= 0) return NULL;
    WCHAR* w = (WCHAR*)malloc((size_t)n * sizeof(WCHAR));
    if (!w) return NULL;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, w, n) <= 0) {
        free(w);
        return NULL;
    }
    return w;
}

static inline bool win_resolve_is_file(const char* path) {
    WCHAR* w = win_resolve_widen(path);
    if (!w) return false;
    DWORD a = GetFileAttributesW(w);
    free(w);
    return a != INVALID_FILE_ATTRIBUTES && !(a & FILE_ATTRIBUTE_DIRECTORY);
}

/* Copy of the environment variable as UTF-8, or NULL when unset/empty. */
static inline char* win_resolve_env(const WCHAR* name) {
    DWORD n = GetEnvironmentVariableW(name, NULL, 0);
    if (n == 0) return NULL;
    WCHAR* w = (WCHAR*)malloc((size_t)n * sizeof(WCHAR));
    if (!w) return NULL;
    DWORD got = GetEnvironmentVariableW(name, w, n);
    if (got == 0 || got >= n) {
        free(w);
        return NULL;
    }
    int b = WideCharToMultiByte(CP_UTF8, 0, w, -1, NULL, 0, NULL, NULL);
    char* s = b > 0 ? (char*)malloc((size_t)b) : NULL;
    if (s) WideCharToMultiByte(CP_UTF8, 0, w, -1, s, b, NULL, NULL);
    free(w);
    return s;
}

static inline char* win_resolve_join(const char* dir, size_t dir_len, const char* name, const char* ext,
                                     size_t ext_len) {
    size_t name_len = strlen(name);
    char* out = (char*)malloc(dir_len + 1 + name_len + ext_len + 1);
    if (!out) return NULL;
    size_t w = 0;
    if (dir_len) {
        memcpy(out, dir, dir_len);
        w = dir_len;
        if (out[w - 1] != '\\' && out[w - 1] != '/') out[w++] = '\\';
    }
    memcpy(out + w, name, name_len);
    w += name_len;
    memcpy(out + w, ext, ext_len);
    w += ext_len;
    out[w] = '\0';
    return out;
}

/* Tries `dir\name` (when name already ends in a PATHEXT extension) and then
 * `dir\name<ext>` for each PATHEXT entry. Returns a malloc'd path or NULL. */
static inline char* win_resolve_in_dir(const char* dir, size_t dir_len, const char* name, const char* exts) {
    char* direct = win_resolve_join(dir, dir_len, name, "", 0);
    if (!direct) return NULL;
    size_t name_len = strlen(name);
    const char* e = exts;
    bool name_has_ext = false;
    while (*e) {
        const char* end = strchr(e, ';');
        size_t len = end ? (size_t)(end - e) : strlen(e);
        if (len > 0 && len <= name_len && _strnicmp(name + name_len - len, e, len) == 0) name_has_ext = true;
        e += len + (end ? 1 : 0);
    }
    if (name_has_ext && win_resolve_is_file(direct)) return direct;
    free(direct);
    e = exts;
    while (*e) {
        const char* end = strchr(e, ';');
        size_t len = end ? (size_t)(end - e) : strlen(e);
        if (len > 0) {
            char* cand = win_resolve_join(dir, dir_len, name, e, len);
            if (cand && win_resolve_is_file(cand)) return cand;
            free(cand);
        }
        e += len + (end ? 1 : 0);
    }
    return NULL;
}

/* Malloc'd resolved program path, or NULL when nothing matches (the caller
 * fails the spawn). Never consults the current or application directory for
 * a bare name. `only_exts` (e.g. ".EXE") overrides PATHEXT; NULL uses
 * PATHEXT (default .COM;.EXE;.BAT;.CMD). */
static inline char* win_resolve_program_exts(const char* cmd, const char* only_exts) {
    if (!cmd || !*cmd) return NULL;
    const char* leaf = cmd;
    for (const char* q = cmd; *q; q++) {
        if (*q == '\\' || *q == '/' || *q == ':') leaf = q + 1;
    }
    /* Reject trailing-separator / empty / dot leaves so e.g. `C:\dir\` never probes `.EXE`. */
    if (*leaf == '\0' || strcmp(leaf, ".") == 0 || strcmp(leaf, "..") == 0) return NULL;
    char* exts = only_exts ? NULL : win_resolve_env(L"PATHEXT");
    const char* use_exts = only_exts ? only_exts : (exts ? exts : ".COM;.EXE;.BAT;.CMD");
    char* found = NULL;
    if (leaf != cmd) {
        if (win_resolve_is_file(cmd)) {
            size_t n = strlen(cmd);
            found = (char*)malloc(n + 1);
            if (found) memcpy(found, cmd, n + 1);
        } else {
            found = win_resolve_in_dir("", 0, cmd, use_exts);
        }
    } else {
        char* path = win_resolve_env(L"PATH");
        const char* p = path ? path : "";
        while (*p && !found) {
            const char* end = strchr(p, ';');
            size_t len = end ? (size_t)(end - p) : strlen(p);
            const char* d = p;
            size_t dl = len;
            while (dl > 0 && (*d == ' ' || *d == '"')) { d++; dl--; }
            while (dl > 0 && (d[dl - 1] == ' ' || d[dl - 1] == '"')) dl--;
            if (dl > 0) found = win_resolve_in_dir(d, dl, cmd, use_exts);
            p += len + (end ? 1 : 0);
        }
        free(path);
    }
    free(exts);
    return found;
}

static inline char* win_resolve_program(const char* cmd) {
    return win_resolve_program_exts(cmd, NULL);
}

#ifdef SIMPLE_WINDOWS_COMMAND_LINE_PRIVATE_H

/* Resolve `cmd` via PATH (never CWD), apply batch gating and cmd.exe quoting
 * to the resolved path, and widen both application name and command line. */
static inline bool win_resolve_command_wide(const char* cmd, const char** args, int64_t argc,
                                            WCHAR** out_app, WCHAR** out_line) {
    if (!out_app || !out_line) return false;
    *out_app = NULL;
    *out_line = NULL;
    char* program = win_resolve_program(cmd);
    if (!program) return false;
    char* line = win_cmd_build_line(program, args, argc);
    WCHAR* wapp = win_resolve_widen(program);
    WCHAR* wline = line ? win_resolve_widen(line) : NULL;
    free(line);
    free(program);
    if (!wapp || !wline) {
        free(wapp);
        free(wline);
        return false;
    }
    *out_app = wapp;
    *out_line = wline;
    return true;
}

/* Synchronous spawn with the parent's stdio, returning the child's exit code
 * or -1 (unresolved program, refused batch arguments, spawn failure). */
static inline int64_t win_run_inherit(const char* cmd, const char** args, int64_t argc) {
    WCHAR* wapp = NULL;
    WCHAR* wline = NULL;
    if (!win_resolve_command_wide(cmd, args, argc, &wapp, &wline)) return -1;
    int64_t code = -1;
    STARTUPINFOW si;
    PROCESS_INFORMATION pi;
    memset(&si, 0, sizeof(si));
    memset(&pi, 0, sizeof(pi));
    si.cb = sizeof(si);
    if (CreateProcessW(wapp, wline, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) {
        DWORD status = 0;
        if (WaitForSingleObject(pi.hProcess, INFINITE) == WAIT_OBJECT_0 &&
            GetExitCodeProcess(pi.hProcess, &status)) {
            code = (int64_t)(int32_t)status;
        }
        CloseHandle(pi.hThread);
        CloseHandle(pi.hProcess);
    }
    free(wapp);
    free(wline);
    return code;
}
#endif /* SIMPLE_WINDOWS_COMMAND_LINE_PRIVATE_H */

#endif
