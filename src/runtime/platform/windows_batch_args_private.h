#ifndef SIMPLE_WINDOWS_BATCH_ARGS_PRIVATE_H
#define SIMPLE_WINDOWS_BATCH_ARGS_PRIVATE_H

/* Batch-file argument gate shared by every Windows argv spawn path
 * (win_cmd_build_line in windows_command_line_private.h and the owned
 * bounded/async spawns in runtime_process_owned.c).
 *
 * CreateProcess silently runs a `.bat`/`.cmd` target through cmd.exe, which
 * re-parses the whole command line with its own rules: `&|<>^` split or
 * redirect, `%VAR%` (and `!VAR!` under delayed expansion) expand even inside
 * quotes, and a `"` toggles cmd's quote state independently of the
 * CommandLineToArgvW escaping the argv quoter emits (the BatBadBut /
 * CVE-2024-24576 class). There is no escaping that is correct for every batch
 * file, so an argument carrying any of those characters, or CR/LF, is REFUSED
 * (the spawn fails) rather than escaped. Only the explicit `cmd.exe /c
 * <payload>` shell form, where the caller asked for cmd semantics, bypasses
 * this; it is handled separately by win_cmd_build_line.
 *
 * See doc/08_tracking/bug/mcp_lazy_query_tools_shell_injection_2026-11-30.md */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* True for a target whose final extension is .bat or .cmd, ignoring case and
 * the trailing dots/spaces Win32 path normalisation strips (`x.bat.`,
 * `x.cmd  ` still launch the batch file). */
static inline bool win_cmd_is_batch_target(const char* cmd) {
    if (!cmd) return false;
    size_t n = strlen(cmd);
    while (n > 0 && (cmd[n - 1] == '.' || cmd[n - 1] == ' ')) n--;
    if (n < 4 || cmd[n - 4] != '.') return false;
    char ext[4];
    for (int i = 0; i < 3; i++) {
        char c = cmd[n - 3 + i];
        ext[i] = (c >= 'A' && c <= 'Z') ? (char)(c - 'A' + 'a') : c;
    }
    ext[3] = '\0';
    return strcmp(ext, "bat") == 0 || strcmp(ext, "cmd") == 0;
}

/* cmd.exe metacharacters that no quoting neutralises for every batch file. */
static inline bool win_cmd_batch_arg_safe(const char* arg) {
    if (!arg) return true;
    for (const char* p = arg; *p; p++) {
        switch (*p) {
        case '&': case '|': case '<': case '>': case '^':
        case '%': case '!': case '"': case '\r': case '\n':
            return false;
        default:
            break;
        }
    }
    return true;
}

/* False when `cmd` (or argv[0], when given) is a batch target and the target
 * or any argument carries a cmd metacharacter. args has arg_count entries;
 * pass arg_count < 0 for a NULL-terminated vector. */
static inline bool win_cmd_batch_args_allowed(const char* cmd, const char* const* args,
                                              int64_t arg_count) {
    bool batch = win_cmd_is_batch_target(cmd);
    if (!batch && args && arg_count < 0 && args[0]) batch = win_cmd_is_batch_target(args[0]);
    if (!batch) return true;
    if (!win_cmd_batch_arg_safe(cmd)) return false;
    if (!args) return true;
    for (int64_t i = 0; arg_count < 0 ? args[i] != NULL : i < arg_count; i++) {
        if (!win_cmd_batch_arg_safe(args[i])) return false;
    }
    return true;
}

#endif
