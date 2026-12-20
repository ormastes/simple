/* Windows crash-modal suppression for spawned children (plan row A11).
 *
 * The process error mode is inherited by every child created without
 * CREATE_DEFAULT_ERROR_MODE (none of this runtime's CreateProcessW sites passes it), so setting
 * it in the spawning process is what keeps a crashing debug/CI child from blocking on the
 * "has stopped working" dialog. SEM_NOGPFAULTERRORBOX also keeps WER from showing its UI;
 * the mode is only ever OR-ed, never cleared.
 *
 * Scope (N4-P2-8): only debug/CI-supervised spawning processes opt in, so ordinary Simple
 * programs, builds and test runs keep the normal crash dialog for their children. Opt-in
 * signals: SIMPLE_DEBUG_CTRL (set by the debug owner around a supervised launch), CI (set by
 * CI hosts), or SIMPLE_CRASH_NO_MODAL=1 (explicit). */
#ifndef SIMPLE_WIN_CRASH_MODE_PRIVATE_H
#define SIMPLE_WIN_CRASH_MODE_PRIVATE_H
#if defined(_WIN32)
#include <windows.h>

static inline int win_crash_env_set(const wchar_t *name) {
    wchar_t buf[8];
    DWORD n = GetEnvironmentVariableW(name, buf, 8);
    return n > 0;
}

static inline int win_crash_modal_scoped(void) {
    if (win_crash_env_set(L"SIMPLE_DEBUG_CTRL") || win_crash_env_set(L"CI")) {
        return 1;
    }
    wchar_t buf[8];
    DWORD n = GetEnvironmentVariableW(L"SIMPLE_CRASH_NO_MODAL", buf, 8);
    return n == 1 && buf[0] == L'1';
}

static inline UINT rt_win_suppress_crash_modal(void) {
    UINT mode = GetErrorMode();
    if (!win_crash_modal_scoped()) {
        return mode;
    }
    UINT want = mode | SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX;
    if (want != mode) {
        SetErrorMode(want);
    }
    return GetErrorMode();
}
#endif
#endif
