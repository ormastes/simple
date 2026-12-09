/* Windows crash-modal suppression for spawned children (plan row A11).
 *
 * The process error mode is inherited by every child created without
 * CREATE_DEFAULT_ERROR_MODE (none of this runtime's CreateProcessW sites passes it), so setting
 * it in the spawning process is what keeps a crashing debug/CI child from blocking on the
 * "has stopped working" dialog. SEM_NOGPFAULTERRORBOX also keeps WER from showing its UI;
 * the mode is only ever OR-ed, never cleared. */
#ifndef SIMPLE_WIN_CRASH_MODE_PRIVATE_H
#define SIMPLE_WIN_CRASH_MODE_PRIVATE_H
#if defined(_WIN32)
#include <windows.h>

static inline UINT rt_win_suppress_crash_modal(void) {
    UINT mode = GetErrorMode();
    UINT want = mode | SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX;
    if (want != mode) {
        SetErrorMode(want);
    }
    return GetErrorMode();
}
#endif
#endif
