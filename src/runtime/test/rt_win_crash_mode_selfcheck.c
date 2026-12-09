/* A11: the process error mode that children inherit suppresses the Windows crash modal.
 * Windows only; on other hosts there is nothing to check and the check passes. */
#include <stdio.h>

#if defined(_WIN32)
#include <windows.h>
#include "../platform/win_crash_mode_private.h"

int main(void) {
    UINT before = GetErrorMode();
    UINT after = rt_win_suppress_crash_modal();
    if (after != GetErrorMode()) { fprintf(stderr, "returned mode differs from GetErrorMode\n"); return 1; }
    if ((after & SEM_NOGPFAULTERRORBOX) == 0) { fprintf(stderr, "SEM_NOGPFAULTERRORBOX not set\n"); return 1; }
    if ((after & SEM_FAILCRITICALERRORS) == 0) { fprintf(stderr, "SEM_FAILCRITICALERRORS not set\n"); return 1; }
    if ((after & before) != before) { fprintf(stderr, "a pre-existing mode bit was cleared\n"); return 1; }
    if (rt_win_suppress_crash_modal() != after) { fprintf(stderr, "not idempotent\n"); return 1; }
    puts("rt_win_crash_mode_selfcheck: ok");
    return 0;
}
#else
int main(void) {
    puts("rt_win_crash_mode_selfcheck: ok (non-windows: nothing to check)");
    return 0;
}
#endif
