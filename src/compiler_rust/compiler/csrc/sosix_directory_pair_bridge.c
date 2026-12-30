#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#if defined(_WIN32) && (!defined(_WIN32_WINNT) || _WIN32_WINNT < 0x0602)
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0602
#endif
/* Interpreter bridge to the canonical SOSIX directory-pair admission header.
 * Uses a private symbol name so it never collides with runtime_native.c's
 * public rt_sosix_directory_pair_check_v1 when linking native binaries. */
#include "../../../runtime/runtime_sosix_directory_roots_v1.h"

int64_t spl_interp_sosix_directory_pair_check_v1(const char *shared, const char *private_root) {
    return rt_sdr_check_v1(shared, private_root);
}
