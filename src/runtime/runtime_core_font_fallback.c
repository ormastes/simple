/*
 * Simple Runtime — fail-closed font loader for the minimal console split.
 *
 * `rt_font_load_array` lives in runtime_core_host_services.c (every hosted
 * core-C profile) and calls `rt_font_load_bytes`, whose real owner is
 * runtime_font.c (stb_truetype). The minimal console split (`rt_core`, see
 * runtime_apply_c_split_profile_v1 / runtime_minimal_console_c_sources_v1 in
 * src/compiler/70.backend/backend/runtime_compiler.spl) drops runtime_font.c
 * with the other UI/GPU/media owners and compiles THIS file in its place, so
 * every profile carries exactly one `rt_font_load_bytes` definition:
 *   rt_full / core-c-bootstrap / seed / Stage4 core -> runtime_font.c
 *   rt_core (minimal console)                       -> this file
 * Never list both in one profile.
 *
 * Returns 0, the loader's own failure value (runtime_font.c returns 0 for any
 * rejected font; std `load_font` maps it to None), so nothing is reported as
 * success. Automatic profile selection sends a program that names any
 * `rt_font*` symbol to rt_full (split marker scan). An EXPLICIT rt_core
 * request (`core`/`rt_core`/`minimal`, SIMPLE_RUNTIME_C_PROFILE) skips that
 * scan: there every other `rt_font_*` symbol is undefined at link (only
 * runtime_font.c defines them), and a program that reaches only
 * `rt_font_load_array` gets handle 0 from here.
 *
 * Weak on ELF/Mach-O so libsimple_rt_core's export discovery (which skips
 * W/w symbols) does not publish it as a DSO export.
 */

#include <stdint.h>

#if defined(__GNUC__) || defined(__clang__)
__attribute__((weak))
#endif
int64_t rt_font_load_bytes(int64_t data_ptr, int64_t size) {
    (void)data_ptr;
    (void)size;
    return 0;
}
