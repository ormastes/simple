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
 * Never list both in one profile. A program that names any `rt_font*` symbol
 * is selected into rt_full by the split marker scan, so this fallback is only
 * reachable through host_services' internal reference and always reports
 * "no font" (handle 0).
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
