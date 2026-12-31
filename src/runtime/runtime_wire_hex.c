/* rt_wire_to_hex and rt_hex_to_wire. Nothing else belongs in this file: the
 * hosted web server brings its own pair in runtime_tls_hosted.c, and a linker
 * must be able to leave this object out of an archive. Where objects are linked
 * without an archive the pair here is weak, so that the other one is taken. */
#include "runtime_oom_private.h"
#include "runtime.h"
#include "runtime_nonnull.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "runtime_hex_alloc_private.h"

#if defined(__APPLE__) || defined(__ELF__)
#  define WIRE_HEX_TWIN __attribute__((weak))
#else
#  define WIRE_HEX_TWIN
#endif

#ifndef SIMPLE_RUNTIME_TLS_HOSTED_PROVIDER
/* Convert wire text (may contain NUL) to hex string, given explicit length. */
WIRE_HEX_TWIN const char* rt_wire_to_hex(const char* wire, int64_t wire_len) {
    if (!wire || wire_len <= 0) {
        char* empty = (char*)rt_oom_malloc("hex", 1);
        empty[0] = '\0';
        return SIMPLE_RT_NONNULL("rt_wire_to_hex", empty);
    }
    return SIMPLE_RT_NONNULL("rt_wire_to_hex", hex_encode((const uint8_t*)wire, wire_len));
}

/* Convert hex string back to wire text (binary, may contain NUL).
 * Returns a NUL-terminated buffer but the logical length is strlen(hex)/2.
 * The caller can pass the result to _with_len functions using that length. */
WIRE_HEX_TWIN const char* rt_hex_to_wire(const char* hex_str) {
    int64_t len;
    uint8_t* buf = hex_decode(hex_str, &len);
    if (!buf) {
        char* empty = (char*)rt_oom_malloc("hex", 1);
        empty[0] = '\0';
        return SIMPLE_RT_NONNULL("rt_hex_to_wire", empty);
    }
    /* Ensure NUL termination for C string safety */
    uint8_t* result = SIMPLE_RT_NONNULL("rt_hex_to_wire", realloc(buf, (size_t)(len + 1)));
    result[len] = 0;
    return (const char*)SIMPLE_RT_NONNULL("rt_hex_to_wire", result);
}
#endif
