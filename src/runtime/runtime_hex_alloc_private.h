/* Hex text to a new buffer and back. Used by runtime.c and runtime_wire_hex.c.
 * Needs runtime.h and runtime_oom_private.h. */
#ifndef SIMPLE_RUNTIME_HEX_ALLOC_PRIVATE_H
#define SIMPLE_RUNTIME_HEX_ALLOC_PRIVATE_H

/* Decode hex string to binary buffer.  Caller must free().  Sets *out_len. */
static uint8_t* hex_decode(const char* hex, int64_t* out_len) {
    if (!hex) { *out_len = 0; return NULL; }
    size_t slen = strlen(hex);
    if (slen % 2 != 0) { *out_len = 0; return NULL; }
    size_t blen = slen / 2;
    uint8_t* buf = (uint8_t*)rt_oom_malloc("hex", blen);
    if (rt__shared_hex_decode_into(hex, blen, buf) != 0) { free(buf); *out_len = 0; return NULL; }
    *out_len = (int64_t)blen;
    return buf;
}

/* Encode binary buffer to hex string.  Caller must free(). */
static char* hex_encode(const uint8_t* data, int64_t len) {
    if (!data || len <= 0) {
        char* empty = (char*)rt_oom_malloc("hex", 1);
        empty[0] = '\0';
        return empty;
    }
    char* hex = (char*)rt_oom_malloc("hex", (size_t)(len * 2 + 1));
    rt__shared_hex_encode_into(data, (size_t)len, hex);
    return hex;
}

#endif
