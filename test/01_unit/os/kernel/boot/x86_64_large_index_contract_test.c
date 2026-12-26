#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "baremetal_runtime.h"

RuntimeValue rt_string_from_cstr(const char *s)
{
    size_t len = strlen(s);
    RuntimeString *rs = (RuntimeString *)calloc(1, sizeof(RuntimeString) + len + 1);
    assert(rs != NULL);
    rs->hdr.type = HEAP_STRING;
    rs->hdr.size = (uint32_t)(sizeof(RuntimeString) + len + 1);
    rs->len = (uint32_t)len;
    memcpy(rs->data, s, len + 1);
    return ENCODE_PTR(rs);
}

/* Real functions extracted from primitives.c */
RuntimeValue string_byte_at(RuntimeValue s, RuntimeValue i);
RuntimeValue string_char_at(RuntimeValue s, RuntimeValue i);
RuntimeValue string_char_code(RuntimeValue s, RuntimeValue i);
int64_t rt_text_find(RuntimeValue haystack, RuntimeValue needle, int64_t start);

int main(void)
{
    RuntimeValue s = rt_string_from_cstr("abcdef");
    RuntimeValue n = rt_string_from_cstr("cd");
    RuntimeValue empty = rt_string_from_cstr("");
    int checks = 0;

    /* Valid boundary reads */
    assert(DECODE_INT(string_byte_at(s, 0)) == 'a'); checks++;
    assert(DECODE_INT(string_byte_at(s, 5)) == 'f'); checks++;
    assert(DECODE_INT(string_byte_at(s, 6)) == 0); checks++;
    assert(DECODE_INT(string_char_code(s, 2)) == 'c'); checks++;
    assert(string_char_at(s, 0) != NIL_VALUE); checks++;
    assert(string_char_at(s, 6) == NIL_VALUE); checks++;

    /* Large / negative / wrapping 64-bit indexes that truncate to valid uint32_t */
    const int64_t bad[] = {
        -1LL,
        INT64_MIN,
        INT64_MAX,
        (int64_t)0x100000000ULL,
        (int64_t)0x100000001ULL,
        (int64_t)0x100000002ULL,
        (int64_t)0x200000000ULL,
        (int64_t)0xFFFFFFFF00000001ULL,
        (int64_t)0x80000000LL
    };
    size_t nbad = sizeof(bad) / sizeof(bad[0]);
    for (size_t i = 0; i < nbad; i++) {
        assert(DECODE_INT(string_byte_at(s, (RuntimeValue)bad[i])) == 0); checks++;
        assert(DECODE_INT(string_char_code(s, (RuntimeValue)bad[i])) == 0); checks++;
        assert(string_char_at(s, (RuntimeValue)bad[i]) == NIL_VALUE); checks++;
        assert(rt_text_find(s, n, bad[i]) == -1); checks++;
    }

    /* Empty needle with valid start vs negative start */
    assert(rt_text_find(s, n, 0) == 2); checks++;
    assert(rt_text_find(s, n, 3) == -1); checks++;
    assert(rt_text_find(s, empty, 2) == 2); checks++;
    assert(rt_text_find(s, empty, -1) == -1); checks++;

    free((void *)DECODE_PTR(s));
    free((void *)DECODE_PTR(n));
    free((void *)DECODE_PTR(empty));
    printf("PASS x86_64 large index contract (%d checks)\n", checks);
    return 0;
}
