/* Host contract test for examples/09_embedded/simple_os/arch/common/boot/text_code_at.h
 * used by __simple_rt_string_char_code_at in arch/arm64/boot/baremetal_stubs.c.
 * Forward-port of ormastes/simple-os PR #243 (d5598e78). */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../../../../../examples/09_embedded/simple_os/arch/common/boot/text_code_at.h"

static int fails;
#define CHECK(cond) do { \
    if (!(cond)) { \
        fails++; \
        printf("FAIL line %d: %s\n", __LINE__, #cond); \
    } \
} while (0)

int main(void)
{
    /* Empty string */
    CHECK(simpleos_text_code_at("", 0, 0) == 0);
    CHECK(simpleos_text_code_at("", 0, -1) == 0);
    CHECK(simpleos_text_code_at("", 0, 1) == 0);

    /* Pure ASCII */
    const char *ascii = "hello";
    CHECK(simpleos_text_code_at(ascii, 5, -1) == 0);
    CHECK(simpleos_text_code_at(ascii, 5, 0) == 'h');
    CHECK(simpleos_text_code_at(ascii, 5, 4) == 'o');
    CHECK(simpleos_text_code_at(ascii, 5, 5) == 0);
    CHECK(simpleos_text_code_at(ascii, 5, 100) == 0);

    /* 1, 2, 3, and 4 byte UTF-8 characters plus one trailing ASCII char and OOB */
    static const int64_t codes[] = { 'h', 0xe9, 0x20ac, 0x1f600, 'P', 0 };
    const char *words = "h\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80P";
    uint64_t words_len = (uint64_t)strlen(words);
    for (int i = 0; i < 6; i++) {
        CHECK(simpleos_text_code_at(words, words_len, i) == codes[i]);
    }
    CHECK(simpleos_text_code_at(words, words_len, -1) == 0);
    CHECK(simpleos_text_code_at(words, words_len, 6) == 0);
    CHECK(simpleos_text_code_at(words, words_len, (int64_t)words_len) == 0);

    /* 8-byte aligned ASCII fast path followed by multi-byte UTF-8 */
    _Alignas(8) static const char aligned_buf[] =
        "0123456789abcdef\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80Z";
    uint64_t aligned_len = (uint64_t)strlen(aligned_buf);
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 0) == '0');
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 8) == '8');
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 15) == 'f');
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 16) == 0xe9);
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 17) == 0x20ac);
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 18) == 0x1f600);
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 19) == 'Z');
    CHECK(simpleos_text_code_at(aligned_buf, aligned_len, 20) == 0);

    /* Unaligned start hitting the 8-byte fast path after prefix bytes */
    const char *unaligned = aligned_buf + 1;
    uint64_t unaligned_len = aligned_len - 1;
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 0) == '1');
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 14) == 'f');
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 15) == 0xe9);
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 16) == 0x20ac);
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 17) == 0x1f600);
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 18) == 'Z');
    CHECK(simpleos_text_code_at(unaligned, unaligned_len, 19) == 0);

    /* Truncated UTF-8 sequences: each remaining byte stands alone, no overread */
    const char *trunc2 = "\xc3";
    CHECK(simpleos_text_code_at(trunc2, 1, 0) == 0xc3);
    CHECK(simpleos_text_code_at(trunc2, 1, 1) == 0);

    const char *trunc3 = "\xe2\x82";
    CHECK(simpleos_text_code_at(trunc3, 2, 0) == 0xe2);
    CHECK(simpleos_text_code_at(trunc3, 2, 1) == 0x82);
    CHECK(simpleos_text_code_at(trunc3, 2, 2) == 0);

    const char *trunc4 = "\xf0\x9f\x98";
    CHECK(simpleos_text_code_at(trunc4, 3, 0) == 0xf0);
    CHECK(simpleos_text_code_at(trunc4, 3, 1) == 0x9f);
    CHECK(simpleos_text_code_at(trunc4, 3, 2) == 0x98);
    CHECK(simpleos_text_code_at(trunc4, 3, 3) == 0);

    if (fails != 0) {
        printf("arm64_text_code_at_contract_test: FAIL (%d)\n", fails);
        return 1;
    }
    printf("arm64_text_code_at_contract_test: PASS\n");
    return 0;
}
