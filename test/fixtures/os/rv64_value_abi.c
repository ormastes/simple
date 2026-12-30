/* Link as a separate translation unit to exercise the LLVM runtime ABI. */
#include <stdint.h>
extern int64_t rt_enum_new(int64_t, int64_t, int64_t);
extern int64_t rt_enum_new_none(int64_t, int64_t, int64_t);
extern int8_t rt_is_none(int64_t), rt_is_none_variant(int64_t), rt_is_some(int64_t);
extern int64_t rt_unwrap_or_self(int64_t);
extern int64_t rt_value_int_wide(int64_t), rt_value_as_int_wide(int64_t);
extern int64_t __simple_intrinsic_bounds_check(int64_t, int64_t);
extern int64_t rt_dict_new(int64_t), rt_dict_get(int64_t, int64_t), rt_dict_len(int64_t);
extern int8_t rt_dict_set(int64_t, int64_t, int64_t);
extern int64_t rt_len(int64_t), rt_raw_i64_to_string(int64_t), rt_strcat_tagged(int64_t, int64_t);
extern int64_t rt_string_new(int64_t, int64_t), rt_string_eq(int64_t, int64_t), rt_string_to_int(int64_t);
extern int64_t rt_string_len(int64_t), rt_string_data(int64_t), rt_string_bytes(int64_t);
extern int64_t rt_string_char_count(int64_t), rt_string_char_code_at(int64_t, int64_t), __simple_rt_string_char_code_at(int64_t, int64_t);
extern int64_t rt_enum_id(int64_t), rt_enum_discriminant(int64_t);
extern int64_t rt_array_new(int64_t), rt_array_repeat(int64_t, int64_t), rt_array_len(int64_t), rt_array_get(int64_t, int64_t);
extern int64_t rt_array_write_span(int64_t, int64_t, int64_t, int64_t, int64_t), rt_array_fill_span(int64_t, int64_t, int64_t, int64_t);
extern int64_t rt_bytes_u8_at(int64_t, int64_t), rt_typed_words_u64_at(int64_t, int64_t);
extern int8_t rt_array_push(int64_t, int64_t);
extern void rt_free(void *);

static void say(const char *p)
{
    volatile uint8_t *uart = (volatile uint8_t *)0x10000000;
    while (*p) {
        while (!(uart[5] & 32U)) {}
        uart[0] = *p++;
    }
}

int64_t spl_start(void)
{
    const int64_t nil = 3;
    const int64_t value = 42 << 3;
    int64_t some = rt_enum_new(1, 0, value);
    int64_t absent = rt_enum_new(1, 1, nil);
    int64_t hashed = rt_enum_new(1, 2371748697U, nil);
    int64_t ordinary = rt_enum_new(17, 1, nil);
    int64_t named = rt_enum_new_none(17, 9, nil);
    if (absent == nil || hashed == nil || named == nil || ordinary == nil ||
        !rt_is_none(nil) || !rt_is_none(absent) || !rt_is_none(hashed) ||
        rt_is_none(some) || !rt_is_some(some) || rt_is_some(absent) ||
        !rt_is_none_variant(named) || rt_is_none(named) || rt_is_none_variant(ordinary) ||
        rt_unwrap_or_self(ordinary) != ordinary || rt_unwrap_or_self(some) != value ||
        rt_unwrap_or_self(value) != value || rt_value_as_int_wide(some) != some)
        return 1;
    const int64_t limit = INT64_C(1) << 60;
    const int64_t cases[] = {INT64_MIN, -limit-1, -limit, -1, 0, limit-1, limit, INT64_MAX};
    for (int i = 0; i < 8; ++i) {
        int64_t tagged = rt_value_int_wide(cases[i]);
        if (rt_value_as_int_wide(tagged) != cases[i]) return 2;
        if ((tagged & 7) != (cases[i] < -limit || cases[i] >= limit)) return 3;
    }
    if (__simple_intrinsic_bounds_check(0, 1)) return 4;
    int64_t text = rt_raw_i64_to_string(INT64_MIN);
    int64_t same = rt_strcat_tagged((int64_t)(uintptr_t)"-9223372036", rt_string_new((int64_t)(uintptr_t)"854775808", 9));
    if (!rt_string_eq(text, same) || rt_len(text) != 20 || rt_string_to_int(rt_raw_i64_to_string(-71)) != -71) return 6;
    int64_t dict = rt_dict_new(0);
    if (!rt_dict_set(dict, text, value) || !rt_dict_set(dict, same, 43 << 3) || rt_dict_len(dict) != 1 ||
        rt_len(dict) != 1 || rt_dict_get(dict, text) != 43 << 3 || rt_dict_get(dict, value) != nil) return 7;
    int64_t words = rt_array_new(4 << 3);
    rt_array_push(words, 300 << 3);
    if (rt_typed_words_u64_at(words, 0) != 300 || rt_bytes_u8_at(words, 0) != (300 & 255) || rt_bytes_u8_at(words, 1)) return 8;
    /* PR #234: shared text, enum, array_repeat, and rt_free definitions. */
    static const char utf8_bytes[] = "h\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80\0P";
    int64_t word = rt_string_new((int64_t)(uintptr_t)utf8_bytes, 12);
    int64_t byte_list = rt_string_bytes(word);
    if (rt_string_len(word) != 12 || rt_string_char_count(word) != 6 ||
        ((const char *)(uintptr_t)rt_string_data(word))[11] != 'P' ||
        rt_array_len(byte_list) != 12 || rt_bytes_u8_at(byte_list, 11) != 'P' ||
        rt_array_get(byte_list, 11) != ((int64_t)'P' << 3) ||
        __simple_rt_string_char_code_at(word, 3) != 0x1f600 ||
        rt_string_char_code_at(word, 5) != 'P' ||
        rt_string_char_code_at(word, 6) != 0 ||
        rt_string_char_code_at(word, -1) != 0)
        return 9;
    static const char ascii_line[] __attribute__((aligned(8))) = "0123456789abcdef\xc3\xa9Z";
    int64_t raw_line = (int64_t)(uintptr_t)ascii_line;
    if (rt_string_len(raw_line) != 19 || rt_string_data(raw_line) != raw_line ||
        __simple_rt_string_char_code_at(raw_line, 15) != 'f' ||
        __simple_rt_string_char_code_at(raw_line, 16) != 0xe9 ||
        __simple_rt_string_char_code_at(raw_line, 17) != 'Z')
        return 10;
    if (rt_enum_id(ordinary) != 17 || rt_enum_discriminant(ordinary) != 1 ||
        rt_enum_id(hashed) != 1 || rt_enum_discriminant(hashed) != 2371748697LL ||
        rt_enum_id(nil) != -1 || rt_enum_discriminant(nil) != -1 ||
        rt_enum_id(value) != -1 || rt_enum_discriminant(value) != -1 ||
        rt_enum_id(word) != -1 || rt_enum_discriminant(word) != -1)
        return 11;
    int64_t rep = rt_array_repeat(value, 40);
    if (rt_array_len(rep) != 40 || rt_array_get(rep, 0) != value ||
        rt_array_get(rep, 39) != value || rt_array_get(rep, 40) != nil ||
        rt_array_len(rt_array_repeat(value, -1)) != 0 ||
        rt_array_len(rt_array_repeat(value, INT64_MIN)) != 0)
        return 12;
    rt_free((void *)(uintptr_t)(rep & ~7LL));
    rt_free(0);
    int64_t after_free = rt_array_repeat(1 << 3, 3);
    if (after_free == rep || rt_array_len(after_free) != 3 || rt_array_get(after_free, 2) != (1 << 3))
        return 13;
    /* PR #241: shared rt_array_fill_span and rt_array_write_span. */
    int64_t dst = rt_array_repeat(100 << 3, 8);
    int64_t src = rt_array_repeat(0, 4);
    if (rt_array_fill_span(src, 0, 4, 1) != 4 ||
        rt_array_fill_span(src, 1, 2, 7) != 2 ||
        rt_array_fill_span(src, 0, 0, 99) != 0 ||
        rt_array_fill_span(src, 0, -1, 99) != 0 ||
        rt_array_fill_span(nil, 0, 1, 1) != -1 ||
        rt_array_get(src, 0) != (1 << 3) ||
        rt_array_get(src, 1) != (7 << 3) ||
        rt_array_get(src, 3) != (1 << 3))
        return 14;
    if (rt_array_write_span(dst, src, 3, 1, 3) != 3 ||
        rt_array_get(dst, 2) != (100 << 3) ||
        rt_array_get(dst, 3) != (7 << 3) ||
        rt_array_get(dst, 4) != (7 << 3) ||
        rt_array_get(dst, 5) != (1 << 3) ||
        rt_array_get(dst, 6) != (100 << 3) ||
        rt_array_write_span(dst, src, 100, 100, 0) != 0 ||
        rt_array_write_span(dst, src, 5, 0, 4) != -1 ||
        rt_array_write_span(dst, src, 1, 0, INT64_MAX) != -1 ||
        rt_array_write_span(nil, src, 0, 0, 1) != -1 ||
        rt_array_write_span(dst, nil, 0, 0, 1) != -1)
        return 15;
    if (rt_array_write_span(dst, dst, 2, 3, 3) != 3 ||
        rt_array_get(dst, 2) != (7 << 3) ||
        rt_array_get(dst, 4) != (1 << 3) ||
        rt_array_write_span(dst, dst, 3, 2, 3) != 3 ||
        rt_array_get(dst, 3) != (7 << 3) ||
        rt_array_get(dst, 5) != (1 << 3))
        return 16;
    say("RV64_VALUE_ABI_OK\n");
    __simple_intrinsic_bounds_check(-1, 1);
    say("RV64_BOUNDS_RETURNED\n");
    return 5;
}
