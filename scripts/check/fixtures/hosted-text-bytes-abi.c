/* Real hosted/native provider-pair regression; no mock text or array owner. */
#include "runtime.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

extern bool rt_io_file_write_all(int64_t fd, const uint8_t *data, uint64_t size);
extern int64_t rt_bytes_to_text(int64_t bytes_value);

static int check(const uint8_t *source, size_t length, int code) {
    int64_t text = rt_string_new(source, length);
    int64_t bytes = rt_text_to_bytes(text);
    if (rt_array_len_safe(bytes) != (int64_t)length) return code;
    const uint8_t *actual = (const uint8_t *)(uintptr_t)
        rt_array_data_ptr((SplArray *)(uintptr_t)bytes);
    if (length && (!actual || memcmp(actual, source, length))) return code + 1;
    int64_t roundtrip = rt_bytes_to_text(bytes);
    if (rt_string_len(roundtrip) != (int64_t)length) return code + 2;
    if (length && memcmp(rt_string_data(roundtrip), source, length)) return code + 3;
    return 0;
}

static int check_counted_descriptor(void) {
    static const uint8_t value[] = {'A', 0, 'B', 0xc3, 0xa9, '\n'};
    int pair[2];
    if (pipe(pair) != 0) return 51;
    FILE *reader = fdopen(pair[0], "rb");
    if (!reader) {
        close(pair[0]);
        close(pair[1]);
        return 52;
    }

    /* Raw storage needs its independent extent. An owned text carries its own. */
    int64_t text = rt_string_new(value, sizeof(value));
    int64_t count = rt_string_len(text);
    const uint8_t *data = rt_string_data(text);
    int status = 0;
    if (count != (int64_t)sizeof(value) || data == NULL) status = 53;
    else if (!rt_io_file_write_all(pair[1], value, sizeof(value)) ||
             !rt_io_file_write_all(pair[1], data, (uint64_t)count)) status = 54;
    else if (!rt_io_file_write_all(pair[1], NULL, 0) ||
             rt_io_file_write_all(pair[1], NULL, 1) ||
             rt_io_file_write_all(-1, NULL, 0) ||
             rt_io_file_write_all(pair[0], value, sizeof(value))) status = 55;

    close(pair[1]);
    uint8_t output[2 * sizeof(value)];
    if (!status && (fread(output, 1, sizeof(output), reader) != sizeof(output) ||
                    memcmp(output, value, sizeof(value)) != 0 ||
                    memcmp(output + sizeof(value), value, sizeof(value)) != 0 ||
                    fgetc(reader) != EOF || ferror(reader))) status = 56;
    fclose(reader);
    return status;
}

int main(void) {
    static const uint8_t ascii[] = {'p', 'k', 'g'};
    static const uint8_t nul[] = {'a', 0, 'b'};
    static const uint8_t unicode[] = {0xc3, 0xa9, 0xf0, 0x9f, 0x98, 0x80};
    int status = check(ascii, sizeof(ascii), 11);
    if (!status) status = check(nul, sizeof(nul), 21);
    if (!status) status = check(unicode, sizeof(unicode), 31);
    if (!status) status = check((const uint8_t *)"", 0, 41);
    if (!status) status = check_counted_descriptor();
    if (status) return status;
    puts("PASS: counted descriptor writes preserve embedded NUL and report errors");
    puts("PASS: hosted text/bytes ABI ASCII, embedded NUL, UTF-8, empty and roundtrip");
    return 0;
}
