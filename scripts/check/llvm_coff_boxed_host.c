#include "../../src/runtime/runtime.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int64_t emit(const void *data, size_t size) {
    int64_t input = rt_bytes_from_raw((int64_t)(uintptr_t)data, (int64_t)size);
    return spl_static_llvm_coff_baseline_object_v1(input);
}

int main(int argc, char **argv) {
    int64_t rejected = emit("invalid", 7);
    if (rt_array_len_safe(rejected) != 1) return 1;
    const uint8_t *status = (const uint8_t *)(uintptr_t)
        rt_array_data_ptr((SplArray *)(uintptr_t)rejected);
    if (!status) return 2;
    if (argc == 2 && !strcmp(argv[1], "--unavailable")) return status[0] == 4 ? 0 : 3;
    if (argc != 3 || status[0] != 3) return 4;
    FILE *file = NULL;
    if (fopen_s(&file, argv[1], "rb")) return 5;
    char ir[8192];
    size_t length = fread(ir, 1, sizeof(ir), file);
    int complete = !ferror(file) && feof(file);
    fclose(file);
    if (!complete || !length) return 6;
    int64_t object = emit(ir, length);
    int64_t size = rt_array_len_safe(object);
    const uint8_t *bytes = (const uint8_t *)(uintptr_t)rt_array_data_ptr((SplArray *)(uintptr_t)object);
    if (!bytes || size < 20 || bytes[0] != 0x64 || bytes[1] != 0x86) return 7;
    if (fopen_s(&file, argv[2], "wb")) return 8;
    int ok = fwrite(bytes, 1, (size_t)size, file) == (size_t)size;
    if (fclose(file)) ok = 0;
    return ok ? 0 : 9;
}
