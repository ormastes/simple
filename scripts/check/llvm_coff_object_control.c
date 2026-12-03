#include "../../src/runtime/providers/llvm/coff_object.h"
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    const char *triple = "x86_64-pc-windows-msvc";
    const char ir[] = "target triple = \"x86_64-pc-windows-msvc\"\n"
                      "define i32 @main() { ret i32 42 }\n";
    void *object = NULL;
    size_t size = 0;
    if (argc != 2) return 1;
    if (simple_llvm_coff_object("invalid", 7, triple, "x86-64", "", &object, &size) ||
        object || size) return 2;
    if (simple_llvm_coff_object(ir, sizeof(ir)-1, "aarch64-pc-windows-msvc",
                                "x86-64", "", &object, &size) || object || size) return 3;
    const char *overrides[] = {"\"target-cpu\"=\"haswell\"",
                               "\"target-features\"=\"+avx2\"",
                               "\"tune-cpu\"=\"haswell\""};
    for (size_t i = 0; i < sizeof(overrides)/sizeof(overrides[0]); ++i) {
        char input[512];
        int n = snprintf(input, sizeof(input), "%sdefine i32 @other() %s { ret i32 1 }\n",
                         ir, overrides[i]);
        if (n < 0 || (size_t)n >= sizeof(input) ||
            simple_llvm_coff_object(input, (size_t)n, triple, "x86-64", "", &object, &size) ||
            object || size) return 6;
    }
    if (!simple_llvm_coff_object(ir, sizeof(ir)-1, triple, "x86-64", "",
                                 &object, &size)) return 4;
    const unsigned char *bytes = object;
    int ok = size >= 20 && bytes[0] == 0x64 && bytes[1] == 0x86;
    FILE *out = NULL;
    if (ok) fopen_s(&out, argv[1], "wb");
    ok = out && fwrite(bytes, 1, size, out) == size;
    if (out && fclose(out)) ok = 0;
    simple_llvm_coff_free(object);
    return ok ? 0 : 5;
}
