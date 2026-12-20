#include "../../src/compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int refuses(const simple_llvm_ir_object_provider_v1 *p,
                   const simple_llvm_ir_object_request_v1 *r) {
    size_t size = 1;
    void *bytes = &size;
    return !p->supports(r) &&
        p->emit(r, "x", 1, &bytes, &size) == SIMPLE_LLVM_IR_OBJECT_UNSUPPORTED &&
        !bytes && size == 0;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    const simple_llvm_ir_object_provider_v1 *p = simple_static_llvm_coff_provider_v1();
    if (!p || p->version != 1 || p->size != sizeof(*p) || !p->contract ||
        !p->supports || !p->emit || !p->release) return 2;
    simple_llvm_ir_object_request_v1 request = {
        1, sizeof(request), "x86_64-pc-windows-msvc", "x86-64", "", "", 0, 0, 0, 0,
        SIMPLE_LLVM_IR_FUNCTION_SECTIONS | SIMPLE_LLVM_IR_DATA_SECTIONS | SIMPLE_LLVM_IR_ADDRSIG |
        SIMPLE_LLVM_IR_INIT_ARRAY | SIMPLE_LLVM_IR_CFG_FROM_MODULE | SIMPLE_LLVM_IR_UNWIND_FROM_MODULE
    };
    if (!p->supports(&request)) return 3;
    simple_llvm_ir_object_request_v1 bad = request;
    for (unsigned bit = 0; bit < 7; ++bit) {
        bad.flags = request.flags ^ (UINT64_C(1) << bit);
        if (!refuses(p, &bad)) return 4;
    }
    simple_llvm_ir_object_request_v1 incompatible[11];
    for (size_t i = 0; i < sizeof(incompatible)/sizeof(incompatible[0]); ++i)
        incompatible[i] = request;
    incompatible[0].version++;
    incompatible[1].size--;
    incompatible[2].triple = "aarch64-pc-windows-msvc";
    incompatible[3].cpu = "haswell";
    incompatible[4].features = "+avx2";
    incompatible[5].target_abi = "gnu";
    incompatible[6].optimization = 2;
    incompatible[7].ir_pipeline = 1;
    incompatible[8].relocation = 1;
    incompatible[9].code_model = 1;
    incompatible[10].target_abi = NULL;
    for (size_t i = 0; i < sizeof(incompatible)/sizeof(incompatible[0]); ++i)
        if (!refuses(p, &incompatible[i])) return 5;

    void *bytes = NULL;
    size_t size = 0;
    if (p->emit(&request, "bad", 3, &bytes, &size) != SIMPLE_LLVM_IR_OBJECT_EMISSION_FAILED ||
        bytes || size) return 15;
    /* This diagnostic has one small canonical IR fixture. Reject larger
     * inputs instead of truncating them or guessing their length. */
    char ir[8192];
    FILE *input = NULL;
    if (fopen_s(&input, argv[1], "rb")) return 16;
    size_t length = fread(ir, 1, sizeof(ir), input);
    int complete = !ferror(input) && feof(input);
    fclose(input);
    if (!complete || !length) return 17;
    if (p->emit(&request, ir, length, &bytes, &size) != SIMPLE_LLVM_IR_OBJECT_OK) return 18;
    FILE *out = NULL;
    int ok = !fopen_s(&out, argv[2], "wb") && fwrite(bytes, 1, size, out) == size;
    if (out && fclose(out)) ok = 0;
    p->release(bytes);
    return ok ? 0 : 19;
}
