#include "../../../compiler/70.backend/backend_plugin/abi/simple_llvm_ir_object_v1.h"
#include "coff_object.h"
#include "coff_split_object.h"
#include <string.h>

static int supports(const simple_llvm_ir_object_request_v1 *r) {
    const uint64_t flags = SIMPLE_LLVM_IR_FUNCTION_SECTIONS | SIMPLE_LLVM_IR_DATA_SECTIONS |
        SIMPLE_LLVM_IR_ADDRSIG | SIMPLE_LLVM_IR_INIT_ARRAY | SIMPLE_LLVM_IR_CFG_FROM_MODULE |
        SIMPLE_LLVM_IR_UNWIND_FROM_MODULE;
    return r && r->version == 1 && r->size == sizeof(*r) &&
        r->triple && !strcmp(r->triple, "x86_64-pc-windows-msvc") &&
        r->cpu && !strcmp(r->cpu, "x86-64") && r->features && !*r->features &&
        r->target_abi && !*r->target_abi && r->optimization == 0 && r->ir_pipeline == 0 &&
        r->relocation == 0 && r->code_model == 0 && r->flags == flags;
}

static int emit(const simple_llvm_ir_object_request_v1 *r, const char *ir, size_t ir_size,
                void **object, size_t *object_size) {
    if (!object || !object_size) return SIMPLE_LLVM_IR_OBJECT_INVALID;
    *object = NULL;
    *object_size = 0;
    if (!r || !ir || !ir_size) return SIMPLE_LLVM_IR_OBJECT_INVALID;
    if (!supports(r)) return SIMPLE_LLVM_IR_OBJECT_UNSUPPORTED;
    if (!simple_llvm_coff_split_object(ir, ir_size, r->triple, r->cpu, r->features,
                                       object, object_size))
        return SIMPLE_LLVM_IR_OBJECT_EMISSION_FAILED;
    return SIMPLE_LLVM_IR_OBJECT_OK;
}

const simple_llvm_ir_object_provider_v1 *simple_static_llvm_coff_provider_v1(void) {
    static const simple_llvm_ir_object_provider_v1 provider = {
        1, sizeof(provider), "simple.llvm-ir-object.coff-x64.llvm-23.1.2.split-o0.v1",
        supports, emit, simple_llvm_coff_free
    };
    return &provider;
}
