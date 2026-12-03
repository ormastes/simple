#ifndef SIMPLE_LLVM_IR_OBJECT_V1_H
#define SIMPLE_LLVM_IR_OBJECT_V1_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A statically linked canonical-IR object port. Its input is trusted, already
 * lowered LLVM IR. No MIR serialization or dynamic plugin entry is involved. */
enum simple_llvm_ir_object_flags_v1 {
    SIMPLE_LLVM_IR_FUNCTION_SECTIONS = 1u << 0,
    SIMPLE_LLVM_IR_DATA_SECTIONS = 1u << 1,
    SIMPLE_LLVM_IR_ADDRSIG = 1u << 2,
    SIMPLE_LLVM_IR_INIT_ARRAY = 1u << 3,
    SIMPLE_LLVM_IR_CFG_FROM_MODULE = 1u << 4,
    SIMPLE_LLVM_IR_UNWIND_FROM_MODULE = 1u << 5
};

typedef struct {
    uint32_t version, size;
    /* Explicit target facts. The default target ABI and an empty feature
     * list are each expressed by an empty string. NULL means unspecified. */
    const char *triple, *cpu, *features, *target_abi;
    /* V1 value zero selects O0, no IR passes, default relocation and default
     * code model, respectively. Other values require independent support. */
    uint32_t optimization, ir_pipeline, relocation, code_model;
    uint64_t flags;
} simple_llvm_ir_object_request_v1;

enum simple_llvm_ir_object_status_v1 {
    SIMPLE_LLVM_IR_OBJECT_OK = 0,
    SIMPLE_LLVM_IR_OBJECT_INVALID = 1,
    SIMPLE_LLVM_IR_OBJECT_UNSUPPORTED = 2,
    SIMPLE_LLVM_IR_OBJECT_EMISSION_FAILED = 3
};

typedef struct {
    uint32_t version, size;
    /* Identifies the implementation contract. Persistent cache admission
     * also requires the identity of the linked compiler/provider artifact. */
    const char *contract;
    int (*supports)(const simple_llvm_ir_object_request_v1 *);
    int (*emit)(const simple_llvm_ir_object_request_v1 *, const char *ir,
                size_t ir_size, void **object, size_t *object_size);
    void (*release)(void *object);
} simple_llvm_ir_object_provider_v1;

/* Resolved at link time only by a host explicitly composing this provider.
 * A successful emit transfers the buffer to that host, which releases it
 * through this same descriptor. */
const simple_llvm_ir_object_provider_v1 *simple_static_llvm_coff_provider_v1(void);

#ifdef __cplusplus
}
#endif
#endif
