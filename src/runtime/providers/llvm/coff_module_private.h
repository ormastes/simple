#ifndef SIMPLE_LLVM_COFF_MODULE_PRIVATE_H
#define SIMPLE_LLVM_COFF_MODULE_PRIVATE_H
#include <llvm-c/Types.h>
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef void (*simple_coff_emitter)(LLVMModuleRef module, const char *triple,
                                    const char *cpu, const char *features,
                                    void **object, size_t *size);
int simple_coff_with_module(const char *ir, size_t length, const char *triple,
                            const char *cpu, const char *features,
                            void **object, size_t *size, simple_coff_emitter emit);
#ifdef __cplusplus
}
#endif
#endif
