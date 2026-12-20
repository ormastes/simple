#ifndef SIMPLE_LLVM_COFF_SPLIT_OBJECT_H
#define SIMPLE_LLVM_COFF_SPLIT_OBJECT_H
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
/* Trusted canonical IR, isolated static SDK control with split data/function
 * sections, Windows x64 baseline CPU, O0. Release with simple_llvm_coff_free
 * from the same provider instance. */
int simple_llvm_coff_split_object(const char *ir, size_t length, const char *triple,
                                  const char *cpu, const char *features,
                                  void **object, size_t *size);
#ifdef __cplusplus
}
#endif
#endif
