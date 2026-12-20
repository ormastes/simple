#ifndef SIMPLE_LLVM_COFF_OBJECT_H
#define SIMPLE_LLVM_COFF_OBJECT_H
#include <stddef.h>

/* Optional Windows LLVM 23.1.2 control profile for trusted compiler-generated
 * IR. This is not an instruction validator or sandbox. Emits unoptimized canonical
 * IR using the default relocation and code models. The caller owns *object
 * on success and releases it with simple_llvm_coff_free. */
int simple_llvm_coff_object(const char *ir, size_t length, const char *triple,
                            const char *cpu, const char *features,
                            void **object, size_t *object_size);
void simple_llvm_coff_free(void *object);
#endif
