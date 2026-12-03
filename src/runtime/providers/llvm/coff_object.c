#include "coff_object.h"
#include "coff_module_private.h"
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>

static INIT_ONCE x86_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK initialize_x86(PINIT_ONCE once, PVOID arg, PVOID *context) {
    (void)once;
    (void)arg;
    (void)context;
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    LLVMInitializeX86AsmPrinter();
    LLVMInitializeX86AsmParser();
    return TRUE;
}

void simple_llvm_coff_free(void *object) { free(object); }

int simple_coff_with_module(const char *ir, size_t length, const char *triple,
                            const char *cpu, const char *features,
                            void **object, size_t *object_size, simple_coff_emitter emit) {
    if (!object || !object_size) return 0;
    *object = NULL;
    *object_size = 0;
    if (!ir || !length || !triple || !cpu || !features ||
        strcmp(triple, "x86_64-pc-windows-msvc") ||
        strcmp(cpu, "x86-64") || *features) return 0;
    unsigned major, minor, patch;
    LLVMGetVersion(&major, &minor, &patch);
    if (major != 23 || minor != 1 || patch != 2 ||
        !InitOnceExecuteOnce(&x86_once, initialize_x86, NULL, NULL)) return 0;

    LLVMContextRef context = LLVMContextCreate();
    LLVMMemoryBufferRef input = LLVMCreateMemoryBufferWithMemoryRangeCopy(ir, length, "simple");
    LLVMModuleRef module = NULL;
    char *message = NULL;
    if (LLVMParseIRInContext2(context, input, &module, &message)) goto cleanup;
    if (strcmp(LLVMGetTarget(module), triple)) goto cleanup;
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, NULL)) goto cleanup;
    for (LLVMValueRef fn = LLVMGetFirstFunction(module); fn; fn = LLVMGetNextFunction(fn)) {
        static const char *const overrides[] = {"target-cpu", "target-features", "tune-cpu"};
        for (size_t i = 0; i < sizeof(overrides)/sizeof(overrides[0]); ++i) {
            if (LLVMGetStringAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                              overrides[i], (unsigned)strlen(overrides[i])))
                goto cleanup;
        }
    }
    emit(module, triple, cpu, features, object, object_size);
cleanup:
    if (message) LLVMDisposeMessage(message);
    if (module) LLVMDisposeModule(module);
    LLVMDisposeMemoryBuffer(input);
    LLVMContextDispose(context);
    return *object != NULL;
}

static void emit_default(LLVMModuleRef module, const char *triple, const char *cpu,
                         const char *features, void **object, size_t *object_size) {
    LLVMTargetMachineRef machine = NULL;
    LLVMTargetDataRef layout = NULL;
    LLVMMemoryBufferRef output = NULL;
    char *message = NULL;
    char *layout_text = NULL;
    LLVMTargetRef target;
    if (LLVMGetTargetFromTriple(triple, &target, &message)) goto cleanup;
    machine = LLVMCreateTargetMachine(target, triple, cpu, features, LLVMCodeGenLevelNone,
                                      LLVMRelocDefault, LLVMCodeModelDefault);
    if (!machine) goto cleanup;
    layout = LLVMCreateTargetDataLayout(machine);
    layout_text = LLVMCopyStringRepOfTargetData(layout);
    const char *module_layout = LLVMGetDataLayoutStr(module);
    if (*module_layout && strcmp(module_layout, layout_text)) goto cleanup;
    LLVMSetDataLayout(module, layout_text);
    if (LLVMTargetMachineEmitToMemoryBuffer(machine, module, LLVMObjectFile,
                                            &message, &output)) goto cleanup;
    size_t size = LLVMGetBufferSize(output);
    if (size && (*object = malloc(size))) {
        memcpy(*object, LLVMGetBufferStart(output), size);
        *object_size = size;
    }
cleanup:
    if (output) LLVMDisposeMemoryBuffer(output);
    if (layout_text) LLVMDisposeMessage(layout_text);
    if (layout) LLVMDisposeTargetData(layout);
    if (machine) LLVMDisposeTargetMachine(machine);
    if (message) LLVMDisposeMessage(message);
}

int simple_llvm_coff_object(const char *ir, size_t length, const char *triple,
                            const char *cpu, const char *features,
                            void **object, size_t *object_size) {
    return simple_coff_with_module(ir, length, triple, cpu, features, object, object_size,
                                   emit_default);
}
