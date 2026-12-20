#include "coff_module_private.h"
#include "coff_split_object.h"
#include <llvm/ADT/SmallVector.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/Module.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <cstdlib>
#include <cstring>
#include <memory>

// Both this owner and the C parser must link the same static LLVM SDK.
static void emit_split(LLVMModuleRef handle, const char *triple_name, const char *cpu,
                       const char *features, void **object, size_t *size) {
    auto &module = *llvm::unwrap(handle);
    llvm::Triple triple(triple_name);
    std::string error;
    const auto *target = llvm::TargetRegistry::lookupTarget(triple, error);
    if (!target) return;
    llvm::TargetOptions options;
    options.FunctionSections = true;
    options.DataSections = true;
    options.EmitAddrsig = true;
    options.UseInitArray = true;
    std::unique_ptr<llvm::TargetMachine> machine(target->createTargetMachine(
        triple, cpu, features, options, std::nullopt, std::nullopt, llvm::CodeGenOptLevel::None));
    if (!machine) return;
    auto layout = machine->createDataLayout();
    if (!module.getDataLayoutStr().empty() && module.getDataLayout() != layout) return;
    module.setDataLayout(layout);
    llvm::SmallVector<char, 0> bytes;
    llvm::raw_svector_ostream stream(bytes);
    llvm::legacy::PassManager passes;
    if (machine->addPassesToEmitFile(passes, stream, nullptr, llvm::CodeGenFileType::ObjectFile))
        return;
    passes.run(module);
    if (!bytes.empty() && (*object = std::malloc(bytes.size()))) {
        std::memcpy(*object, bytes.data(), bytes.size());
        *size = bytes.size();
    }
}

int simple_llvm_coff_split_object(const char *ir, size_t length, const char *triple,
                                  const char *cpu, const char *features,
                                  void **object, size_t *size) {
    return simple_coff_with_module(ir, length, triple, cpu, features, object, size, emit_split);
}
