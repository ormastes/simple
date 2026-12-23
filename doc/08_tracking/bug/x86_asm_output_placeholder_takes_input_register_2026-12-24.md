# An output placeholder in x86_asm.spl takes the register of an input

**Status:** OPEN 2026-12-24 (P3). Found by reading; not run.

`X86AsmGenerator.generate` in `src/compiler/70.backend/backend/x86_asm.spl` keeps two lists, `input_regs` and `output_regs`, and numbers both from zero.
It replaces `{0}` with the first input and then with the first output. With one input and one output, the second pass finds no `{0}`,
and the output has no number of its own. `riscv_asm.spl`, `riscv32_asm.spl` and `arm_asm.spl` use one list.

No caller of the generator was found: the LLVM backend writes inline assembly in `aggregate_intrinsics.spl`. Only `text_brace_names_spec` runs it,
with two inputs.

Either number the operands in one list, in the order of `InlineAsm.operands`, or delete the generator, its allocator and its export.
