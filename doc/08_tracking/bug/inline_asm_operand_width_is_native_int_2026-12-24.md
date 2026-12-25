# An inline assembly operand was written as the native integer, whatever its type

**Status:** closed 2026-12-26 (P2), found by review 84 on 2026-12-24, repaired the same day.

The LLVM backend of the self-hosted compiler gave each `asm` operand and result the type of the native integer. For a `u32` variable that is
`i64 %l1` for a value of type i32, and llc refuses the module: "'%l1' defined with type 'i32' but expected 'i64'". The build stops; no wrong
code comes out. The LLVM lane of the Rust seed uses the type of the value.

`msr_read`, `msr_write` and `rdtsc` in `src/lib/nogc_async_mut_noalloc/baremetal/x86_64/msr.spl`, and `mmio_load32` and `mmio_store32` in
`volatile_mmio.spl` there, have such operands. They also need the named registers of `text_literal_prints_the_name_in_braces_2026-12-23`.

## Priority

P2, because no lane builds these files today: in this tree only the host spec `csr_intrinsics_spec` imports `msr.spl`, with a scripted shim,
only the package's own `mod.spl` and `__init__.spl` name `volatile_mmio.spl`, and simple-os `main` imports nothing from the package. A lane that starts to use them makes this P1.

## Repair and runs

`llvm_inline_asm_impl` takes the type of the operand and of the result variable. Seed 21c05364c248, interpreter:
`inline_asm_operand_width_spec` 1 of 3 before, 3 of 3 now (7 of 7 with the cases below). The LLVM text of the whole of `msr.spl`, `volatile_mmio.spl` and `barrier.spl` passes
llc 23 for x86_64-unknown-none; `rdmsr` is `call { i32, i32 } asm sideeffect "rdmsr", "={eax},={edx},{ecx}"(i32 %l1)`.

`inout(reg) a => o` with `a` narrower than `o` was refused before the repair and was then accepted with undefined upper bits: -5 of type i32 gave
4294967291 in an i64 (review 84). The tied input is now extended to the type of the output, after the sign of `a`. The LLVM text built with
clang 23 on aarch64 at -O0 and -O2 gives -5, 4294967291, -5 and 251 for i32, u32, i8 and u8. A wider integer `a` keeps its type.
A float tied to another type is refused with a message, because a conversion would change the bits that the assembly reads.

On AArch64 a `u32` in a general register is printed as the x register, and its upper half is not defined, as with the seed and with clang.

Closed on 2026-12-26: the admitted Stage 2 of source e8138068680 (sha256 997d73348f4e) builds the fixture on aarch64 with
`native-build --backend llvm --entry test/fixtures/repro/rel100_c21f_b/inline_asm_u32_operand.spl --entry-closure`, and it prints 12. rc.78 and simple-p3
refuse it with the llc error above. Not run: x86_64, a bare-metal build of `msr.spl` or `volatile_mmio.spl`, Cranelift, a Phase 3 binary.
