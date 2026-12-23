# A register name in inline assembly reached LLVM as the text `{name}`

**Status:** VERIFICATION PENDING (P2), found 2026-12-23. All sites are repaired in the sources; a Stage 2 built with the repair has not run yet.

`{{` in a text literal is one brace and starts no interpolation, so `"{{name}}"` prints `{name}`, not `{eax}`. The seed and rc.78 (native) print
the same. A search over `src`, `scripts`, `examples`, `tools` and `test` found these places where the value is meant:

| place | gave | meant |
|---|---|---|
| `src/compiler/70.backend/backend/mir_to_llvm_helpers.spl:100` | `{name}` | `{x0}` |
| `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:1232` | `{name}` | `{x0}` |
| `src/compiler/70.backend/arch_rules.spl:158` | `pc{pred_str}` | the predicate |
| `src/app/ffi_gen.specs/*.spl`, 13 files, 138 lines | `{NL}` in generated Rust | a brace and a new line |
| `data_mod.spl`, `io_full.spl` (2), `process_mod.spl` there | `join("{NL}")`, `split('{NL}')` in Rust | `"\n"`, `'\n'` |
| `cranelift_core.spl:538` there, `sffi_gen/specs/cranelift_codegen.spl:315` | `if value 1 else 0` | `if value { 1 } else { 0 }` |
| `arm_asm.spl`, `riscv_asm.spl`, `riscv32_asm.spl`, `x86_asm.spl` in the backend, no caller | the operand `{i}` | `{0}`, `{1}` |
| `cranelift_core.spl:267` there | the call in `unsafe { f() }` was evaluated, "function not found" | the text |

## Effect

rc.78 on AArch64, `native-build --backend llvm`: `asm volatile("add x0, x9, 1", in(x9) input, out(x0) result)` stops the build with
`llc: could not allocate output register for constraint '{name}'`. The same function with `in(reg)`, `out(reg)` builds and runs. `{name}` is
no register of any target, so the build stops and no wrong code comes out: P2. In the tree `msr.spl` and `volatile_mmio.spl` of
`src/lib/nogc_async_mut_noalloc/baremetal/x86_64` use named registers; no lane builds them. Their `u32` operands had a second fault,
`inline_asm_operand_width_is_native_int_2026-12-24`.
`parse_arch_rules_block` refused every rule ("expected '(' after selector 'pred_str'"); only a spec calls it.

## Runs

Rust seed 21c05364c248, interpreter. `text_brace_names_spec`: 1 of 7 before, 7 of 7 now. `generated_rust_braces_spec`: 0 of 14 before, 8 of 14 after C33,
14 of 14 now; rustfmt parses all 12 sources where it is installed (syntax only, no types). The LLVM text of the repaired compiler for the function above goes through
llc 23 and gives `mov x9, x0; add x0, x9, #1`. No self-hosted compiler was built with the repair.

## Repairs of the lanes C33, C35 and C37

C33 repaired the 13 files of `ffi_gen.specs` (`specs_brace_newline_spec.spl`), C35 the three backend sites
(`backend_brace_interpolation_spec.spl`). Follow-up sites found during Lane C35 scan — **repaired** in Lane C37 (verified by `test/01_unit/compiler/backend/asm_template_placeholders_spec.spl`, `4/4 PASS`):
- `src/compiler/70.backend/backend/arm_asm.spl:89`: `line.replace(r"{" + "{i}" + r"}", regs[i])`
- `src/compiler/70.backend/backend/riscv32_asm.spl:102`: `line.replace(r"{" + "{i}" + r"}", regs[i])`
- `src/compiler/70.backend/backend/riscv_asm.spl:123`: `line.replace(r"{" + "{i}" + r"}", regs[i])`
- `src/compiler/70.backend/backend/x86_asm.spl:102-136`: unified `operand_regs` in declaration order with `line.replace(r"{" + "{i}" + r"}", operand_regs[i])` (eliminates input/output index-0 collision)
