# rt_enum_new ids on 32-bit targets, 2026-12-24

Row: `llvm_32bit_enum_new_ids_passed_as_i64_2026-12-24`. Host: linux aarch64.

## What was run

A probe with arrays (i64, u8, struct), enums, optionals and closures was compiled to LLVM IR by the
compiler source, interpreted by the Rust seed. The IR was built with clang 23 and linked with a small
stand-in runtime, whose `rt_enum_new` has the signature of `src/runtime/runtime.c` and of the SimpleOS
boot files: `(int32_t, int32_t, int64_t)`. The probe prints 22 lines, each only when its value is right.

| Target | Before | With the fix |
|---|---|---|
| host aarch64 | 22 right | 22 right |
| arm32, QEMU virt, `-kernel` | 7 wrong | 22 right |
| riscv32, QEMU virt, `-bios none` | 7 wrong | 22 right |
| x86_32, QEMU pc, `-kernel` | 7 wrong | 22 right |

With a stand-in that takes 64-bit ids all 22 lines were right before the fix on every target, so the
ids are the only fault the probe finds. In the x86_64 and aarch64 IR only the seven `rt_enum_new` calls
and the conversions of their ids change.

## Specs (seed, interpreter)

| Spec | With the fix | Fix undone |
|---|---|---|
| `test/01_unit/compiler/backend/llvm_enum_new_id_width_spec.spl` | 3/3 | 0/3 |
| `test/01_unit/compiler/backend/llvm_runtime_call_matches_declaration_spec.spl` | 2/2 | 1/2 (the comparison check still passes) |

The second spec compares every runtime call in the IR of a module with the declaration of its callee, for
riscv32, arm and x86. Its first case checks that the comparison finds a wrong width.

Five neighbouring backend specs pass with the fix (2/2, 6/6, 1/1, 1/1, 15/15). Three specs in
`test/01_unit/compiler/mir` fail in the same way with and without it: `qualified_enum_is_payload_variant`
(1 of 5), `nogc_enum_payload_transfer` (3 of 3) and `native_rc_level3_enum_box` (1 of 1).

## Limits

- No Stage 2 with the fix exists yet: no compiler binary and no SimpleOS kernel was used. The row stays
  `verification_pending` until one passes.
- These guests are bare programs in QEMU, not real-firmware or board evidence.
- The IR of the probe is one module without optimization passes of the driver.
- The boot runtimes lack functions this probe needs; that is the simple-os row
  `simpleos_boot_runtimes_lack_language_functions_2026-12-24`.
