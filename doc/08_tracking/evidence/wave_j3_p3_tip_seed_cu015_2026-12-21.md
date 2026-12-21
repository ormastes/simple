# Wave J Lane J3 — Post-Dec-5 Tip-Seed P3 CU-015 Verification Evidence

- **Date:** `2026-12-21`
- **Session ID:** `wave-j3-p3-tip-seed-cu015`
- **Branch:** `work/rel100-carbon-wave-j3-p3-tip-seed-cu015-20261221`
- **Base Commit (`source_sha`):** `f1b0aa8e16fa23995841a4e31bf532fc81039c9a`
- **Environment:** `linux_aarch64` (host `linux_aarch64`, NVIDIA GB10 GPU)
- **Tip Rust Seed (`<tip-seed>`):** `sha256: c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e` (zero `cargo` runs; zero Rust source edits)

---

## Summary Dispositions

| # | Bug ID | Priority | Disposition | Policy Verdict | Live Evidence Summary |
|---|---|---|---|---|---|
| 1 | `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27` | P3 | **CLOSED (`fixed`)** | `allowed_route_complete` | Strict JIT probe matches interpreter verbatim (14/14 lines, `rc=0`, zero drop). Reproducer `f64_option_some_print_sink_spec.spl` `3/3 PASS`; prevention `f64_option_some_print_sink_parity_spec.spl` `1/1 PASS`. |
| 2 | `match_arm_enum_variants_not_scoped_2026-12-05` | P3 | **CLOSED (`fixed`)** | `allowed_route_complete` | Live interpreter probe rejects `Arm.P` after match arm exits (`rc=1`, `variable \`Arm\` not found`). Reproducer `match_arm_enum_variant_scope_repro_spec.spl` `2/2 PASS`; prevention `match_arm_enum_variant_scope_prevention_spec.spl` `3/3 PASS`. |
| 3 | `interface_param_name_flagged_as_common_mistake_2026-12-12` | P3 | **CLOSED (`fixed`)** | `allowed_common_global` | Rebuilt tip seed `check` and interpreter `run` of `src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl` exit `rc=0` with zero `'Replace interface with trait'` diagnostics; standalone `test_iface(path, interface, member)` prints `60` (`rc=0`) on both interpreter and strict JIT. Specs: `common_mistake_interface_identifier_spec.spl` `4/4 PASS`; `common_mistake_error_hint_spec.spl` `11/11 PASS`. |
| 4 | `asm_block_form_discards_operand_constraints_2026-09-01` | P3 | **HELD (`verification_pending`)** | `refused_contradictory_failure` | `out(reg)`, `inout(reg)`, `lateout(reg)`, named `a = in(reg)`, and leading `in(reg)` (line 1) all reject with `E-ASM-OPERANDS-UNSUPPORTED` (`rc=1`) on `compile --backend=cranelift`; volatile-only control compiles cleanly (`rc=0`, emits `.o`). **FAIL:** unnamed `in(reg) x` *after* an instruction string (second Symptom reproducer + 7 real baremetal/kernel files in `src/`) still fails to parse (`Syntax error: unsupported statement in inline asm block; expected an instruction string or operand constraint`, `rc=1`) because `TokenKind::In` after a string literal is parsed as `BinOp::In`. |

**Totals:** `3` CLOSED (`fixed`), `1` HELD (`verification_pending`).

---

## Detailed Verification Results

### 1. `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27` — CLOSED (`fixed`)

- **Direct tip-seed probes (`SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run <tmp>/p1.spl`: `rc=0`, zero drop/fallback/error lines on stderr, prints all 14 lines:
    `Option::Some(0.1)`, `i=Option::Some(0.1)`, `Option::Some(1.0)`, `i=Option::Some(1.0)`, `Option::Some(NaN)`, `i=Option::Some(NaN)`, `Option::Some(-0.0)`, `i=Option::Some(-0.0)`, `Option::Some(0.1)`, `i=Option::Some(0.1)`, `Option::Some(0.1)`, `i=Option::Some(0.1)`, `Option::None`, `i=Option::None`.
  - `SIMPLE_EXECUTION_MODE=interpreter <tip-seed> run <tmp>/p1.spl`: `rc=0`, `diff -u` reports exact byte-for-byte parity.
- **CU-015 specs on `<tip-seed>` (`--mode=interpreter`):**
  - Reproducer: `test/01_unit/language/f64_option_some_print_sink_spec.spl` — `outcome=OK executed=3 passed=3 failed=0` (`rc=0`).
  - Prevention (new): `test/01_unit/language/f64_option_some_print_sink_parity_spec.spl` — `outcome=OK executed=1 passed=1 failed=0` (`rc=0`, uses `std.spec.engine_probe.run_under_engine` with `SIMPLE_JIT_STRICT=1` and `env_remove_process` restore, asserts `not err.contains("whole module dropped to the interpreter")`).
- **Additional observation (not cited as `close_evidence`):**
  - Existing `test/01_unit/language/f64_option_some_exact_payload_spec.spl` (`@tag:in-development`) ran `executed=3 passed=2 failed=1` (`rc=1`): JIT passed (`mismatch 0 f32 0`), interpreter reported `mismatch 0 f32 2` (separate `f32` precision issue unrelated to the print/interpolation sink).
- **Historical receipts preserved:** `rcpt_l2_b6_runtime_sink_20261219`, `rcpt_l2_b6_jit_payload_20261219`, `rcpt_l2_b6_sspec_20261219`.
- **New receipts:** `rcpt_j3_b1_print_sink_20261221` (interpreter, 3), `rcpt_j3_b1_parity_jit_20261221` (jit/cranelift, 1).
- **Resolved blocker removed:** `blk_cu015_two_spl_specs_post_dec05_seed`.

### 2. `match_arm_enum_variants_not_scoped_2026-12-05` — CLOSED (`fixed`)

- **Direct tip-seed probe:**
  - `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0 SIMPLE_EXECUTION_MODE=interpreter <tip-seed> run <tmp>/p2.spl` (declares `enum Arm: P; Q` inside `match 1: case 1:`, then reads `Arm.P` after the match): `rc=1`, `error: semantic: <tmp>/p2.spl:10:5: variable \`Arm\` not found`.
- **CU-015 specs on `<tip-seed>` (`--mode=interpreter`):**
  - Reproducer (new): `test/01_unit/compiler/interpreter/match_arm_enum_variant_scope_repro_spec.spl` — `outcome=OK executed=2 passed=2 failed=0` (`rc=0`; verifies `Arm.P` resolves inside the arm and fails with `Arm` / `not found` after the match).
  - Prevention (new): `test/01_unit/compiler/interpreter/match_arm_enum_variant_scope_prevention_spec.spl` — `outcome=OK executed=3 passed=3 failed=0` (`rc=0`; verifies outer enum restoration after match-arm shadowing, `if`-block enum non-leak, and nested match-arm enum non-leak).
- **Historical receipts preserved:** `rcpt_l2_b1_cargo_20261219` (47/47 Rust `interpreter_enum_static_block_scope`).
- **New receipts:** `rcpt_j3_b2_repro_20261221` (interpreter, 2), `rcpt_j3_b2_prevention_20261221` (interpreter, 3).
- **Resolved blocker removed:** `blk_cu015_two_spl_specs_post_dec05_seed`.

### 3. `interface_param_name_flagged_as_common_mistake_2026-12-12` — CLOSED (`fixed`)

- **Direct tip-seed probes (`SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0`):**
  - `<tip-seed> check src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl`: `rc=0`, zero `'Replace interface with trait'` diagnostics.
  - `SIMPLE_EXECUTION_MODE=interpreter <tip-seed> run src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl`: `rc=0`, zero `'Replace interface with trait'` diagnostics.
  - Standalone `fn test_iface(path: i64, interface: i64, member: i64) -> i64: path + interface + member`: prints `60` with `rc=0` on both `interpreter` and strict `jit` (`SIMPLE_JIT_STRICT=1`).
- **CU-015 specs on `<tip-seed>` (`--mode=interpreter`):**
  - Reproducer: `test/01_unit/compiler/parser/common_mistake_interface_identifier_spec.spl` — `outcome=OK executed=4 passed=4 failed=0` (`rc=0`).
  - Prevention: `test/01_unit/compiler/parser/common_mistake_error_hint_spec.spl` — `outcome=OK executed=11 passed=11 failed=0` (`rc=0`).
- **Historical receipts preserved:** `rcpt_w3a_b5_iface_20261219`, `rcpt_w3a_b5_hint_20261219`, and `rcpt_w3a_b5_seed_repro_20261219` (marked `stale`, superseded by `rcpt_j3_b3_seed_e2e_20261221` on the rebuilt tip seed).
- **New receipts:** `rcpt_j3_b3_iface_20261221` (interpreter, 4), `rcpt_j3_b3_hint_20261221` (interpreter, 11), `rcpt_j3_b3_seed_e2e_20261221` (interpreter, 2).
- **Scope selectors added:** explicit `interp` (`stage=seed`, `execution=interpreter`) and `rebuilt_seed` (`stage=seed`, `execution=interpreter`) matching every non-empty `route_ref`.
- **Resolved blocker removed:** `blk_w3a_b5_seed_redeploy`.

### 4. `asm_block_form_discards_operand_constraints_2026-09-01` — HELD (`verification_pending`)

- **Direct tip-seed Cranelift object-compile probes (`<tip-seed> compile <probe> -o <out>.o --backend=cranelift`):**

| Form inside `asm volatile:` | Result | Exit Code |
|---|---|---|
| `"nop"\n    out(reg) x` | `E-ASM-OPERANDS-UNSUPPORTED` (loud codegen rejection) | `1` |
| `"nop"\n    inout(reg) x` | `E-ASM-OPERANDS-UNSUPPORTED` (loud codegen rejection) | `1` |
| `"nop"\n    lateout(reg) x` | `E-ASM-OPERANDS-UNSUPPORTED` (loud codegen rejection) | `1` |
| `"nop"\n    a = in(reg) x` (named input) | `E-ASM-OPERANDS-UNSUPPORTED` (loud codegen rejection) | `1` |
| `in(reg) x\n    "nop"` (unnamed input as line 1) | `E-ASM-OPERANDS-UNSUPPORTED` (loud codegen rejection) | `1` |
| `"nop"` (volatile-only control) | `Compiled ... -> .o` (9324 bytes) | `0` |
| `"invlpg [{addr}]"\n    in(reg) v` (unnamed input after instr) | **PARSE ERROR:** `unsupported statement in inline asm block; expected an instruction string or operand constraint` | `1` |
| `"invlpg [{0}]"\n    in(reg) v` (unnamed input after instr) | **PARSE ERROR:** `unsupported statement in inline asm block; expected an instruction string or operand constraint` | `1` |
| `"nop"\n    in(reg) v` (unnamed input after instr) | **PARSE ERROR:** `unsupported statement in inline asm block; expected an instruction string or operand constraint` | `1` |

- **Root cause of HOLD:**
  - When unnamed `in(reg) <expr>` follows an instruction string inside an `asm:` block, `TokenKind::In` is consumed as `BinOp::In` (`src/compiler_rust/parser/src/expressions/binary.rs:273,297` / `no_paren.rs:428`) attaching `in(reg)` to the preceding string literal, producing a non-`Expr::Call` statement that `extract_asm_block_contents` (`src/compiler_rust/parser/src/stmt_parsing/asm.rs:713-760`) rejects with `Syntax error: unsupported statement in inline asm block; expected an instruction string or operand constraint`.
  - That exact form (`"..."\n    in(reg) <expr>`) is the second reproducer in the bug doc's `## Symptom` AND appears in 7 real baremetal/kernel files:
    - `src/lib/nogc_async_mut_noalloc/baremetal/x86/boot_impl.spl:87-90`
    - `src/lib/nogc_async_mut_noalloc/baremetal/arm/startup.spl:89-90`
    - `src/lib/nogc_async_mut_noalloc/baremetal/riscv/startup.spl:166-169,270,334`
    - `src/lib/nogc_async_mut_noalloc/baremetal/riscv32/startup.spl:150-153,253,317`
    - `src/os/kernel/arch/cortex_m33/boot.spl:64`
    - `src/os/kernel/arch/riscv64/context.spl:220-233`
    - `src/os/kernel/arch/arm/cpu.spl:35,56`
  - Existing `test/01_unit/compiler/native/inline_asm_constraints_spec.spl` and `inline_asm_spec.spl` only assert `code.contains(...)` on string literals and do not exercise parsing or codegen.
- **Additional runtime note:**
  - `native-build --backend=cranelift` timed out at 30s on the debug/bootstrap seed due to full driver startup; direct `<tip-seed> compile --backend=cranelift` ran cleanly in <1s per probe.
  - Strict JIT execution of volatile-only `asm volatile: "nop"` panicked in `cranelift-jit` (`can't resolve symbol __simple_asm_...`, `rc=141`); not used for closing.
- **Blockers:** preserved `blk_cu015_two_spl_specs_post_dec05_seed` and added `blk_j3_asm_block_unnamed_in_after_instr`.
- **Historical receipts preserved:** `rcpt_l2_b9_parser_20261219`, `rcpt_l2_b9_codegen_20261219`, `rcpt_l2_b9_pure_simple_20261219`.
- **New receipts:** `rcpt_j3_b4_cranelift_forms_20261221` (pass, 6, native/cranelift), `rcpt_j3_b4_unnamed_in_after_instr_20261221` (fail, 3, native/cranelift).
