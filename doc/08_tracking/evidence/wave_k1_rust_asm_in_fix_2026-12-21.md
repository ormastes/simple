# Wave K Lane K1 — Rust Parser Fix for `asm:` Post-Instruction Unnamed `in(reg)`

- **Date:** `2026-12-21`
- **Session ID:** `wave-k1-rust-asm-in-fix`
- **Branch:** `work/rel100-carbon-wave-k1-rust-asm-in-fix-20261221`
- **Base Commit (`source_sha`):** `e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`
- **Environment:** `linux_aarch64` (`Linux aarch64`)
- **Rebuilt Rust Seed SHA-256 (`K1_NEW_SEED_SHA`):** `c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`
- **Bug Closed:** `asm_block_form_discards_operand_constraints_2026-09-01` (`CLOSED (P3)`, `fixed` / `closed`, `allowed_common_global`)

---

## Root Cause (Corrected from Wave J3)

- Inside `asm:` block bodies (`Parser::parse_asm` sets `self.in_asm_block_body = true` at `src/compiler_rust/parser/src/stmt_parsing/asm.rs:73`), an instruction string (or preceding operand) followed on the next line by unnamed `in(reg) <expr>` hit `Parser::skip_leading_comparison_continuation` (`src/compiler_rust/parser/src/expressions/binary.rs:263-282` pre-fix, `:263-290` post-fix).
- Because `skip_leading_comparison_continuation` admitted `TokenKind::In` after `TokenKind::Newline | TokenKind::Indent` unconditionally (`binary.rs:273` pre-fix), `Parser::parse_equality` (`binary.rs:297` pre-fix, `:304` post-fix) consumed `in` as `BinOp::In`, attaching `in(reg)` to the preceding instruction string (or previous operand expression) instead of leaving it as an operand constraint statement for `extract_asm_block_contents`.
- Note: `src/compiler_rust/parser/src/expressions/no_paren.rs:428` is **not** involved; it lives inside `extend_bare_expect_argument`, which returns early unless the callee is `"expect"`.

## Minimal Fix

- In `src/compiler_rust/parser/src/expressions/binary.rs` (`skip_leading_comparison_continuation`, guard added at `:271-273` post-fix), skip the leading `TokenKind::In` continuation when `self.in_asm_block_body` is `true`:
  - Preserves unnamed `in(reg) <expr>` operand constraint statements after instruction strings and consecutive unnamed `in(reg)` lines (matching the 7 real baremetal/kernel sites in `src/`).
  - Leaves ordinary multiline `x\n    in arr` membership expressions outside `asm:` blocks untouched.
  - Leaves same-line `in` expressions untouched.

## Verification Results

### 1. Rust Unit & Crate Tests (`simple-parser`)

- Targeted (`cargo test -p simple-parser -- test_asm_block multiline_leading_in_membership_continuation_outside_asm_parses`):
  - `6 passed; 0 failed`
  - Includes new `stmt_parsing::asm::tests::test_asm_block_unnamed_in_after_instruction_string` (`"nop"`, `"invlpg [{addr}]"`, `"invlpg [{0}]"`, consecutive `"jmp .Lhalt"\n    in(reg) a\n    in(reg) b`)
  - Includes new `expressions::binary::comparison_continuation_tests::multiline_leading_in_membership_continuation_outside_asm_parses`
- Full `cargo test -p simple-parser --no-fail-fast`:
  - Lib unit tests: `515 passed; 0 failed; 1 ignored`
  - `tests/leading_comparison_continuation.rs`: `8 passed; 0 failed`
  - Total across crate: `1531 passed; 7 failed; 2 ignored` (all 7 failures pre-existing and unrelated: `error_recovery_test::test_python_def_detection`, `src/compiler_rust/parser/tests/kernel_relocation_consumers_strict_parse.rs:24` (`stage2_failure_consumers_parse_strictly`), `leading_operator_indent_gate` 4 leading-minus tests, `test_decorator_helpers::test_multiple_decorators`)

### 2. Rebuilt Bootstrap Seed Cranelift Probes

Binary built via `cargo build --profile bootstrap --bin simple` (`sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`).

Command: `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0 <rebuilt-seed> compile <probe.spl> -o <probe.o> --backend=cranelift`

| Probe inside `asm volatile:` | Exit Code | Object Emitted | Result |
|---|---:|---|---|
| `"nop"\n    in(reg) v` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` (parsed cleanly; no syntax error) |
| `"invlpg [{addr}]"\n    in(reg) v` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` (parsed cleanly; no syntax error) |
| `"invlpg [{0}]"\n    in(reg) v` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` (parsed cleanly; no syntax error) |
| `"nop"\n    in(reg) a\n    in(reg) b` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` (parsed cleanly; no syntax error) |
| `"nop"\n    out(reg) x` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` |
| `"nop"\n    inout(reg) x` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` |
| `"nop"\n    lateout(reg) x` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` |
| `"nop"\n    a = in(reg) x` | `1` | none | `E-ASM-OPERANDS-UNSUPPORTED` |
| `"nop"` (volatile-only control) | `0` | `9570` bytes | `Compiled ... -> volatile_only.o` |

### 3. CU-015 Specs on Rebuilt Seed (`--mode=interpreter`)

- Reproducer: `test/01_unit/compiler/parser/asm_block_in_operand_repro_spec.spl`
  - `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`)
- Prevention: `test/01_unit/compiler/parser/asm_block_in_operand_prevention_spec.spl`
  - `SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`)

## Tracking Updates

- Marked Wave J3 failing receipt `rcpt_j3_b4_unnamed_in_after_instr_20261221` as `stale` (bare `evidence_ref` preserved).
- Added live rebuilt-seed receipts `rcpt_k1_parser_cargo_20261221` (`rust_cargo_test`, empty `artifact_digest`), `rcpt_k1_b4_unnamed_in_after_instr_20261221` (`native`/`cranelift`, `4`), `rcpt_k1_b4_cranelift_forms_20261221` (`native`/`cranelift`, `5`), `rcpt_k1_sspec_repro_20261221` (`interpreter`/`rust_seed`, `4`), and `rcpt_k1_sspec_prevention_20261221` (`interpreter`/`rust_seed`, `3`).
- Removed resolved blockers `blk_cu015_two_spl_specs_post_dec05_seed` and `blk_j3_asm_block_unnamed_in_after_instr` (and empty `bug_blockers` header).
- Updated `bug_closure` to `fixed, closed, 2026-12-21` and populated `bug_disposition`.
- Preserved historical `est_init_active` and `est_j3_active` rows in `bug_effort` and appended `est_k1_active`.
