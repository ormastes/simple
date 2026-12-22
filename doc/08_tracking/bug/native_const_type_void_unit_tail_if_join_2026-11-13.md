# native_const_type_void_unit_tail_if_join_2026-11-13 (P1, fix-implemented-verification-pending -- MIR lowering hardened; native Phase 2 / Stage 3 rebuild verification pending)

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

## Symptom
The frozen Windows Phase 2 pure-Simple compiler
(`/c/dev/wt-lane2/build/diag-phase4/phase2.exe`) native-building
`src/app/cli/lint_entry.spl` (LLVM, `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`) failed
codegen with `E-BACKEND-LLVM-CONST-TYPE: integer constant cannot define void;
use an explicit MIR Cast for numeric conversion` in
`app.cli.lint_entry.print_command_help` and
`compiler.frontend.core._ParserDecls.enum_module_body.parser_lower_unit_decl`
(log `/c/dev/wt-lane2/build/diag-phase4/jl_lint/build.log`). Both sources are
correctly typed; the interpreted MIR lowering + LLVM pass produce 0 const defs
into void locals (PR #8819 investigation), so the defect is in the
natively-compiled lowering.

## Native reproduction (frozen Phase 2, fixture `test/fixtures/native_const_void_join/`)
No MIR/LLVM dump knob exists in the frozen binary (`SIMPLE_KEEP_LLVM_IR` /
`SIMPLE_LLVM_KEEP_STAGE` only keep IR that was emitted; codegen fails first),
so the shape was bisected with one function per variant. Each failing variant
names itself in the backend error.

| variant | shape | native Phase 2 |
|---|---|---|
| `v_a_help` | unit fn, TAIL `if/elif/elif/else` of print arms (print_command_help copy) | FAIL |
| `v_f_two` | unit fn, TAIL `if/else` of print arms | FAIL |
| `v_e_help_tail` | `v_a` + explicit `()` tail after the chain | ok |
| `v_c_help_early` | `v_a` as else-less ifs with early `return` | ok |
| `v_b_decl` / `v_d_decl_assign` | mid-body if/else of discarded i64 calls | ok |
| `p1_exact` | exact parser_lower_unit_decl copy with same-signature local stubs | FAIL |
| `p2_no_if` | `p1` without the if/else | ok |
| `p5_typed_tail` | `p1` with `val r: i64 = if ...` and explicit `()` tail | ok |

The tail join of a unit fn is lowered with `expected_type = Some(Unit)`
(`lower_block_expected(fn_.body, fn_.return_type)`), giving a Unit merge slot.
In `lower_if` / `lower_if_chain` every `Const 0` default def into that slot is
gated by `expected_type == None` (dominating def) or by
`merge_result_is_payloadless(result)` (a `local_mir_type_of(..) ?? i64`
re-lookup). Hosted, both gates keep the Unit slot def-free; natively one of
them is miscompiled and a `Const 0 : i64` lands in the void slot. Which of the
two predicates is miscompiled is NOT yet confirmed (no native MIR dump); the
backend diagnostic now names `dest` and the Const's own type to settle it on
the next occurrence.

## Fix
1. Source workaround (this PR, behaviour-preserving, tagged
   `# @workaround bug=native_const_type_void_unit_tail_if_join_2026-11-13`):
   explicit `()` unit tail in `print_command_help`; `val registered_unit: i64 =
   if ...` plus explicit `()` tail in `parser_lower_unit_decl`.
2. Compiler hardening (landed 2026-11-27):
   - `src/compiler/50.mir/mir_lowering_stmts.spl`: added `mir_join_slot_is_unit`,
     hardened `mir_join_slot_is_payloadless` / `mir_merge_arm_types`, and gated
     `lower_if` and `lower_if_chain` (`if_has_else`, `chain_has_else`,
     `result_slot_unit`, `result_slot_payloadless`, `emitted_default_def`,
     `emit_copy`, `set_local_type`) from the slot's non-optional `MirType` value
     so `Unit` / `Never` / else-less join slots never receive `Const` or `Copy`
     definitions while preserving side effects and legitimate non-`Unit` value
     joins.
   - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: applied the
     same `result_slot_unit` / `result_slot_payloadless` /
     `merge_result_is_payloadless` / `set_local_type` guards across
     `emit_switch_dispatch`, `emit_if_chain_dispatch`, `lower_match`, and
     `lower_enum_match_flat`.
   Takes effect natively after a Phase 2 / Stage 3 rebuild from tip.

## Verification
- Fixture probe build on the frozen Phase 2: failing variants as tabled.
- Lint rebuild on the frozen Phase 2 with the workaround: see PR.
- Prevention spec `test/01_unit/compiler/50.mir/native_const_type_void_unit_tail_if_join_spec.spl`
  counts `Const`/`Copy` defs into `Unit` locals across all documented tail shapes
  (`v_a_help` else-less call preserving call, `v_f_two`, `p1_exact`, mixed
  `Unit`/`i64` `if`/`else` and `if`/`elif`/`else`, unit-tail `match`, plus
  positive non-`Unit` `if`/`else` value control): `12 examples, 0 failures`
  (`--mode=interpreter`, 2026-11-27).
- Native Phase 2 / Stage 3 rebuild verification remains pending (`fix-implemented-verification-pending`).

## Related
- `native_const_type_void_checked_join_host_facade_2026-11-07.md` (same error
  class, native-only, else-less if in loop / early-return enum tail).

## 2026-12-14 rc-74 LLVM wave5 lane1 verification receipt (kept `verification_pending`)

- **Compiler binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple` (`da3618d33f3e1bd44482cfab9abe8398bf0c1505`, runtime sha256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- **Workarounds in `src/`:** `0` remaining `@workaround bug=native_const_type_void_unit_tail_if_join_2026-11-13` markers (`lint_entry.spl` and `enum_module_body.spl` retired).
- **Interpreter specs (`--mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/native_const_type_void_unit_tail_if_join_spec.spl`: `12/12` PASS.
  - `test/01_unit/compiler/wa_src_lane3_workarounds_spec.spl`: `7/7` PASS.
- **Native LLVM `rc-74` repro (`test/fixtures/native_const_void_join/main.spl`):**
  - Command: `native-build --source src/lib --source test/fixtures/native_const_void_join --entry test/fixtures/native_const_void_join/main.spl --entry-closure --backend llvm`
  - Result: **FAIL** (`BUILD_EXIT=1`, `0:30.04`, max RSS `473792 kB`). `test.fixtures.native_const_void_join.main` passed codegen, while `test.fixtures.native_const_void_join.unit_decl` failed with:
    `E-BACKEND-LLVM-CONST-TYPE: integer constant cannot define void; use an explicit MIR Cast for numeric conversion (dest=_56 const_type=i64 value=0) [module=test.fixtures.native_const_void_join.unit_decl function=test.fixtures.native_const_void_join.unit_decl.p1_exact at=:0:0]`
  - Standalone probe of `v_a_help`, `v_b_decl`, `v_f_two` (without `unit_decl.p1_exact`) passed (`BUILD_EXIT=0`, `0:34.13`, max RSS `501404 kB`; `RUN_EXIT=0`, `0:00.00`, max RSS `1096 kB`, stdout `a1\n\nreset\nf1\nPASS unit_tail_only`).
- **Disposition:** Kept `verification_pending` because `unit_decl.p1_exact` still fails `E-BACKEND-LLVM-CONST-TYPE` on `rc-74` (note post-`rc-74` MIR join-slot hardening `9857250a0b2` landed 2026-12-13 after `da3618d33f`).

## 2026-12-19 `p1-vp-mir-core` verification receipt (kept `verification_pending`)

- **Compiler binaries (`source_sha=c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, Linux ARM64):**
  - `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`, `--mode=interpreter`)
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`, post-`9857250a0b2`)
- **Interpreter spec:** `test/01_unit/compiler/50.mir/native_const_type_void_unit_tail_if_join_spec.spl`: `12/12` PASS (`46.83s`).
- **Native LLVM `STAGE2_TIP` repro (`test/fixtures/native_const_void_join/main.spl`):**
  - Command: `STAGE2_TIP native-build --source src/lib --source test/fixtures/native_const_void_join --entry test/fixtures/native_const_void_join/main.spl --entry-closure --backend llvm`
  - Result: **FAIL** (`exit=1`). `test.fixtures.native_const_void_join.main` passed codegen, while `test.fixtures.native_const_void_join.unit_decl` STILL failed in `p1_exact` with `E-BACKEND-LLVM-CONST-TYPE: integer constant cannot define void; use an explicit MIR Cast for numeric conversion (dest=_48 const_type=i64 value=0)`.
- **Disposition:** Kept `verification_pending`.

## 2026-12-19 `wavec-w4` root-cause fix (`CODE_SHA=adc5865be3932f27a98ea000e3619e7196d949fa`, kept `verification_pending`)

- **Root cause:** `ssa_alloca_transform_blocks` (`src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl`) initialized `next_id = ssa_max_local_from_blocks(blocks) + 1` (`47` in `unit_decl.p1_exact`), ignoring higher-ID unused `Unit`-typed `Temp` locals (`_47`, `_48` from `mad(d)`/`rst()`) in `fn_.locals`. Slotting `_14` used `slot_id = 47` and `ssa_alloca_apply_def_store` rewrote `Const(dest=14, 0, i64)` to `new_dest = 48`, colliding with `core_codegen.spl`'s pre-primed `local_types[48] == "void"`.
- **Fix:** Advanced `next_id` past every local id in `mir_locals`, and added a `p1_exact` `ssa_alloca_transform_blocks` + `MirToLlvm` regression test to `test/01_unit/compiler/50.mir/native_const_type_void_unit_tail_if_join_spec.spl` (`13/13 PASS` on `SEED_TIP --mode=interpreter`).
- **Disposition:** Kept `verification_pending` until a Stage-2/3 binary rebuilt past `adc5865be3932f27a98ea000e3619e7196d949fa` verifies `unit_decl.p1_exact` under `native-build --backend llvm`.

## 2026-12-22 verification (linux_x86_64)

Still `verification_pending`. native-build --backend llvm of test/fixtures/native_const_void_join/main.spl now builds and runs with exit 0 (it failed on 2026-12-19). mir_lowering_stmts.spl, the owner file, changed after this compiler was built, so the run must be repeated on a newer Stage 2 before the recorded fail receipt can be superseded.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
