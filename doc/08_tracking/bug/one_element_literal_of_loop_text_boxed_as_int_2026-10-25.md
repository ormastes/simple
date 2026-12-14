# One-element literal `[attr]` of a loop text var boxed as int (2026-10-25)

Status: closed (verified on rc-1.0.0-rc.74 LLVM)

## Symptom
Phase 3 gen-2 self-build (run-28g2 attempt d, compiler gen-1b `S/r27/g2/simple.g1b`,
sha 45958454, source work/p3int28 e8ca110a681, SIMPLE_PARSE_SHARD_MAX=6): all 6
parse-shard children SEGV (exit -139, 2 rounds) on the full closure; hello's closure
does not reach the path. Backtrace (S/r27/g2/shim/bt.so, BT_TARGET=parse_shard_main):
strlen <- `rt_array_join_any+0x344` <- `native_slice_finish_decl_v1+0x154` <-
`native_interface_decls_v1` <- `native_source_interface_fact_ok_v1`. strlen arg
0x58a3ce958c288 = heap handle << 3.

`native_interface_decls_v1+0x4d0..0x528` (run-27e Stage-2 object): `rt_value_int_wide(attr)`,
`rt_array_new(1)`, `rt_array_push`, then `native_slice_finish_decl_v1(attr, arr)`:
the trailing `for attr in pending_attrs: ... [attr]` literal int-boxes its text element.
Only sources ending in top-level `@attr` lines (non-empty `pending_attrs` at EOF) hit it.

## Repro (Stage 2, S/r27/stage2-simple; untracked src/app/zz_g2slice in worktree simple-p3fix-g2slice)
- a/b/c: plain `for a in xs: f(a, [a])` with `xs: [text]` -> PASS (shape alone is not enough).
- d: the real shape (untyped `var logical = t` grown by `+` in a loop, pushed into
  `pending_attrs`, alias swap `cur_lines = pending_attrs; pending_attrs = []`, trailing
  `for attr in pending_attrs: [attr]`) -> SEGV.
- e: d with `val attr_text: text = attr; [attr_text]` -> PASS, identical output.

## Workaround
`src/compiler/80.driver/cache/native_interface_slice.spl`, tagged
`@workaround bug=one_element_literal_of_loop_text_boxed_as_int_2026-10-25`.

## Spec
`test/01_unit/compiler/driver/native_interface_slice_trailing_attr_spec.spl` (natural shape).


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Workaround confirmed present at tip
(`src/compiler/80.driver/cache/native_interface_slice.spl:379`) and its pinning
spec `test/01_unit/compiler/driver/native_interface_slice_trailing_attr_spec.spl`
runs 1/1 on the seed. The compiler root fix (one-element `[attr]` literal
int-boxing a loop text var under the Stage-2 producer) remains OPEN; verifying
it needs the rebuilt producer. No in-lane change.

## ARM64 Linux Verification (2026-12-08)

- `test/01_unit/compiler/driver/native_interface_slice_trailing_attr_spec.spl` (`--mode=interpreter`): `1 total, 1 passed, 0 failed` (`outcome=OK`).
- `test/01_unit/compiler/50.mir/stage2_workaround_shapes_current_source_spec.spl` (`--mode=interpreter`): fixed `"testdata.s2shape"` module name mismatch (resolving `E-BACKEND-LLVM-CALL-ORIGIN`), yielding `5 total, 4 passed, 1 failed` (both `one_element_literal_of_loop_text_boxed_as_int` examples PASS; the 1 remaining failure is the separate `mir_aggregate_trace_array_receiver` example checking `rt_array_len`).
- Status `wait-verify`: rebuilt Stage-2 native verification without the `native_interface_slice.spl` alias workaround remains pending.

## 2026-12-14 rc-74 LLVM native verification receipt (closed)
- Workaround retirement (`ef66098e430`, removing `attr_text` in `src/compiler/80.driver/cache/native_interface_slice.spl`) and MIR prevention spec (`16bd1098ae2`) are ancestors of `rc-1.0.0-rc.74` (`da3618d33f`); zero `@workaround` markers in `src/`.
- Native `rc-74` LLVM (`--backend llvm --entry-closure --threads 2 --source src/lib`): `test/fixtures/native_stage2_workaround_shapes/loop_text_one_element_literal.spl` `BUILD_EXIT=0` (`1:36.92`, max RSS `622156 kB`), `RUN_EXIT=0` (`0:00.00`, max RSS `1060 kB`), stdout `@last:@last` / `2`.
- Interpreter specs (`--mode=interpreter`):
  - `test/01_unit/compiler/driver/native_interface_slice_trailing_attr_spec.spl`: `1/1` PASS.
  - `test/01_unit/compiler/50.mir/loop_text_one_element_literal_mir_spec.spl`: `5/5` PASS.
