# SSA alloca lane rejects `Ret(Some(..))` — four reproducer specs RED, two specs assert the opposite

- **Status:** OPEN (left RED deliberately, per `.claude/rules/testing.md`)
- **Filed:** 2026-08-21
- **Component:** `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl`
- **Related:** `doc/08_tracking/bug/llvm_constants_lost_ret_zero_2026-08-01.md`

## Symptom

Four artifacts under `test/01_unit/compiler/mir_opt/` are RED on one shared root
cause:

| artifact | Results |
|---|---|
| `runtime_array_assignment_ssa_spec.spl` | `Results: 7 total, 0 passed, 7 failed` |
| `ssa_alloca_value_return_slotting_spec.spl` | `Results: 6 total, 0 passed, 6 failed` |
| `ssa_alloca_terminator_use_coverage_spec.spl` | `Results: 7 total, 4 passed, 3 failed` |
| `ssa_alloca_store_retention_native_check.spl` | `FAIL: alloca rewrite dropped a defining instruction or its slot store` (rc=1 under `bin/simple run`) |

Note the fourth is a `*_check.spl` script, not a spec: under `bin/simple test`
it reports `reason=zero-examples`, which is a harness category error, not its
real verdict. Run it with `bin/simple run`.

## Root cause

`ssa_alloca_transform_blocks` (`var_reassign_ssa.spl:1646`) rejects any function
with a value-returning terminator:

```
if ssa_term_has_value_return(block.terminator):
    return ssa_var_transform_reject("unsupported value return terminator", blocks, [])
```

with two consequences downstream: `ssa_collect_term_operand_locals` (`:1276`)
never counts a returned local as a use, and `ssa_alloca_rewrite_term` (`:1580`)
never loads a slotted local back out for the return. The four artifacts above
each assert the opposite behaviour.

## Why this was NOT "fixed" by admitting value returns

Two currently-GREEN specs assert the rejection on the *same* function, so
flipping it makes them RED — a net-zero trade, not a fix:

- `test/01_unit/compiler/driver/ssa_local_payload_source_spec.spl:33-39` pins the
  literal source text (`fn ssa_term_has_value_return`, `case Ret(value): value != nil`,
  `"unsupported value return terminator"`).
- `test/unit/compiler/mir_opt/var_reassign_analysis_spec.spl:67` calls
  `ssa_alloca_transform_blocks` and asserts
  `result.reason == "unsupported value return terminator"`.

The rejection also carries a standing hazard note in the source: the
`Ret(Some(..))` `MirOperand` payload must not be inspected on the staged-native
lane. Removing that gate is a real codegen-risk change and must not be done
opportunistically while a bootstrap is mid-flight.

## Regression verdict

Not a regression. A/B against a clean `HEAD` worktree (today's `src/compiler/50.mir/**`
work — the `enum_variant_owners` index and the trace gating — excluded) produced
byte-identical `Results:` lines for all four. Pre-existing.

## Unblock condition

Decide the single owner of the value-return contract, then land it in one change:
either (a) admit `Ret(Some(..))` into the alloca lane and update the two specs
above with evidence that the staged-native payload read is safe, or (b) keep the
rejection and retire the four reproducers with a written rationale. Do not do
half of either.


---

## Lane disposition 2026-11-13 (p3-misc-b)

deliberately left RED per .claude/rules/testing.md (spec conflict pinned, net-zero trade documented). Left as recorded.
---

## Disposition 2026-11-29 (p3-wd) — STALE, CLOSED

Option (a) was already taken. `var_reassign_ssa.spl` admits `Ret(Some(..))` through
`ssa_term_operand_payloads_valid` (reject reason now `invalid terminator operands`); the
`unsupported value return terminator` text no longer exists. Keep seed
`simple-local-20261127l.exe`, `test`: `runtime_array_assignment_ssa_spec` 7/7,
`ssa_alloca_value_return_slotting_spec` 6/6, `ssa_alloca_terminator_use_coverage_spec` 7/7;
`run ssa_alloca_store_retention_native_check.spl` 4/4. The two "opposite" specs were stale:
`ssa_local_payload_source_spec` pinned pre nil-to-None spellings (repinned, 1/1 green);
`var_reassign_analysis_spec.spl:163` reason string updated, but that file fails to parse on
the seed (`function arguments: expected Comma, found RBracket`) before and after, so that one
edit is unexecuted.
## Update 2026-11-29 (vp-stale-closures) — FIXED AND VERIFIED CLOSED on Linux

- Repaired `test/01_unit/compiler/mir_opt/var_reassign_analysis_spec.spl`:
  - Removed duplicate import block (lines 37-52) and imported missing `ssa_alloca_transform_blocks`.
  - Fixed the syntax error at line 215 (missing closing `)` on `MirBlock(...)`) that prevented the spec from parsing.
  - Updated the stale Option-(a) conflict case at lines 827-828 (`rejects every present value return before alloca analysis` -> `admits a valid present value return for alloca analysis`).
- Fixed `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl:904`: `ssa_unreachable_operand_fallback()` returned `Const(Int(0))`, causing `MirTerminator.Ret(Some(nil))` to coalesce via `??` to a valid `Const` operand in `ssa_term_operand_payloads_valid`. Changed fallback to `MirOperand(kind: MirOperandKind.Copy(ssa_local(-1)))` so `Ret(Some(nil))` is properly rejected with `"invalid terminator operands"`.
- Verified on Linux (seed `f43f68c218e`):
  - `test/01_unit/compiler/mir_opt/var_reassign_analysis_spec.spl`: 30/30 PASS
  - `test/01_unit/compiler/mir_opt/var_reassign_terminator_option_slots_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/mir_opt/runtime_array_assignment_ssa_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/mir_opt/ssa_alloca_value_return_slotting_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/mir_opt/ssa_alloca_terminator_use_coverage_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/driver/ssa_local_payload_source_spec.spl`: 1/1 PASS
  - `bin/simple run test/01_unit/compiler/mir_opt/ssa_alloca_store_retention_native_check.spl`: 4/4 PASS
  - `bin/simple check src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl`: exit 0
- Shard status updated to `closed` (`updated_at = 2026-11-29`).
