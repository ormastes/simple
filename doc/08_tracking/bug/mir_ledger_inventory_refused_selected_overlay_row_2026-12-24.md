# MIR ledger inventory refused: a selected composition overlay has two row names

- **Date:** 2026-12-24
- **Status:** open, fix implemented, verification pending (no compiled proof yet)
- **Area:** per-file native build, MIR ledger (`driver_mir_schedule_name_v1`)
- **Regression from:** eb3708cdb75 (2026-12-23, "name a composition overlay after the module its source root selects")

## Symptom

CI run 51473090368 (source d55e108d5c0, Linux, phase 2, one worker, units of
16 modules) stopped in unit m14 with
`MIR shard ledger inventory refused for this worker`, 342 modules left. The
next job of the same run (159489220324) stopped the same way, 338 left.

## Cause

The ledger inventory must be byte-identical in every unit of a pool. A held row
was named `canonical(HirModule.name)`, an unheld row `canonical(row path)`.
Since eb3708cdb75 the selected overlay's HirModule.name is the module it stands
in for, so the two differ:

- path: `compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected`
- held: `compiler.driver.bootstrap_k1_selected`

m14 was the first unit to lower
`src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl`.
Of the 1543 cached HIRs of that run it is the only one whose name and path fold
differently (real `hir_symbol_owner_module`, seed-new). The published inventory
was not retained, so the byte difference itself is inferred. Six more selected
overlay rows (five `core_host_slim`, one `kernel_llvm_cranelift`) would fail the
same way.

Not exposed: 41e57b90b8e and d9effed73b5 (no eb3708cdb75; the overlay keeps its
path name there, and its row passed in the local self-build).

## Fix

- `driver_mir_schedule_name_v1`: in a scoped unit every row is named by its
  canonical row path, held or not. Outside a scoped unit nothing changes.
- The claim, source-path record, PASS terminal and SMF part of a claimed module
  use that ledger row (`ledger_direct`, `shard_ledger_names`). The MIR module
  name, the storage registry name, object and symbols keep the lowered name, so
  the purpose of eb3708cdb75 is kept.
- The refusal now says why (`hir_shard_recovery_inventory_refusal_v1`).

## Evidence

`test/01_unit/compiler/driver/mir_ledger_overlay_row_spec.spl` on seed-new
(e468821eeb91): 3 of 6 fail with the old naming function, 6 of 6 pass with the
fix. Two overlays of different composition roots, both publication orders.

## Not proven

- No compiled compiler carries the fix, and no multi-unit native build was run
  with it or against the unfixed release source. The lane's Stage 2 binary
  (`bin/stage2-new-simple`) predates eb3708cdb75 (it has no overlay-selection
  text), so its two-overlay per-file build (4 units, all passed) shows nothing
  about this bug.
- At link the overlay reaches the cold-HIR object maps and the SMF spool under
  its path row, as it did before eb3708cdb75; that step was read, not run.
- CI kept no ledger: `src/app/cli/native_build_main.spl` removes the queues
  unless `SIMPLE_KEEP_SHARD_LEDGERS=1`. Not changed here (that file is reserved,
  and the switch's effect on the next rung's resume was not checked).

## Workaround for producers without the fix (2026-12-25)

`rc-1.0.0-rc.83` and `rc-1.0.0-rc.84` carry the bug and no published compiler
carries the fix. Tools run 51621775661 (attempt 3, linux-aarch64,
`simple_test_runner`) stopped on it with 1559 of 1751 modules adopted.

Reproduced with the published rc.84 linux-x86_64 compiler on an 8-module
program with one overlay module, one module per unit. A rerun over the saved
records does not end it: with every module recorded, the overlay's adopted row
keeps its module name, the published inventory has its path, and the link stays
blocked (7 reruns in a row).

`scripts/release/tools-build-ledger-retry.shs` wraps the tools build. It
restarts after the refusal, and when only overlay rows are left it drops the
overlay's completion record once, so the overlay is compiled last by a unit
that publishes the matching inventory. On the same program: refusal, restart,
drop, restart, linked; the binary runs and uses the overlay. Not yet shown on a
full tools build. Remove it when no supported producer predates the fix.
