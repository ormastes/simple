# `access_snapshot._access_nodes_from_widget`: `cur = stack.pop()` unresolved `children` in Stage 2 MIR lowering (P1, verification_pending)

## Facts
- Pin: `805680411c3506d0107796cd9d5185575e179f26` (`release/1.0.0`, `run-8056804` Stage 2 admit matrix `compiler_cli_build`).
- Log: `compiler_cli_build.log:1800500`:
  `[first-compile-error] MIR lowering error: unresolved method call: children route=runtime-fallback key=::children owner= struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no at .../src/lib/common/ui/access_snapshot.spl:163:24` (`receiver_has_type=false receiver_type_kind=-1`), aborting staged-codegen batch 3 (`lib.common.ui.access_*`).
- Root cause: commit `eaabb048d6c` (2026-12-16) rewrote `_access_nodes_from_widget` to use an iterative stack and bound `val cur = stack.pop()`. Native AOT MIR (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:7048-7065`, `9015-9202`) lowers `Array.pop()` as `Option<T>`, while HIR leaves `cur` untyped (`receiver_has_type=false`), so `cur.children()` fails MIR method resolution. Meanwhile, the pure-Simple interpreter (`val_array_pop` / `interpreter_control.spl:1450`) returns raw `T`.

## Fix
- In `src/lib/common/ui/access_snapshot.spl` (`_access_nodes_from_widget`), read `val cur = stack[stack.len() - 1]` (concrete `WidgetNode` in both interpreter and native MIR) and discard `val _ = stack.pop()`.
- Reproducer: `test/01_unit/lib/common/ui/access_snapshot_nested_traversal_repro_spec.spl`
- Prevention: `test/01_unit/lib/common/ui/access_snapshot_pop_receiver_prevention_spec.spl`

## Status
Status: verification_pending (fix and unit specs added; awaiting restarted Stage 2 admit matrix + Stage 4 full-CLI verification on `release/1.0.0`).


## Verification Sweep (`carb2-L1`, 2026-12-18)
- **Status:** `closed` (`disposition=fixed`; base `03f158655a4`, fix `c3782fd5c4a`)
- `test/01_unit/lib/common/ui/access_snapshot_nested_traversal_repro_spec.spl` (SEED): **1/1 PASS** (`rcpt_carb2_l1_access_repro`)
- `test/01_unit/lib/common/ui/access_snapshot_pop_receiver_prevention_spec.spl` (SEED): **2/2 PASS** (`rcpt_carb2_l1_access_prev`)
- `STAGE2 native-build` (`519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`) isolated probe building `common.ui.access_snapshot` + `common.ui.widget` and traversing a nested 3-level widget tree: **BUILD=0, RUN=0** (`probe3_access: pass`, `rcpt_carb2_l1_access_stage2`)
