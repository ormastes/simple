# Decision 50 Closure Evidence: `native_field_of_untyped_object_reads_slot_zero_2026-12-23`

- **Bug ID:** `native_field_of_untyped_object_reads_slot_zero_2026-12-23`
- **Severity:** P1
- **Status:** CLOSED (`fixed`, 2026-12-29)
- **Fix PR:** `#22038` (`cc9f1b675851baec895a32d5a8f7fb07515d2114`, merged as `704eeb48db46e8c347888c0f8d7330a4ba5e6fc4`, ancestor of `b14d7982d0bea1170dd6ebc3bcf7d3aba69009ee`)
- **Verified `SOURCE_SHA`:** `b14d7982d0bea1170dd6ebc3bcf7d3aba69009ee` (`origin/release/1.0.0`)
- **Host / Environment:** `linux_aarch64`
- **`simple-seed` SHA-256:** `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`
- **Verification run:** `task-9375` (2026-12-29)

## Fix Summary (PR #22038)

PR `#22038` resolved the Decision 50 blocker by promoting the unknown-receiver field-slot fallback from advisory `W-FIELD-UNKNOWN-RECEIVER` (which silently returned field slot 0) to the unconditional fatal MIR lowering error `E-FIELD-UNKNOWN-RECEIVER`:

1. `src/compiler/50.mir/_MirLowering/function_lowering.spl:3474` — replaced advisory fallback with:
   `self.error_fatal("E-FIELD-UNKNOWN-RECEIVER: field '{field_name}' of {self.receiver_text_v1(base)}: the receiver's class or its fields are not known here; declare the receiver's type", Some(base.span))`
2. `src/compiler/50.mir/mir_verify_levels.spl` — removed `W-FIELD-UNKNOWN-RECEIVER` from `mir_lowering_advisory_ids()` so `SIMPLE_MIR_VERIFY_LEVELS="*=off"` cannot silence or downgrade it.
3. Eliminated all 4 remaining unknown-receiver field sites reported across the Phase 4 compiler/lib/apps/plugins closure:
   - `src/compiler/50.mir/mir_json.spl` — use typed helper `block_id_value(block)` in list comprehension over `arm.body_exit_blocks`.
   - `src/compiler/70.backend/codegen.spl` — format `MirTerminator` enum directly (`{term}`) without nonexistent `.kind` field.
   - `src/compiler/80.driver/driver_pipeline_lowering.spl` — unwrap `demand_admission` `Result` before `.admission` (instead of `ExistsCheck` `.?.admission`).
   - `src/plugins/backend_wasm/wasm_backend.spl` — iterate `module.functions.keys()` into typed `val func: MirFunction = module.functions[sym]` instead of iterating `Dict` as a tuple.
4. Updated `doc/07_guide/compiler/robustness/mir_verify.md` and `test/01_unit/compiler/mir/unknown_receiver_field_spec.spl`, and added distinct reproducer and prevention specs.

## Live Verification Evidence (`SOURCE_SHA=b14d7982d0bea1170dd6ebc3bcf7d3aba69009ee`)

Run `task-9375` on `linux_aarch64` with `simple-seed` (`sha256=92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`):

| Spec | Result | Notes |
|------|--------|-------|
| `test/01_unit/compiler/mir/untyped_object_field_slot_zero_repro_spec.spl` | `3/3 PASS` | Exact reproducer: untyped `d[0].s` emits 1 fatal `E-FIELD-UNKNOWN-RECEIVER` naming `'s'` and asking to declare the receiver's type (0 advisories); `val b: Box = d[0]` and `d: [Box]` lower with 0 errors and 0 advisories |
| `test/01_unit/compiler/mir/untyped_object_field_slot_zero_prevention_spec.spl` | `4/4 PASS` | Prevention: `W-FIELD-UNKNOWN-RECEIVER` and `E-FIELD-UNKNOWN-RECEIVER` absent from `mir_lowering_advisory_ids()`; unknown-receiver reads (index, param, `ExistsCheck`), writes, and compound writes fail closed even under `*=off`; typed patterns from the 4 cleaned compiler/plugin sites emit 0 errors |
| `test/01_unit/compiler/mir/unknown_receiver_field_spec.spl` | `6/6 PASS` | 4 MIR lowering checks (unconditional fatal, `*=off` immunity, annotated passes, registry check) plus 2 live LLVM AOT native builds/executions via `native_program_output` (unit parameter `Len.value` and captured record `r.b` inside lambda) |
| `test/01_unit/compiler/50.mir/mir_verify/mir_verify_rule_registry_spec.spl` | `5/5 PASS` | MIR verify rule registry consistency after removing `W-FIELD-UNKNOWN-RECEIVER` from advisory IDs |
| `test/01_unit/compiler/50.mir/mir_verify/mir_verify_lowering_advisory_spec.spl` | `11/11 PASS` | MIR lowering advisory level handling remains intact |

**Total:** `29/29 PASS` (including 2 live LLVM AOT native executions in `unknown_receiver_field_spec.spl`).

## Cross-Reference: Stage-4b `native-build` Proof in PR #22038

PR `#22038` additionally recorded Stage-4b (`p4-from-p3b/bin/simple`) `native-build` proof on the original bug report snippet:
- Annotated `val b: Box = d[0]` followed by `b.s` builds and prints `x`.
- Untyped `d[0].s` fails closed before codegen with `E-FIELD-UNKNOWN-RECEIVER`.

## Close Evidence Paths

- Reproducer: `test/01_unit/compiler/mir/untyped_object_field_slot_zero_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/untyped_object_field_slot_zero_prevention_spec.spl`
- Related native/lowering spec: `test/01_unit/compiler/mir/unknown_receiver_field_spec.spl`
- Evidence document: `doc/08_tracking/evidence/decision50_untyped_field_slot_zero_closure_2026-12-29.md`
