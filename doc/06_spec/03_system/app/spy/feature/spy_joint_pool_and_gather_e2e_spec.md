# Joint Spy + Sanitizer E2E Demonstrations, Scope Honesty & Verdict Lattice

- **Source Spec:** [spy_joint_pool_and_gather_e2e_spec.spl](../../../../test/03_system/app/spy/feature/spy_joint_pool_and_gather_e2e_spec.spl)
- **Source Hash (SHA-256):** `b489fbd0e373d888da8111c85b73051e70e729268292e42f85353c808b3fe987`
- **Status:** Active

## Purpose & Audience

Validates Report 0 and Report 1 end-to-end release criteria: single-slot reused pool read across Checked Interpreter + SKLEE + Native parity, the 16-mask vector gather matrix, erased build `InstrumentationAbsent`, paired bootstrap CI performance gating, and 3D result dimensions.

## Scope & Preconditions

- Modules covered: `app.spy.session_cli_v1`, `std.common.rt_base.checked_ops_v1`, `std.common.trace`, `std.nogc_sync_mut.trace.spy_evidence_writer_v1`.
- Preconditions: zero LLVM/Clang dependencies; reference fixture values `gen=1/17 -> gen=2/41` and indices `[0, 1, 2, 4]`.

## Primary Workflow

1. Exercise Joint Fixture 1 (`gen=1/17` released, `gen=2/41` allocated): catch stale handle read (`expected=1, actual=2`, `payload_exposed=false`) while allowing valid handle access (`ok=true`), and correlate Checked Interp + SKLEE Boolean witness + Native outcomes via `spy_correlate_joint_runs_v1`.
2. Exercise Joint Fixture 2 over `[0, 1, 2, 4]` across all 16 masks (`0..15`), verifying 8 active-lane-3 failures and 8 safe masks.
3. Enforce erased-build `InstrumentationAbsent`, preserve confirmed defects during `PartialTraceRingLoss`, and run paired AB/BA bootstrap CI checks (`<= 2.0%` median throughput regression & `<= 5.0%` text growth).

## Scenarios

- Step 1: Acquire handle A (`gen=1`), free, reuse slot for B (`gen=2`), verify stale read stops pre-effect with zero exposure, run offline SKLEE Boolean witness, and check cross-track join completeness (plus degradation when a provider is absent).
- Step 2: Iterate all 16 4-bit masks over `[0, 1, 2, 4]` proving 8 fail on lane 3 and 8 pass with inactive lanes skipped cleanly.
- Step 3: Submit a profile request to `erased_native` expecting `InstrumentationAbsent`, verify trace saturation preserves `ConfirmedDefect` while denying clean-run status, and check `BudgetExhausted` sets `BoundedIncomplete`.
- Step 4: Evaluate 30 matched baseline vs prepared-idle pairs passing `ci95_high_bps <= 200` alongside an inconclusive high-variance interval crossing the 2.0% boundary.

## Verification & Expected Outcomes

Cross-track joint runs agree cleanly; missing providers downgrade aggregate completeness to false; prepared-idle CI intervals crossing 2.0% report `Inconclusive` rather than false `Pass`.

## Evidence & Provenance

```text
joint1: stale_ok=false payload_exposed=false expected_gen=1 actual_gen=2 valid_ok=true cross_track_complete=true
joint2: pass_masks=8 fail_masks=8 lane3_failures=8
erased_native=InstrumentationAbsent; sat_defect=ConfirmedDefect (clean_gate=false)
perf_gate: pass_ci95_hi=100bps (Pass); high_var=Inconclusive
```

## Requirements Traceability

- `REQ-SAN-002` · `REQ-SAN-007` · `REQ-SAN-019` · `REQ-SAN-020` · `REQ-SPY-002` · `REQ-SPY-009` · `REQ-SPY-012` · `REQ-SPY-017` · `REQ-JNT-001` · `REQ-JNT-002`

## Unsupported Modes & Limitations

- Device execution claims and native codegen outside x86-64 SysV Linux require their respective qualified Track 3 / target adapters.

## Troubleshooting & Recovery

- If `cross_track_complete=false`, inspect `spy_correlate_joint_runs_v1` fields (`interpreter_observed`, `sklee_witness_observed`, `native_observed`, `divergent`) to identify the missing or disagreeing track.

## Generation History

- Generated and verified against SHA-256 `b489fbd0e373d888da8111c85b73051e70e729268292e42f85353c808b3fe987` on 2026-12-11.
