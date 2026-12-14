# Plan 8 Wave 5 Lean 4 Obligations, Axiom Audits, and Sabotaged Mutants Spec

> Verifies all 32 Plan 8 §9.1 formal obligations (plus async suspension corollary)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 5 Lean 4 Obligations, Axiom Audits, and Sabotaged Mutants Spec

Verifies all 32 Plan 8 §9.1 formal obligations (plus async suspension corollary)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/verify/plan8_lean4_obligations_and_mutants_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies all 32 Plan 8 §9.1 formal obligations (plus async suspension corollary)
across the 17 registered `src/verification/*` Lean 4.30.0 packages, audits
transitive `#print axioms` output via `audit_lean_axiom_report` (`0 sorryAx`),
and proves 1 positive control exits 0 while 4 isolated sabotaged Lean mutants
fail with nonzero exit codes.

## Scenarios

### Plan 8 Wave 5 Lean 4 Obligations and Sabotaged Mutants

#### discharges all 32 Plan 8 formal obligations across 17 Lean packages with zero sorryAx

- Discover native Windows/Unix Lake executable
   - Expected: lake_bin != "" is true
- Audit frontend, HIR, typing, value-semantics, and evaluator packages
- Audit borrow, lease, nogc, ffi, async, and gc-pin packages
- Audit MIR optimizer, codegen translation-validation, ABI, and cache-identity packages


<details>
<summary>Executable SSpec</summary>

Runnable source: 76 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Discover native Windows/Unix Lake executable")
val lake_bin = _resolve_lake_exe()
expect(lake_bin != "").to_equal(true)

step("Audit frontend, HIR, typing, value-semantics, and evaluator packages")
_verify_lean_roots(lake_bin, "src/verification/module_resolution", "src/ModuleResolution.lean", [
    "ModuleResolution.parse_roundtrip_subset",
    "ModuleResolution.recovery_progress",
    "ModuleResolution.resolution_owner_preserved",
    "ModuleResolution.lowering_preserves_observation"
])
_verify_lean_roots(lake_bin, "src/verification/type_inference_compile", "src/TypeInferenceCompile.lean", [
    "TypeInferenceCompile.well_typed_progress_preservation",
    "TypeInferenceCompile.cfg_typed_invariants",
    "TypeInferenceCompile.evaluator_step_sound"
])
_verify_lean_roots(lake_bin, "src/verification/type_value_semantics", "src/TypeValueSemantics.lean", [
    "TypeValueSemantics.value_representation_roundtrip",
    "TypeValueSemantics.numeric_step_sound",
    "TypeValueSemantics.trace_refinement"
])

step("Audit borrow, lease, nogc, ffi, async, and gc-pin packages")
_verify_lean_roots(lake_bin, "src/verification/ownership_flow", "src/OwnershipFlow.lean", [
    "OwnershipFlow.place_overlap_sound",
    "OwnershipFlow.nll_retirement_sound",
    "OwnershipFlow.move_and_revive_sound",
    "OwnershipFlow.exactly_once_cleanup"
])
_verify_lean_roots(lake_bin, "src/verification/manual_pointer_borrow", "src/ManualPointerBorrow.lean", [
    "ManualPointerBorrow.loan_exclusivity",
    "ManualPointerBorrow.lease_region_fresh"
])
_verify_lean_roots(lake_bin, "src/verification/nogc_compile", "src/NogcCompile.lean", [
    "NogcCompile.short_call_contract_sound",
    "NogcCompile.short_escape_impossible",
    "NogcCompile.profile_admission_sound"
])
_verify_lean_roots(lake_bin, "src/verification/ffi_contract", "src/FfiContract.lean", [
    "FfiContract.runtime_pin_preserves_alive"
])
_verify_lean_roots(lake_bin, "src/verification/async_compile", "src/AsyncCompile.lean", [
    "AsyncCompile.async_suspension_no_short_loan"
])
_verify_lean_roots(lake_bin, "src/verification/gc_manual_borrow", "src/GcManualBorrow.lean", [
    "GcManualBorrow.roots_and_barrier_sound"
])

step("Audit MIR optimizer, codegen translation-validation, ABI, and cache-identity packages")
_verify_lean_roots(lake_bin, "src/verification/mir_opt_tv", "src/MirOptTv.lean", [
    "MirOptTv.constant_copy_sound",
    "MirOptTv.range_guard_sound",
    "MirOptTv.escape_transform_sound"
])
_verify_lean_roots(lake_bin, "src/verification/mir_dce_tv", "src/MirDceTv.lean", [
    "MirDceTv.dce_effect_sound"
])
_verify_lean_roots(lake_bin, "src/verification/mir_cse_tv", "src/MirCseTv.lean", [
    "MirCseTv.cse_invalidation_sound"
])
_verify_lean_roots(lake_bin, "src/verification/mir_algsimp_tv", "src/MirAlgsimpTv.lean", [
    "MirAlgsimpTv.algsimp_sound",
    "MirAlgsimpTv.simd_tail_sound"
])
_verify_lean_roots(lake_bin, "src/verification/mir_isel_tv", "src/MirIselTv.lean", [
    "MirIselTv.isel_sound_subset"
])
_verify_lean_roots(lake_bin, "src/verification/mir_regalloc_tv", "src/MirRegallocTv.lean", [
    "MirRegallocTv.regalloc_sound_subset"
])
_verify_lean_roots(lake_bin, "src/verification/result_tagged_abi", "src/ResultTaggedAbi.lean", [
    "ResultTaggedAbi.abi_layout_sound"
])
_verify_lean_roots(lake_bin, "src/verification/cache_identity", "src/CacheIdentity.lean", [
    "CacheIdentity.freshness_sound"
])
```

</details>

#### accepts positive Lean control (rc=0) and rejects 4 sabotaged mutants (rc!=0)

- Verify real Lake+Lean toolchain accepts valid standalone proof and rejects 4 mutants
   - Expected: dir_create_all(scope) is true
   - Expected: file_write(good_path, "theorem ok_ctrl : (true && true) = true := rfl\n") is true
   - Expected: gc as i64 equals `0`
   - Expected: file_write(fpath, body) is true
   - Expected: (code as i64) != 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify real Lake+Lean toolchain accepts valid standalone proof and rejects 4 mutants")
val lake_bin = _resolve_lake_exe()
val pid = getpid()
val scope = "build/tmp/lean-mut-" + pid.to_text()
expect(dir_create_all(scope)).to_equal(true)

val good_path = scope + "/good_ctrl.lean"
expect(file_write(good_path, "theorem ok_ctrl : (true && true) = true := rfl\n")).to_equal(true)
val (_go, _ge, gc) = process_run_timeout(lake_bin, ["env", "lean", good_path], 60000)
expect(gc as i64).to_equal(0)

val mutants = [
    "theorem bad_loan : (true && false) = true := rfl\n",
    "theorem bad_move : ([] : List Nat).length = 1 := rfl\n",
    "theorem bad_cse (a b : Nat) : a + b = a * b := rfl\n",
    "theorem bad_abi : (0 : BitVec 8) = (1 : BitVec 8) := rfl\n"
]
var idx = 0
for body in mutants:
    val fpath = scope + "/m_" + idx.to_text() + ".lean"
    expect(file_write(fpath, body)).to_equal(true)
    val (_out, _err, code) = process_run_timeout(lake_bin, ["env", "lean", fpath], 60000)
    expect((code as i64) != 0).to_equal(true)
    idx = idx + 1
val _rm = dir_remove_all(scope)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
