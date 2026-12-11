# sklee_dynload_pool_and_replay_spec

> Integration specification for lazy dynloadable SKLEE provider admission (0 eager loads,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sklee_dynload_pool_and_replay_spec

Integration specification for lazy dynloadable SKLEE provider admission (0 eager loads,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Integration specification for lazy dynloadable SKLEE provider admission (0 eager loads,
1,000-cycle zero-leak soak), symbolic pool handle reuse and byte/aliasing/SIMD/GPU gates,
atomic SKLW witness crash recovery, Spy trace-loss correlation, and MIR/native replay
classification.

Scope: std.nogc_sync_mut.trace.spy_sklee_dynloader_v1, std.common.trace.{sklee_engine_v1, spy_session_contract_v1}
Requirements: REQ-SKL-001, REQ-SKL-004, REQ-SKL-005, REQ-SKL-006
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### loads zero SKLEE providers until requested, rejects invalid DSOs cleanly, passes 1,000-cycle zero-leak soak, and discloses MissingSolver (SK-01, SK-17)

_Section: Primary workflow_

- Verify cold registry load_count == 0, on-demand load, bad-DSO rollback, 1,000-cycle zero-leak soak, and MissingSolver
   - Expected: reg0.load_count equals `0) # explained: zero eager SKLEE load before spy sklee command`
   - Expected: reg0.loaded is false
   - Expected: reg1.load_count equals `1) # explained: first spy sklee demand triggers exactly one provider load`
   - Expected: reg1.loaded is true
   - Expected: sym_ok is true
   - Expected: reg2.active_leases equals `0) # explained: closing registry releases all provider leases`
   - Expected: reg2.staged_dirs equals `0) # explained: closing registry cleans all private staging directories`
   - Expected: wrote_bad is true
   - Expected: bad_res.is_err() is true
   - Expected: soak_ok is true
   - Expected: missing_z3.available is false
   - Expected: missing_z3.status == SkleeExplorationStatusV1.SolverMissing is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-001
step("Verify cold registry load_count == 0, on-demand load, bad-DSO rollback, 1,000-cycle zero-leak soak, and MissingSolver")
val reg0 = spy_sklee_dyn_registry_new_v1()
val reg1 = spy_sklee_load_provider_on_demand_v1(reg0, None, "sha256:b1", "mir:m1").unwrap()
val sym_ok = if val d = reg1.active_descriptor_opt: d.symbol_name == SPY_ANALYSIS_PLUGIN_ENTRY_SYMBOL_V1 else: false
val reg2 = spy_sklee_dyn_registry_close_v1(reg1)

val tmp_dir = secure_temp_dir("/tmp", "sklee-bad-dso-").unwrap()
val bad_so = "{tmp_dir}/invalid_plugin.so"
val wrote_bad = file_write_bytes(bad_so, [0 as u8, 1 as u8, 2 as u8, 3 as u8])
val bad_res = spy_sklee_load_provider_on_demand_v1(reg2, Some(bad_so), "sha256:b1", "mir:m1")
_ = dir_remove_all(tmp_dir)

val soak_ok = sklee_verify_dynload_zero_leak_soak_v1(1000)
val missing_z3 = sklee_probe_solver_z3_v1("(check-sat)", true)

val capture_dyn = "init={reg0.load_count}|on_demand={reg1.load_count}|closed={reg2.active_leases}|soak={soak_ok}|z3_miss={missing_z3.available}"
expect(reg0.load_count).to_equal(0) # explained: zero eager SKLEE load before spy sklee command
expect(reg0.loaded).to_equal(false)
expect(reg1.load_count).to_equal(1) # explained: first spy sklee demand triggers exactly one provider load
expect(reg1.loaded).to_equal(true)
expect(sym_ok).to_equal(true)
expect(reg2.active_leases).to_equal(0) # explained: closing registry releases all provider leases
expect(reg2.staged_dirs).to_equal(0) # explained: closing registry cleans all private staging directories
expect(wrote_bad).to_equal(true)
expect(bad_res.is_err()).to_equal(true)
expect(soak_ok).to_equal(true) # explained: 1,000 open/error/close cycles preserve zero active leases and staging dirs
expect(missing_z3.available).to_equal(false)
expect(missing_z3.status == SkleeExplorationStatusV1.SolverMissing).to_equal(true)
expect(capture_dyn).to_contain("init=0|on_demand=1|closed=0|soak=true")
```

</details>

#### detects stale-handle reuse across relocated addresses, byte/alias bounds, unknown FFI, and masked SIMD/GPU gates (SK-06, SK-07, SK-09, SK-16)

- Run symbolic pool, byte boundary, FFI model, and 4-lane masked gather / GPU launch scenarios
   - Expected: r_low.stale_handle_caught is true
   - Expected: r_reloc.stale_handle_caught is true
   - Expected: r_low.new_handle_succeeded is true
   - Expected: r_low.two_byte_oob_caught is true
   - Expected: r_low.partial_init_caught is true
   - Expected: r_low.distinct_objects_aliased is false
   - Expected: r_low.ffi_replay_ok is true
   - Expected: r_low.simd_inactive_lane_safe is true
   - Expected: r_low.simd_active_lane_oob_caught is true
   - Expected: r_unk_ffi.unknown_ffi_unsupported is true
   - Expected: r_unk_ffi.exploration_status == SkleeExplorationStatusV1.IncompleteLimit is true
   - Expected: r_bad_ver.model_version_rejected is true
   - Expected: r_gpu.gpu_launch_unsupported is true
   - Expected: r_gpu.exploration_status == SkleeExplorationStatusV1.IncompleteLimit is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-004
# @req REQ-SKL-005
step("Run symbolic pool, byte boundary, FFI model, and 4-lane masked gather / GPU launch scenarios")
val r_low = sklee_analyze_symbolic_pool_v1(4096, true, true, true, true, false)
val r_reloc = sklee_analyze_symbolic_pool_v1(9437184, true, true, true, true, false)
val r_unk_ffi = sklee_analyze_symbolic_pool_v1(4096, false, false, true, true, false)
val r_bad_ver = sklee_analyze_symbolic_pool_v1(4096, false, true, false, true, false)
val r_gpu = sklee_analyze_symbolic_pool_v1(4096, false, true, true, true, true)

val capture_pool = "stale={r_low.stale_handle_caught}/{r_reloc.stale_handle_caught}|alias={r_low.distinct_objects_aliased}|ffi={r_unk_ffi.unknown_ffi_unsupported}|gpu={r_gpu.gpu_launch_unsupported}"
expect(r_low.stale_handle_caught).to_equal(true)
expect(r_reloc.stale_handle_caught).to_equal(true) # explained: generation defect remains caught after allocator relocation
expect(r_low.new_handle_succeeded).to_equal(true)
expect(r_low.two_byte_oob_caught).to_equal(true)
expect(r_low.partial_init_caught).to_equal(true)
expect(r_low.distinct_objects_aliased).to_equal(false) # explained: distinct logical objects never alias on coinciding offsets
expect(r_low.ffi_replay_ok).to_equal(true)
expect(r_low.simd_inactive_lane_safe).to_equal(true)
expect(r_low.simd_active_lane_oob_caught).to_equal(true)
expect(r_unk_ffi.unknown_ffi_unsupported).to_equal(true)
expect(r_unk_ffi.exploration_status == SkleeExplorationStatusV1.IncompleteLimit).to_equal(true)
expect(r_bad_ver.model_version_rejected).to_equal(true)
expect(r_gpu.gpu_launch_unsupported).to_equal(true)
expect(r_gpu.exploration_status == SkleeExplorationStatusV1.IncompleteLimit).to_equal(true)
expect(capture_pool).to_contain("alias=false|ffi=true|gpu=true")
```

</details>

#### publishes checksummed SKLW witnesses atomically on crash/retry, rejects corruptions, and preserves Spy trace-loss correlation (SK-12, SK-13)

- Simulate crash during witness publication, retry atomically, corrupt checksum/bounds/identities, and correlate Spy ring loss
   - Expected: abort_res.is_err() is true
   - Expected: exists_after_abort is false
   - Expected: tmp_after_abort is false
   - Expected: retry_res.is_ok() is true
   - Expected: decoded_res.is_ok() is true
   - Expected: spy_verd.coverage_status == SpyCoverageStatusV1.PartialTraceRingLoss is true
   - Expected: spy_verd.finding_status == SpyFindingStatusV1.ConfirmedDefect is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 64 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-006
step("Simulate crash during witness publication, retry atomically, corrupt checksum/bounds/identities, and correlate Spy ring loss")
val wit = SkleeWitnessV1(
    magic: SKLEE_WITNESS_MAGIC_V1,
    version: SKLEE_WITNESS_VERSION_V1,
    analysis_id: "an-bucket-10",
    build_id: "sha256:b1",
    mir_digest: "mir:m1",
    profile_digest: 424242,
    entry_symbol: "fixture.bucket_boundary",
    property_id: "post.ret_le_10",
    branch_arm: "high",
    input_bytes: [9 as u8],
    model_return_i64: 11,
    checksum64: 0,
    runtime_epoch_opt: None
)
val tmp_dir = secure_temp_dir("/tmp", "sklee-wit-").unwrap()
val wit_path = "{tmp_dir}/0001.sklw"

val abort_res = sklee_write_witness_atomic_v1(wit_path, wit, true)
val exists_after_abort = file_exists(wit_path)
val tmp_after_abort = file_exists("{wit_path}.tmp")

val retry_res = sklee_write_witness_atomic_v1(wit_path, wit, false)
val disk_bytes = file_read_bytes(wit_path)
val decoded_res = sklee_witness_decode_v1(disk_bytes, "sha256:b1", "mir:m1", 424242)

var bad_csum_bytes: [u8] = []
for b in disk_bytes:
    bad_csum_bytes.push(b)
bad_csum_bytes[bad_csum_bytes.len() - 1] = bad_csum_bytes[bad_csum_bytes.len() - 1] ^ (1 as u8)
val err_csum = _err_msg(sklee_witness_decode_v1(bad_csum_bytes, "sha256:b1", "mir:m1", 424242))

var trunc_bytes: [u8] = []
var ti: i64 = 0
while ti < 10 and ti < disk_bytes.len():
    trunc_bytes.push(disk_bytes[ti])
    ti = ti + 1
val err_trunc = _err_msg(sklee_witness_decode_v1(trunc_bytes, "sha256:b1", "mir:m1", 424242))
val err_build = _err_msg(sklee_witness_decode_v1(disk_bytes, "sha256:wrong", "mir:m1", 424242))
val err_mir = _err_msg(sklee_witness_decode_v1(disk_bytes, "sha256:b1", "mir:wrong", 424242))
val err_prof = _err_msg(sklee_witness_decode_v1(disk_bytes, "sha256:b1", "mir:m1", 999999))
_ = dir_remove_all(tmp_dir)

val spy_verd = spy_evaluate_verdict_v1(
    1, 0, false, SpyExecutionStatusV1.Completed,
    5, 0, false, false, false, false, 0, true
)

val capture_wit = "abort_exists={exists_after_abort}|retry={retry_res.is_ok()}|dec={decoded_res.is_ok()}|ring_loss={spy_verd.coverage_status == SpyCoverageStatusV1.PartialTraceRingLoss}"
expect(abort_res.is_err()).to_equal(true)
expect(exists_after_abort).to_equal(false) # explained: aborted writer leaves zero partial witness on disk
expect(tmp_after_abort).to_equal(false)
expect(retry_res.is_ok()).to_equal(true)
expect(decoded_res.is_ok()).to_equal(true)
expect(err_csum).to_contain("checksum_mismatch")
expect(err_trunc).to_contain("truncated_or_corrupt")
expect(err_build).to_contain("build_id_mismatch")
expect(err_mir).to_contain("mir_digest_mismatch")
expect(err_prof).to_contain("profile_digest_mismatch")
expect(spy_verd.coverage_status == SpyCoverageStatusV1.PartialTraceRingLoss).to_equal(true)
expect(spy_verd.finding_status == SpyFindingStatusV1.ConfirmedDefect).to_equal(true)
expect(capture_wit).to_contain("abort_exists=false|retry=true|dec=true|ring_loss=true")
```

</details>

#### classifies MIR/native reproduction, zero-return mismatch, unrelated same-line crash, and unavailable native backend (SK-10, SK-15, SK-24)

- Replay saved witness across MIR, qualified native, unavailable native, zero-return injection, same-line crash, and stale build
   - Expected: r_mir.finding_status == SkleeFindingStatusV1.InterpreterReproduced is true
   - Expected: r_mir.observed_return_opt ?? -1 equals `11) # explained: MIR replay reproduces model return 11 for input 0x09`
   - Expected: r_nat.finding_status == SkleeFindingStatusV1.NativeReproduced is true
   - Expected: r_nat_unavail.backend_available is false
   - Expected: r_nat_unavail.finding_status == SkleeFindingStatusV1.Candidate is true
   - Expected: r_nat_unavail.reason equals `backend_unavailable`
   - Expected: r_zero.finding_status == SkleeFindingStatusV1.ReplayMismatch is true
   - Expected: r_zero.reason equals `observed_return_mismatch`
   - Expected: r_crash.finding_status == SkleeFindingStatusV1.ReplayMismatch is true
   - Expected: r_crash.reason equals `unrelated_crash_same_line`
   - Expected: r_stale.replay_compatible is false
   - Expected: r_stale.finding_status == SkleeFindingStatusV1.ReplayMismatch is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-006
step("Replay saved witness across MIR, qualified native, unavailable native, zero-return injection, same-line crash, and stale build")
val wit = SkleeWitnessV1(
    magic: SKLEE_WITNESS_MAGIC_V1,
    version: SKLEE_WITNESS_VERSION_V1,
    analysis_id: "an-replay",
    build_id: "sha256:b1",
    mir_digest: "mir:m1",
    profile_digest: 424242,
    entry_symbol: "fixture.bucket_boundary",
    property_id: "post.ret_le_10",
    branch_arm: "high",
    input_bytes: [9 as u8],
    model_return_i64: 11,
    checksum64: 0,
    runtime_epoch_opt: None
)
val r_mir = sklee_replay_witness_v1(wit, "mir", "sha256:b1", "mir:m1", None, false, true)
val r_nat = sklee_replay_witness_v1(wit, "native", "sha256:b1", "mir:m1", None, false, true)
val r_nat_unavail = sklee_replay_witness_v1(wit, "native", "sha256:b1", "mir:m1", None, false, false)
val r_zero = sklee_replay_witness_v1(wit, "mir", "sha256:b1", "mir:m1", Some(0), false, true)
val r_crash = sklee_replay_witness_v1(wit, "native", "sha256:b1", "mir:m1", None, true, true)
val r_stale = sklee_replay_witness_v1(wit, "mir", "sha256:stale", "mir:m1", None, false, true)

val capture_rep = "mir={r_mir.finding_status == SkleeFindingStatusV1.InterpreterReproduced}|nat={r_nat.finding_status == SkleeFindingStatusV1.NativeReproduced}|unavail={r_nat_unavail.reason}|zero={r_zero.reason}|crash={r_crash.reason}"
expect(r_mir.finding_status == SkleeFindingStatusV1.InterpreterReproduced).to_equal(true)
expect(r_mir.observed_return_opt ?? -1).to_equal(11) # explained: MIR replay reproduces model return 11 for input 0x09
expect(r_nat.finding_status == SkleeFindingStatusV1.NativeReproduced).to_equal(true)
expect(r_nat_unavail.backend_available).to_equal(false)
expect(r_nat_unavail.finding_status == SkleeFindingStatusV1.Candidate).to_equal(true)
expect(r_nat_unavail.reason).to_equal("backend_unavailable")
expect(r_zero.finding_status == SkleeFindingStatusV1.ReplayMismatch).to_equal(true)
expect(r_zero.reason).to_equal("observed_return_mismatch")
expect(r_crash.finding_status == SkleeFindingStatusV1.ReplayMismatch).to_equal(true)
expect(r_crash.reason).to_equal("unrelated_crash_same_line")
expect(r_stale.replay_compatible).to_equal(false)
expect(r_stale.finding_status == SkleeFindingStatusV1.ReplayMismatch).to_equal(true)
expect(capture_rep).to_contain("mir=true|nat=true|unavail=backend_unavailable")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl`; SHA-256: `74b79e496fdd3348360dc65ae4841aaa58f52f24acfe6c25f8f81eeb62884d4d`.
