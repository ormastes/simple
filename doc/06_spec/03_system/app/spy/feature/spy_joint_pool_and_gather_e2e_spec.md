# spy_joint_pool_and_gather_e2e_spec

> End-to-end acceptance specification for Report 0 & 1 joint demonstrations: single-slot reused

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_joint_pool_and_gather_e2e_spec

End-to-end acceptance specification for Report 0 & 1 joint demonstrations: single-slot reused

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/spy/feature/spy_joint_pool_and_gather_e2e_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
End-to-end acceptance specification for Report 0 & 1 joint demonstrations: single-slot reused
pool read across Checked Interpreter + SKLEE + Native parity, 16-mask gather matrix, scope
honesty, erased build InstrumentationAbsent, bootstrap CI gate, and 3D result dimensions.

Scope: app.spy.session_cli_v1, std.common.rt_base.checked_ops_v1, std.common.trace, std.nogc_sync_mut.trace.spy_evidence_writer_v1
Requirements: REQ-SAN-002, REQ-SAN-007, REQ-SAN-019, REQ-SAN-020, REQ-SPY-002, REQ-SPY-009, REQ-SPY-012, REQ-SPY-017, REQ-JNT-001, REQ-JNT-002
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/03_system/app/spy/feature/spy_joint_pool_and_gather_e2e_spec.spl`; every scenario is expected to pass.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### catches reused-slot stale read gen=1/val=17 before exposing gen=2/val=41 across Tracks 0-3

_Section: Primary workflow_

- Run shared pool gen=1->2 stale/valid control, SKLEE witness, and cross-track correlation
   - Expected: stale_out.ok is false
   - Expected: stale_out.payload_exposed is false
   - Expected: stale_out.expected_generation equals `1) # explained: stale handle A expected generation 1`
   - Expected: stale_out.actual_generation equals `2) # explained: recycled slot currently holds generation 2`
   - Expected: valid_out.ok is true
   - Expected: wit_opt.is_some() is true
   - Expected: join_ok.complete_all_tracks is true
   - Expected: join_miss.complete_all_tracks is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-002
# @req REQ-JNT-001
step("Run shared pool gen=1->2 stale/valid control, SKLEE witness, and cross-track correlation")
val build = SemanticBuildIdV1(digest: "sha256:joint-pool-v1")
val orig = SemanticOriginV1(
    build_id: build, module_name: "tests.pool_reuse", canonical_fn: "stale_read",
    source_file: "pool.spl", line: 38, column: 9, inline_parent_sites: [],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 1, synthetic: false
)
val dir = core_object_directory_new_v1(1048576, false)
val store = core_finding_store_new_v1("joint-01", Some(1), 64)
val h_a = core_dir_alloc_slot_v1(dir, store, 0, 1, 1, 4096, 8, "slot0", orig, 4294967295).unwrap()
core_dir_free_v1(dir, store, h_a, orig)
val h_b = core_dir_alloc_slot_v1(dir, store, 0, 1, 1, 4096, 8, "slot0", orig, 4294967295).unwrap()

val stale_out = core_dir_check_access_v1(dir, store, h_a, 0, 8, orig, Some("wit-sklee-joint-01"))
val valid_out = core_dir_check_access_v1(dir, store, h_b, 0, 8, orig, None)
val (wit_opt, sk_find, _) = sklee_analyze_pool_fixture_v1("sklee-joint", build, "stale_read", 4)
val join_ok = spy_correlate_joint_runs_v1(store.findings, sk_find, store.findings, false, false)
val join_miss = spy_correlate_joint_runs_v1(store.findings, sk_find, [], true, false)
val capture_joint = "stale_ok={stale_out.ok}|exposed={stale_out.payload_exposed}|valid={valid_out.ok}|join={join_ok.complete_all_tracks}|miss={join_miss.complete_all_tracks}"
expect(stale_out.ok).to_equal(false)
expect(stale_out.payload_exposed).to_equal(false)
expect(stale_out.expected_generation).to_equal(1) # explained: stale handle A expected generation 1
expect(stale_out.actual_generation).to_equal(2) # explained: recycled slot currently holds generation 2
expect(valid_out.ok).to_equal(true)
expect(wit_opt.is_some()).to_equal(true)
expect(join_ok.complete_all_tracks).to_equal(true)
expect(join_miss.complete_all_tracks).to_equal(false)
expect(capture_joint).to_contain("exposed=false")
```

</details>

#### evaluates all 16 masks on [0,1,2,4] with exact 8 active-lane-3 failures and 8 passes

- Enumerate masks 0..15 verifying inactive lane 3 skips bounds fault while active lane 3 traps
   - Expected: pass_count equals `8) # explained: exactly 8 masks leave lane 3 (index 4) inactive`
   - Expected: fail_count equals `8) # explained: exactly 8 masks enable lane 3 (index 4) out-of-bounds`
   - Expected: lane3_fail equals `8) # explained: every failing mask identifies lane index 3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-007
# @req REQ-JNT-002
step("Enumerate masks 0..15 verifying inactive lane 3 skips bounds fault while active lane 3 traps")
var fail_count: i64 = 0
var pass_count: i64 = 0
var lane3_fail: i64 = 0
var mask: i64 = 0
while mask < 16:
    val res = check_masked_lanes_v1([0, 1, 2, 4], mask as u64, 4, 16)
    if res.ok:
        pass_count = pass_count + 1
    else:
        fail_count = fail_count + 1
        if res.first_failing_lane == 3:
            lane3_fail = lane3_fail + 1
    mask = mask + 1
val capture_gather = "pass={pass_count}|fail={fail_count}|lane3={lane3_fail}"
expect(pass_count).to_equal(8) # explained: exactly 8 masks leave lane 3 (index 4) inactive
expect(fail_count).to_equal(8) # explained: exactly 8 masks enable lane 3 (index 4) out-of-bounds
expect(lane3_fail).to_equal(8) # explained: every failing mask identifies lane index 3
expect(capture_gather).to_contain("lane3=8")
```

</details>

#### refuses erased builds with InstrumentationAbsent and preserves defects under ring loss (negative cases)

- Request selection on erased_native and evaluate confirmed defect with trace_lost_events > 0
   - Expected: rec_erased.error == SpyControlOpErrorV1.InstrumentationAbsent is true
   - Expected: verd_sat.finding_status == SpyFindingStatusV1.ConfirmedDefect is true
   - Expected: verd_sat.coverage_status == SpyCoverageStatusV1.PartialTraceRingLoss is true
   - Expected: verd_sat.clean_run_gate_pass is false
   - Expected: verd_budget.coverage_status == SpyCoverageStatusV1.BoundedIncomplete is true
   - Expected: verd_budget.clean_run_gate_pass is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-002
# @req REQ-SPY-009
# @req REQ-SPY-017
step("Request selection on erased_native and evaluate confirmed defect with trace_lost_events > 0")
val ctrl_erased = spy_controller_new_v1("erased-01", SpySessionKindV1.ConcreteTarget, 1, "erased_native")
val build = SemanticBuildIdV1(digest: "sha256:erased-v1")
val sel = ExecutionSelectorV1(build_id: build, module_instance: ModuleInstanceIdV1(value: 1), manifest_incarnation: 1, module_filter: "m", function_filter: "f", site_ids: [], op_kind_filter: None)
val req = SpyControlRequestV1(session_id: "erased-01", target_incarnation: 1, request_id: "r-erased", request_digest: 11, expected_map_epoch: 1, build_id: build, selector: sel, profile_canonical: "p", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 1)
val rec_erased = spy_controller_apply_control_v1(ctrl_erased, req, false, false)

val verd_sat = spy_evaluate_verdict_v1(1, 0, false, SpyExecutionStatusV1.Completed, 25, 0, false, false, false, false, 0, true)
val verd_budget = spy_evaluate_verdict_v1(0, 0, false, SpyExecutionStatusV1.BudgetExhausted, 0, 0, false, false, false, false, 0, false)
val capture_verdicts = "erased={rec_erased.ok}|sat_clean={verd_sat.clean_run_gate_pass}|budget_clean={verd_budget.clean_run_gate_pass}"
expect(rec_erased.error == SpyControlOpErrorV1.InstrumentationAbsent).to_equal(true)
expect(verd_sat.finding_status == SpyFindingStatusV1.ConfirmedDefect).to_equal(true)
expect(verd_sat.coverage_status == SpyCoverageStatusV1.PartialTraceRingLoss).to_equal(true)
expect(verd_sat.clean_run_gate_pass).to_equal(false)
expect(verd_budget.coverage_status == SpyCoverageStatusV1.BoundedIncomplete).to_equal(true)
expect(verd_budget.clean_run_gate_pass).to_equal(false)
expect(capture_verdicts).to_contain("erased=false")
```

</details>

#### gates prepared-idle overhead at <=2.0% median CI and <=5.0% text growth using paired bootstrap

- Evaluate 30 paired AB/BA baseline vs prepared-idle samples and boundary inconclusive sample
   - Expected: pass_gate.status == SpyPerfGateStatusV1.Pass is true
   - Expected: inc_gate.status == SpyPerfGateStatusV1.Inconclusive is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-012
# @req REQ-SAN-019
# @req REQ-SAN-020
step("Evaluate 30 paired AB/BA baseline vs prepared-idle samples and boundary inconclusive sample")
var base_30: [i64] = []
var cand_ok: [i64] = []
var cand_inc: [i64] = []
var k: i64 = 0
while k < 30:
    base_30.push(10000)
    cand_ok.push(10100)
    cand_inc.push(if (k % 2) == 0: 10050 else: 10350)
    k = k + 1
val pass_gate = spy_eval_paired_perf_gate_v1(base_30, cand_ok, 100000, 103000, 200)
val inc_gate = spy_eval_paired_perf_gate_v1(base_30, cand_inc, 100000, 103000, 200)
val capture_perf = "pass={pass_gate.ci95_high_bps}|inc={inc_gate.ci95_high_bps}"
expect(pass_gate.status == SpyPerfGateStatusV1.Pass).to_equal(true)
expect(inc_gate.status == SpyPerfGateStatusV1.Inconclusive).to_equal(true)
expect(capture_perf).to_contain("pass=100")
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

Source: `test/03_system/app/spy/feature/spy_joint_pool_and_gather_e2e_spec.spl`; SHA-256: `e5cdad5d75dfab9977f782ff227f89bcb46a50d1c10fc95497bdd236cdd15c85`.
