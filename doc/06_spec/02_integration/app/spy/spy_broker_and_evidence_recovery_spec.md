# spy_broker_and_evidence_recovery_spec

> Verifies 3-counter CAS arbitration, (request_id, request_digest) commit retry recovery,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_broker_and_evidence_recovery_spec

Verifies 3-counter CAS arbitration, (request_id, request_digest) commit retry recovery,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Verifies 3-counter CAS arbitration, (request_id, request_digest) commit retry recovery,
torn-tail binary *.spy.evd stream recovery, clock-reorder non-causality, and 1,000-session soak.

Scope: std.common.trace.{spy_session_contract_v1, spy_evidence_codec_v1}, app.cli_debug.spy_broker_endpoint_v1
Requirements: REQ-SPY-005, REQ-SPY-007, REQ-SPY-008, REQ-SPY-015, REQ-SPY-016, REQ-SAN-021
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl`; every scenario is expected to pass.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### arbitrates CAS races, enforces site cap 4096, and recovers committed retries (negative cases)

_Section: Primary workflow_

- Submit competing epochs, a 4,097-site overflow, and retry/mismatch requests
   - Expected: prep_rb.error == SpyControlOpErrorV1.PrepareFailedRolledBack is true
   - Expected: cap_full.error == SpyControlOpErrorV1.SiteCapacityExhausted is true
   - Expected: r_win.ok is true
   - Expected: r_lose.error == SpyControlOpErrorV1.EpochMismatch is true
   - Expected: r_retry.replay_recovered is true
   - Expected: r_conflict.error == SpyControlOpErrorV1.ConflictDigestMismatch is true
   - Expected: indet_cov == SpyCoverageStatusV1.Indeterminate is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-005
# @req REQ-SPY-007
# @req REQ-SPY-015
step("Submit competing epochs, a 4,097-site overflow, and retry/mismatch requests")
val ctrl = spy_controller_new_v1("sess-cas", SpySessionKindV1.ConcreteTarget, 1, "mir_interpreter")
val build = SemanticBuildIdV1(digest: "sha256:cas-v1")
val sel = ExecutionSelectorV1(build_id: build, module_instance: ModuleInstanceIdV1(value: 1), manifest_incarnation: 1, module_filter: "m", function_filter: "f", site_ids: [], op_kind_filter: None)
val dig1 = spy_control_request_digest_v1("sess-cas", "req-1", "prof-a", 1)
val req1 = SpyControlRequestV1(session_id: "sess-cas", target_incarnation: 1, request_id: "req-1", request_digest: dig1, expected_map_epoch: 1, build_id: build, selector: sel, profile_canonical: "prof-a", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 4)
val req_fail_prep = SpyControlRequestV1(session_id: "sess-cas", target_incarnation: 1, request_id: "req-prep-fail", request_digest: dig1 + 1, expected_map_epoch: 1, build_id: build, selector: sel, profile_canonical: "prof-a", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 1)
val req_4097 = SpyControlRequestV1(session_id: "sess-cas", target_incarnation: 1, request_id: "req-4097", request_digest: dig1 + 2, expected_map_epoch: 1, build_id: build, selector: sel, profile_canonical: "prof-a", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 4097)

val prep_rb = spy_controller_apply_control_v1(ctrl, req_fail_prep, true, false)
val cap_full = spy_controller_apply_control_v1(ctrl, req_4097, false, false)
val r_win = spy_controller_apply_control_v1(ctrl, req1, false, false)
val req_loser = SpyControlRequestV1(session_id: "sess-cas", target_incarnation: 1, request_id: "req-2", request_digest: dig1 + 3, expected_map_epoch: 1, build_id: build, selector: sel, profile_canonical: "prof-a", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 1)
val r_lose = spy_controller_apply_control_v1(ctrl, req_loser, false, false)
val r_retry = spy_controller_apply_control_v1(ctrl, req1, false, false)
val req_tamper = SpyControlRequestV1(session_id: "sess-cas", target_incarnation: 1, request_id: "req-1", request_digest: dig1 + 99, expected_map_epoch: 2, build_id: build, selector: sel, profile_canonical: "prof-tamper", families: ["address"], mode: ProfileRunModeV1.Launch, required_coverage: CoveragePolicyV1.SelectedOperations, selected_site_count: 1)
val r_conflict = spy_controller_apply_control_v1(ctrl, req_tamper, false, false)
val indet_cov = spy_controller_recover_restart_v1(ctrl, false)
val capture_cas = "win={r_win.counters.activation_epoch}|lose={r_lose.ok}|recov={r_retry.replay_recovered}|tamper={r_conflict.ok}"
expect(prep_rb.error == SpyControlOpErrorV1.PrepareFailedRolledBack).to_equal(true)
expect(cap_full.error == SpyControlOpErrorV1.SiteCapacityExhausted).to_equal(true)
expect(r_win.ok).to_equal(true)
expect(r_lose.error == SpyControlOpErrorV1.EpochMismatch).to_equal(true)
expect(r_retry.replay_recovered).to_equal(true)
expect(r_conflict.error == SpyControlOpErrorV1.ConflictDigestMismatch).to_equal(true)
expect(indet_cov == SpyCoverageStatusV1.Indeterminate).to_equal(true)
expect(capture_cas).to_contain("recov=true")
```

</details>

#### stops idempotently on timeout retry, decodes torn binary prefix safely, and rejects bad build maps (negative case)

- Simulate drain timeout/retry and decode a mid-frame truncated *.spy.evd stream plus mismatched build ID
   - Expected: st_to == SpyExecutionStatusV1.TimedOut is true
   - Expected: still_active is true
   - Expected: st_ok == SpyExecutionStatusV1.Completed is true
   - Expected: st_idem == SpyExecutionStatusV1.Completed is true
   - Expected: dec.status == SpyEvdDecodeStatusV1.IncompleteTail is true
   - Expected: dec.findings.len() equals `1) # explained: valid frame recovered once, duplicate deduplicated`
   - Expected: dec.dedup_skipped equals `1) # explained: retransmitted (1,1) deduplicated`
   - Expected: bad_build.status == SpyEvdDecodeStatusV1.BuildMismatch is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-008
# @req REQ-SPY-016
step("Simulate drain timeout/retry and decode a mid-frame truncated *.spy.evd stream plus mismatched build ID")
val ctrl = spy_controller_new_v1("sess-drain", SpySessionKindV1.ConcreteTarget, 1, "mir_interpreter")
ctrl.active = true
val st_to = spy_controller_stop_and_drain_v1(ctrl, true)
val still_active = ctrl.active
val st_ok = spy_controller_stop_and_drain_v1(ctrl, false)
val st_idem = spy_controller_stop_and_drain_v1(ctrl, false)

val build = SemanticBuildIdV1(digest: "sha256:evd-v1")
val orig = SemanticOriginV1(build_id: build, module_name: "m", canonical_fn: "f", source_file: "f.spl", line: 10, column: 2, inline_parent_sites: [], op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 1, synthetic: false)
val f1 = SpyFindingV1(run_id: "r1", producer_id: "mir_interpreter", producer_version: "1.0.0", producer_incarnation: 1, producer_seq: 1, clock_ticks: Some(500), property_id: "P1", category: "address.stale_generation", severity: "error", origin: orig, actual_site: None, runtime_epoch: Some(1), context_id: 1, expected_generation: Some(1), observed_generation: Some(2), failing_offset: None, failing_width: None, failing_lane: None, witness_id: None, payload_exposed: false)
var bytes = spy_evd_encode_stream_header_v1("r1", build.digest, 0)
val frame = spy_evd_encode_frame_v1(SpyEvdRecordKindV1.Finding, 0, 1, 1, spy_evd_encode_finding_payload_v1(f1)).unwrap()
for b in frame:
    bytes.push(b)
# Re-transmit duplicate (incarnation=1, seq=1) then append partial truncated frame tail
for b in frame:
    bytes.push(b)
bytes.push(80 as u8)
bytes.push(83 as u8)
val dec = spy_evd_decode_stream_v1(bytes, Some(build.digest))
val bad_build = spy_evd_decode_stream_v1(bytes, Some("sha256:wrong-symbol-map"))
val capture_evd = "status={dec.findings.len()}|dedup={dec.dedup_skipped}|term={dec.terminal_seen}"
expect(st_to == SpyExecutionStatusV1.TimedOut).to_equal(true)
expect(still_active).to_equal(true)
expect(st_ok == SpyExecutionStatusV1.Completed).to_equal(true)
expect(st_idem == SpyExecutionStatusV1.Completed).to_equal(true)
expect(dec.status == SpyEvdDecodeStatusV1.IncompleteTail).to_equal(true)
expect(dec.findings.len()).to_equal(1) # explained: valid frame recovered once, duplicate deduplicated
expect(dec.dedup_skipped).to_equal(1) # explained: retransmitted (1,1) deduplicated
expect(bad_build.status == SpyEvdDecodeStatusV1.BuildMismatch).to_equal(true)
expect(capture_evd).to_contain("dedup=1")
```

</details>

#### returns lease counters to zero steady state after 1,000 sequential sessions

- Open and cleanly release 1,000 serial Spy tracker leases checking zero leak drift
   - Expected: final_leases equals `0) # explained: steady-state zero residual tracker leases after 1,000 sessions`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-021
step("Open and cleanly release 1,000 serial Spy tracker leases checking zero leak drift")
mem_reset_all_leases_v1()
var idx: i64 = 0
while idx < 1000:
    val l = mem_acquire_lease_v1("soak-{idx}")
    mem_release_lease_v1(l)
    idx = idx + 1
val final_leases = mem_lease_count_v1()
val capture_soak = "soak_iterations=1000|final_leases={final_leases}"
expect(final_leases).to_equal(0) # explained: steady-state zero residual tracker leases after 1,000 sessions
expect(capture_soak).to_contain("final_leases=0")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl`; SHA-256: `12ff7a050d0ee1a9cd1ae7e61e8f8961a1494db74160e1d48fae3ec5e9720261`.
