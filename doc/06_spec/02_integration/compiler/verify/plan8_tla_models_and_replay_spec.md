# Plan 8 Wave 6 TLA+ Models, Guard-Removal Replay, and Live CLI Verification Spec

> Verifies all 14 TLA+ entries registered in `registered_formal_models_v1()` have

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 6 TLA+ Models, Guard-Removal Replay, and Live CLI Verification Spec

Verifies all 14 TLA+ entries registered in `registered_formal_models_v1()` have

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/verify/plan8_tla_models_and_replay_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies all 14 TLA+ entries registered in `registered_formal_models_v1()` have
non-empty `.tla` and `.cfg` files declaring `TypeOK` and their registered
safety invariants, replays valid vs guard-removal mutant traces via
`TlaActionMappingV1`, and confirms `simple verify --backend tla --exec-tlc`
honestly reports `ToolUnavailable` (exit 2) when JVM TLC is absent.

## Scenarios

### Plan 8 Wave 6 TLA+ Models, Guard Mutants, and Trace Replay

#### validates all 14 registered TLA+ models declare TypeOK and their registered invariant

- Inspect every backend=tla entry in registered_formal_models_v1()
   - Expected: file_exists(tla_file) is true
   - Expected: file_exists(cfg_file) is true
   - Expected: tla_src.len() > 20 is true
   - Expected: cfg_src.len() > 10 is true
   - Expected: tla_count equals `14`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect every backend=tla entry in registered_formal_models_v1()")
var tla_count = 0
for m in registered_formal_models_v1():
    if m.backend == "tla":
        tla_count = tla_count + 1
        val tla_file = m.path + ".tla"
        val cfg_file = m.cfg_or_root
        expect(file_exists(tla_file)).to_equal(true)
        expect(file_exists(cfg_file)).to_equal(true)
        val tla_src = file_read(tla_file)
        val cfg_src = file_read(cfg_file)
        expect(tla_src.len() > 20).to_equal(true)
        expect(cfg_src.len() > 10).to_equal(true)
        expect(tla_src).to_contain("TypeOK")
        expect(tla_src).to_contain(m.invariant_or_claim)
        expect(cfg_src).to_contain(m.invariant_or_claim)
expect(tla_count).to_equal(14)
```

</details>

#### replays valid publication traces cleanly and detects guard-removal & digest mutants

- Replay guarded publication sequence -> Matched
   - Expected: ok_res.status == TlcReplayStatusV1.Matched is true
- Replay interleaving with guard disabled (stale worker after edit) -> Violated
   - Expected: viol_res.status == TlcReplayStatusV1.Violated is true
- Verify tampered input digest -> StaleInputDigest
   - Expected: stale_res.status == TlcReplayStatusV1.StaleInputDigest is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Replay guarded publication sequence -> Matched")
val mapping = _tla_mapping_v1()
val digest = sha256_text("tla-plan8-w6-inputs")
val ok_bundle = TraceAttemptObservationBundleV1(
    run_id: "w6-r1",
    attempt_id: "att-1",
    capture_completeness: TraceCaptureCompletenessV1.Complete,
    dropped_events: 0,
    transitions: [
        TraceTransitionEventV1(step: 1, worker_id: "w1", sequence: 1, causal_parent: 0, action: "start_worker", module_id: "cache_pub", source_locator: "s:1", before_state: "head=0", after_state: "head=0", state_delta: "cap=0"),
        TraceTransitionEventV1(step: 2, worker_id: "w1", sequence: 2, causal_parent: 1, action: "prepare_publish", module_id: "cache_pub", source_locator: "s:2", before_state: "head=0", after_state: "head=0", state_delta: "prep"),
        TraceTransitionEventV1(step: 3, worker_id: "w1", sequence: 3, causal_parent: 2, action: "commit_publish", module_id: "cache_pub", source_locator: "s:3", before_state: "head=0", after_state: "shown=0", state_delta: "shown=0")
    ]
)
val ok_res = replay_trace_against_publication_model_v1(ok_bundle, mapping, digest, digest, true)
expect(ok_res.status == TlcReplayStatusV1.Matched).to_equal(true)
expect(encode_tlc_trace_replay_sdn_v1(ok_res)).to_contain("simple.verification.tlc-trace-receipt/v1")

step("Replay interleaving with guard disabled (stale worker after edit) -> Violated")
val mutant_bundle = TraceAttemptObservationBundleV1(
    run_id: "w6-r2",
    attempt_id: "att-mut",
    capture_completeness: TraceCaptureCompletenessV1.Complete,
    dropped_events: 0,
    transitions: [
        TraceTransitionEventV1(step: 1, worker_id: "w1", sequence: 1, causal_parent: 0, action: "start_worker", module_id: "cache_pub", source_locator: "s:1", before_state: "head=0", after_state: "head=0", state_delta: "cap=0"),
        TraceTransitionEventV1(step: 2, worker_id: "w2", sequence: 2, causal_parent: 1, action: "edit_revision", module_id: "cache_pub", source_locator: "s:2", before_state: "head=0", after_state: "head=1", state_delta: "head=1"),
        TraceTransitionEventV1(step: 3, worker_id: "w1", sequence: 3, causal_parent: 2, action: "commit_publish", module_id: "cache_pub", source_locator: "s:3", before_state: "head=1", after_state: "shown=0", state_delta: "shown=0")
    ]
)
val viol_res = replay_trace_against_publication_model_v1(mutant_bundle, mapping, digest, digest, false)
expect(viol_res.status == TlcReplayStatusV1.Violated).to_equal(true)

step("Verify tampered input digest -> StaleInputDigest")
val stale_res = replay_trace_against_publication_model_v1(ok_bundle, mapping, digest, sha256_text("drifted"), true)
expect(stale_res.status == TlcReplayStatusV1.StaleInputDigest).to_equal(true)
```

</details>

#### reports truthful ToolUnavailable (exit 2) from live verify --backend tla --exec-tlc on JVM-less host

- Invoke verify CLI with --backend tla --model compiler.short_borrow_lease --exec-tlc
   - Expected: bin != "" is true
   - Expected: code as i64 equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke verify CLI with --backend tla --model compiler.short_borrow_lease --exec-tlc")
val bin = resolve_p1_seed_binary_v1()
expect(bin != "").to_equal(true)
val (out, err, code) = process_run_timeout(bin, [
    "run", "src/app/verify/main.spl",
    "--backend", "tla", "--model", "compiler.short_borrow_lease", "--exec-tlc"
], 60000)
expect(code as i64).to_equal(2)
expect(out + "\n" + err).to_contain("TLC unavailable")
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
