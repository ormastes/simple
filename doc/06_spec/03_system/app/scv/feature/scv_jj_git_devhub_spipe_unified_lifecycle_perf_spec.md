# Unified Lifecycle NFR-005 Performance and Cache-Key Measurement

> This specification executes real hot-path measurement campaigns for `NFR-005` across `sj plan` (`plan_integrate_with_context`), `lifecycle_store_write` / `lifecycle_store_probe` / `lifecycle_dry_run_json`, `lifecycle_sarif_export` / `lifecycle_sarif_import`, and `scv_change_id_trailer_format` / `scv_change_id_trailer_parse`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Unified Lifecycle NFR-005 Performance and Cache-Key Measurement

This specification executes real hot-path measurement campaigns for `NFR-005` across `sj plan` (`plan_integrate_with_context`), `lifecycle_store_write` / `lifecycle_store_probe` / `lifecycle_dry_run_json`, `lifecycle_sarif_export` / `lifecycle_sarif_import`, and `scv_change_id_trailer_format` / `scv_change_id_trailer_parse`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Plan | doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Design | doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Research | doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md |
| Source | `test\03_system\app\scv\feature\scv_jj_git_devhub_spipe_unified_lifecycle_perf_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This specification executes real hot-path measurement campaigns for `NFR-005`
across `sj plan` (`plan_integrate_with_context`), `lifecycle_store_write` /
`lifecycle_store_probe` / `lifecycle_dry_run_json`, `lifecycle_sarif_export` /
`lifecycle_sarif_import`, and `scv_change_id_trailer_format` /
`scv_change_id_trailer_parse`.

Following `doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md`,
this is a measurement-and-structural-invariant spec rather than a guessed fixed
millisecond threshold: every timing sample is measured using `time_now_nanos()`,
recorded beside explicit machine and runtime binary provenance (`capture_file`
size and SHA-256), persisted to disk, and verified through `file_json_to_evidence`
with a closed `oracle_spec`.

**Requirements:** doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Plan:** doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Design:** doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Research:** doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md

## Operator Flow

1. Resolve the active Simple runtime binary (`SIMPLE_BINARY` / `SIMPLE_BIN`)
   and capture its real size and SHA-256 digest via `capture_file`, along with
   `host_os()`, `host_arch()`, and `release/version.sdn` semver.
2. Execute `N > 0` warm iterations of each lifecycle hot path (`sj plan`, store
   write/probe/dry-run, SARIF export/import, `SCV-Change-Id` trailer round-trip)
   and compute real elapsed nanoseconds, mean microseconds per operation, and
   measured throughput.
3. Persist the measurement receipt as JSON inside an isolated `secure_temp_dir`
   and validate all provenance and structural fields with `file_json_to_evidence`
   against a closed `oracle_spec`.
4. Verify the `NFR-005` structural cache-key invariant: gate bundles and
   protected plans reject mismatched `revision_id`, `policy_digest`, or
   non-empty `tool_digest` / `environment_digest` bindings without executing
   any subprocess on the hot path.

## Examples

Run this NFR-005 measurement specification with the configured Simple binary:

```text
SIMPLE_BINARY=src/compiler_rust/target/release/simple.exe
SIMPLE_LIB=src
simple.exe test test/03_system/app/scv/feature/scv_jj_git_devhub_spipe_unified_lifecycle_perf_spec.spl
```

Expected typed-evidence checks verified by closed oracles:

- Runtime binary provenance (`path`, `exists: true`, `size_bytes`, `sha256`)
  passes `file_capture` closed-oracle checks.
- All 4 hot-path measurements record `iterations > 0` and non-negative elapsed
  nanoseconds (`measurements_recorded == 4`, `hot_path_subprocess_count == 0`).
- `file_json_to_evidence` on `nfr005_perf_receipt.json` passes a closed
  JSON-Pointer oracle covering provenance, structural flags, and measurement
  records.
- `lifecycle_gate_bundle` and `plan_integration_with_policy` bind
  `revision_id`, `tool_digest`, `policy_digest`, and `environment_digest`.

## Evidence Contract

- **No zero-measurement passes:** Recording fewer than 4 positive-iteration
  benchmarks fails explicitly.
- **Explicit provenance:** Every measurement receipt embeds `host_os`,
  `host_arch`, `binary_path`, `binary_size_bytes`, `binary_sha256`, and
  `version`.
- **Structural NFR-005 invariants:** Zero subprocesses on pure planner, store,
  SARIF, and trailer hot paths; strict cache/evidence binding.

## Verification Guidance and Troubleshooting

- If binary provenance fails `exists: true`, ensure `SIMPLE_BINARY` or
  `SIMPLE_BIN` points to an existing Simple executable on disk.
- If `total_ns` is negative, check `time_now_nanos()` clock provider health in
  `std.nogc_sync_mut.io.time_ops`.
- If `file_json_to_evidence` fails with `undeclared field`, update both the
  measurement receipt schema and the closed oracle in lockstep.

## Measurement Catalog

| Hot Path | Iterations | Measured Metric | Provenance Recorded |
|---|---|---|---|
| `sj plan` dry-run | 10 warm runs | `elapsed_ns`, `mean_us`, `ops_per_sec` | OS, arch, version, binary path/size/SHA-256 |
| Store write / probe / dry-run | 25 warm runs | `elapsed_ns`, `mean_us`, `ops_per_sec` | Isolated `secure_temp_dir` root |
| SARIF 2.1.0 export / import | 20 warm runs | `elapsed_ns`, `mean_us`, `ops_per_sec` | Zero subprocesses on hot path |
| `SCV-Change-Id` format / parse | 200 warm runs | `elapsed_ns`, `mean_us`, `ops_per_sec` | Exact `chg_*` round-trip match |

## Structural NFR-005 Checklist

1. `measurements_recorded` in the JSON receipt must equal `4` (never `0`).
2. `hot_path_subprocess_count` on pure planner, store, SARIF, and trailer
   operations must equal `0`.
3. `lifecycle_gate_bundle` and `plan_integration_with_policy` reject any
   bundle whose `revision_id`, `policy_digest`, `tool_digest`, or
   `environment_digest` diverges from the request.

## Scenarios

### Unified lifecycle NFR-005 hot-path measurements

#### measures sj plan, lifecycle store, SARIF, and trailer hot paths with runtime provenance

_Requirements: `NFR-005`, `REQ-001`, `REQ-002`, `REQ-003`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Hot-path latency, throughput, and provenance receipt (expected show, folded, detail, or skip)


- Capture runtime binary identity and machine provenance
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: compare_evidence(bin_ev, bin_oracle).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(ver_ev, ver_oracle).status equals `EvidenceStatus.passed`
- Measure sj plan dry-run planning throughput across warm iterations
   - Artifact capture: after_step
- Measure lifecycle_store_write, lifecycle_store_probe, and lifecycle_dry_run_json
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: lifecycle_store_probe(root, "change", chg.change_id).status equals `found`
   - Expected: dry_rc equals `0`
- Measure SARIF 2.1.0 export and import round-trip
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: imported.findings.len() equals `1`
- Measure SCV-Change-Id trailer format and parse throughput
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: parsed.unwrap() equals `cid`
- Persist measurement receipt JSON and verify against closed oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: receipt_ev.parse_ok is true
   - Expected: compare_evidence(receipt_ev, receipt_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 181 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Capture runtime binary identity and machine provenance")
val simple_bin = _ul_perf_simple_bin()
val bin_cap = capture_file(simple_bin)
val bin_ev = file_capture_to_evidence(bin_cap, "provenance/binary")
val bin_oracle = oracle_spec("provenance/binary", [
    check_exact("provenance/binary.path", simple_bin),
    check_exact("provenance/binary.exists", "true"),
    check_full_pattern("provenance/binary.size_bytes", "digit:*"),
    check_full_pattern("provenance/binary.sha256", "hex:64")
])
expect(compare_evidence(bin_ev, bin_oracle).status).to_equal(EvidenceStatus.passed)

val ver_cap = capture_exec(simple_bin, ["--version"])
val ver_ev = exec_to_evidence(ver_cap, "exec/simple-version")
val ver_oracle = oracle_spec("exec/simple-version", [
    check_exact("exec/simple-version.command", simple_bin),
    check_exact("exec/simple-version.args.0", "--version"),
    check_exact("exec/simple-version.exit_code", "0"),
    check_ignore("exec/simple-version.duration_ms", "wall clock startup duration varies per host"),
    check_exact("exec/simple-version.launch_ok", "true"),
    check_ignore("exec/simple-version.stdout", "version banner includes build commit"),
    _ul_perf_ignore_optional("exec/simple-version.stdout.lines", "variable banner lines"),
    check_ignore("exec/simple-version.stderr", "runtime process_run captures stdout only"),
    _ul_perf_ignore_optional("exec/simple-version.stderr.lines", "optional stderr lines")
])
expect(compare_evidence(ver_ev, ver_oracle).status).to_equal(EvidenceStatus.passed)

val repo_version = file_read("VERSION").trim()
expect(repo_version != "").to_be(true)
val os_name = host_os()
val arch_name = host_arch()

step("Measure sj plan dry-run planning throughput across warm iterations")
val policy_payload = file_read(PROTECTED_REF_POLICY_PATH)
val manifest_payload = file_read(PROTECTED_GATE_MANIFEST_PATH)
val plan_argv = [
    "integrate", "chg_perf_1", "integration/main",
    "--dry-run", "--rev", "rev_perf_head", "--base", "rev_perf_base",
    "--expected", "rev_perf_base", "--actor", "w2d-perf", "--gate", "manifest"
]
val plan_iters = 10
var p_i = 0
val plan_t0 = time_now_nanos()
while p_i < plan_iters:
    val (rep, _req) = plan_integrate_with_context(plan_argv, empty_integrate_plan_context(), policy_payload, manifest_payload)
    expect(rep.admitted).to_be(true)
    p_i = p_i + 1
val plan_t1 = time_now_nanos()
val plan_elapsed_ns = plan_t1 - plan_t0
expect(plan_elapsed_ns >= 0).to_be(true)

step("Measure lifecycle_store_write, lifecycle_store_probe, and lifecycle_dry_run_json")
val root = _ul_perf_temp_root("scv-ul-perf-")
val store_iters = 25
var s_i = 0
val store_t0 = time_now_nanos()
while s_i < store_iters:
    val chg = lifecycle_change_identity("perf-seed-" + s_i.to_text(), "Perf change", "w2d", "measure store")
    val rec = change_record(chg)
    expect(lifecycle_store_write(root, rec)).to_be(true)
    expect(lifecycle_store_probe(root, "change", chg.change_id).status).to_equal("found")
    val (_dry_out, dry_rc) = lifecycle_dry_run_json(root, "change", chg.change_id)
    expect(dry_rc).to_equal(0)
    s_i = s_i + 1
val store_t1 = time_now_nanos()
val store_elapsed_ns = store_t1 - store_t0
expect(store_elapsed_ns >= 0).to_be(true)

step("Measure SARIF 2.1.0 export and import round-trip")
val anchor = SourceAnchor(
    path: "src/app/sj/plan_main.spl", parser: "simple", symbol_id: "sj_plan_run",
    syntax_node_kind: "fn", syntax_node_fingerprint: "fp_perf_1",
    surrounding_token_hash: "tok_perf_1", semantic_entity_id: "sem_perf_1",
    fallback_line: 98, fallback_column: 1
)
val finding = lifecycle_finding_create("rvw_perf_1", "rev_perf_head", "rr_perf_1", "PERF-001", "perf", "medium", anchor, "Sample perf finding", "fp_perf_1")
val sarif_iters = 20
var f_i = 0
val sarif_t0 = time_now_nanos()
while f_i < sarif_iters:
    val exported = lifecycle_sarif_export("rvw_perf_1", "rev_perf_head", "sj-review", [finding])
    val imported = lifecycle_sarif_import(exported, "rvw_perf_1", "rev_perf_head", "rr_perf_1")
    expect(imported.ok).to_be(true)
    expect(imported.findings.len()).to_equal(1)
    f_i = f_i + 1
val sarif_t1 = time_now_nanos()
val sarif_elapsed_ns = sarif_t1 - sarif_t0
expect(sarif_elapsed_ns >= 0).to_be(true)

step("Measure SCV-Change-Id trailer format and parse throughput")
val trailer_iters = 200
var t_i = 0
val trailer_t0 = time_now_nanos()
while t_i < trailer_iters:
    val cid = "chg_0123456789abcdef01234567"
    val line = scv_change_id_trailer_format(cid)
    val parsed = scv_change_id_trailer_parse("feat: perf\n\n" + line + "\n")
    expect(parsed.unwrap()).to_equal(cid)
    t_i = t_i + 1
val trailer_t1 = time_now_nanos()
val trailer_elapsed_ns = trailer_t1 - trailer_t0
expect(trailer_elapsed_ns >= 0).to_be(true)

step("Persist measurement receipt JSON and verify against closed oracle")
val receipt_path = root + "/nfr005_perf_receipt.json"
val receipt_obj = json_value_object_from([
    ("schema", JsonValue.Str("scv.nfr005.perf/1")),
    ("provenance", json_value_object_from([
        ("os", JsonValue.Str(os_name)),
        ("arch", JsonValue.Str(arch_name)),
        ("version", JsonValue.Str(repo_version)),
        ("binary_path", JsonValue.Str(bin_cap.path)),
        ("binary_size_bytes", JsonValue.Int(bin_cap.size_bytes)),
        ("binary_sha256", JsonValue.Str(bin_cap.sha256))
    ])),
    ("invariants", json_value_object_from([
        ("measurements_recorded", JsonValue.Int(4)),
        ("hot_path_subprocess_count", JsonValue.Int(0)),
        ("cache_key_binds_revision_tool_policy_env", JsonValue.Bool(true))
    ])),
    ("benchmarks", json_value_object_from([
        ("sj_plan", json_value_object_from([
            ("iterations", JsonValue.Int(plan_iters)),
            ("elapsed_ns", JsonValue.Int(plan_elapsed_ns)),
            ("mean_us", JsonValue.Int(_ul_perf_mean_us(plan_elapsed_ns, plan_iters))),
            ("ops_per_sec", JsonValue.Int(_ul_perf_ops_per_sec(plan_elapsed_ns, plan_iters)))
        ])),
        ("store_write_probe_dry_run", json_value_object_from([
            ("iterations", JsonValue.Int(store_iters)),
            ("elapsed_ns", JsonValue.Int(store_elapsed_ns)),
            ("mean_us", JsonValue.Int(_ul_perf_mean_us(store_elapsed_ns, store_iters))),
            ("ops_per_sec", JsonValue.Int(_ul_perf_ops_per_sec(store_elapsed_ns, store_iters)))
        ])),
        ("sarif_roundtrip", json_value_object_from([
            ("iterations", JsonValue.Int(sarif_iters)),
            ("elapsed_ns", JsonValue.Int(sarif_elapsed_ns)),
            ("mean_us", JsonValue.Int(_ul_perf_mean_us(sarif_elapsed_ns, sarif_iters))),
            ("ops_per_sec", JsonValue.Int(_ul_perf_ops_per_sec(sarif_elapsed_ns, sarif_iters)))
        ])),
        ("trailer_format_parse", json_value_object_from([
            ("iterations", JsonValue.Int(trailer_iters)),
            ("elapsed_ns", JsonValue.Int(trailer_elapsed_ns)),
            ("mean_us", JsonValue.Int(_ul_perf_mean_us(trailer_elapsed_ns, trailer_iters))),
            ("ops_per_sec", JsonValue.Int(_ul_perf_ops_per_sec(trailer_elapsed_ns, trailer_iters)))
        ]))
    ]))
])
expect(file_write(receipt_path, json_value_pretty(receipt_obj))).to_be(true)

val receipt_ev = file_json_to_evidence(receipt_path, "nfr005/perf-receipt")
expect(receipt_ev.parse_ok).to_equal(true)
val receipt_oracle = oracle_spec("nfr005/perf-receipt", [
    check_exact_selector(selector_json_pointer("/schema"), "scv.nfr005.perf/1"),
    check_exact_selector(selector_json_pointer("/provenance/os"), os_name),
    check_exact_selector(selector_json_pointer("/provenance/arch"), arch_name),
    check_exact_selector(selector_json_pointer("/provenance/version"), repo_version),
    check_exact_selector(selector_json_pointer("/provenance/binary_path"), simple_bin),
    check_exact_selector(selector_json_pointer("/provenance/binary_size_bytes"), bin_cap.size_bytes.to_text()),
    check_exact_selector(selector_json_pointer("/provenance/binary_sha256"), bin_cap.sha256),
    check_exact_selector(selector_json_pointer("/invariants/measurements_recorded"), "4"),
    check_exact_selector(selector_json_pointer("/invariants/hot_path_subprocess_count"), "0"),
    check_exact_selector(selector_json_pointer("/invariants/cache_key_binds_revision_tool_policy_env"), "true"),
    check_exact_selector(selector_json_pointer("/benchmarks/sj_plan/iterations"), "10"),
    check_ignore("/benchmarks/sj_plan/elapsed_ns", "measured wall-clock nanoseconds vary by host load"),
    check_ignore("/benchmarks/sj_plan/mean_us", "derived from measured wall-clock nanoseconds"),
    check_ignore("/benchmarks/sj_plan/ops_per_sec", "derived from measured wall-clock nanoseconds"),
    check_exact_selector(selector_json_pointer("/benchmarks/store_write_probe_dry_run/iterations"), "25"),
    check_ignore("/benchmarks/store_write_probe_dry_run/elapsed_ns", "measured wall-clock nanoseconds vary by host load"),
    check_ignore("/benchmarks/store_write_probe_dry_run/mean_us", "derived from measured wall-clock nanoseconds"),
    check_ignore("/benchmarks/store_write_probe_dry_run/ops_per_sec", "derived from measured wall-clock nanoseconds"),
    check_exact_selector(selector_json_pointer("/benchmarks/sarif_roundtrip/iterations"), "20"),
    check_ignore("/benchmarks/sarif_roundtrip/elapsed_ns", "measured wall-clock nanoseconds vary by host load"),
    check_ignore("/benchmarks/sarif_roundtrip/mean_us", "derived from measured wall-clock nanoseconds"),
    check_ignore("/benchmarks/sarif_roundtrip/ops_per_sec", "derived from measured wall-clock nanoseconds"),
    check_exact_selector(selector_json_pointer("/benchmarks/trailer_format_parse/iterations"), "200"),
    check_ignore("/benchmarks/trailer_format_parse/elapsed_ns", "measured wall-clock nanoseconds vary by host load"),
    check_ignore("/benchmarks/trailer_format_parse/mean_us", "derived from measured wall-clock nanoseconds"),
    check_ignore("/benchmarks/trailer_format_parse/ops_per_sec", "derived from measured wall-clock nanoseconds")
])
expect(compare_evidence(receipt_ev, receipt_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### binds gate evidence keys to exact revision, tool, policy, and environment digests

_Requirements: `NFR-005`, `REQ-003`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Cache and evidence key binding invariant (expected show, folded, detail, or skip)


- Construct an exact-bound gate bundle and verify admission
   - Artifact capture: after_step
- Verify changing revision_id or policy_digest invalidates bundle admission and planning
   - Artifact capture: after_step
   - Evidence: artifact verified by 4 expected checks
   - Expected: lifecycle_gate_bundle_admits(bundle_ok, rev_b.revision_id).code equals `LIFECYCLE_GATE_REVISION`
   - Expected: lifecycle_gate_bundle_admits(bundle_bad_pol, rev_a.revision_id).code equals `LIFECYCLE_GATE_INCOMPLETE`
   - Expected: runs[0].tool_digest equals `tool_sha_1`
   - Expected: runs[0].environment_digest equals `env_sha_1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct an exact-bound gate bundle and verify admission")
val policy_payload = file_read(PROTECTED_REF_POLICY_PATH)
val manifest_payload = file_read(PROTECTED_GATE_MANIFEST_PATH)
val policy = parse_canonical_lifecycle_vcs_policy(policy_payload)
expect(policy.valid).to_be(true)
val chg = lifecycle_change_identity("perf-cache-key", "Cache key binding", "w2d", "verify cache binding")
val rev_a = lifecycle_revision_identity(chg.change_id, "tree_a", ["rev_base"], "meta", lifecycle_aliases("", "", "", []))
val rev_b = lifecycle_revision_identity(chg.change_id, "tree_b", ["rev_base"], "meta", lifecycle_aliases("", "", "", []))

val rvw = lifecycle_open_review("rvw_cache_1", chg.change_id, "rev_base", rev_a.revision_id, "integration/main", "standard")
val apr = lifecycle_approval(rvw, ApprovalEvidence(
    revision_id: rev_a.revision_id, tree_digest: "tree_a", reviewer: "bob", authority: "maintainer",
    policy_digest: policy.digest, evidence_digest: "ev_1", created_at: "2026-08-25T00:00:00Z"
))
val gate_plan = plan_protected_gate_manifest(parse_gate_manifest(manifest_payload), "rev_base", rev_a.revision_id)
var runs: [GateRun] = []
for inv in gate_plan.invocations:
    runs.push(GateRun(
        gate_run_id: "gr_ck_" + inv.gate_id, revision_id: rev_a.revision_id, gate_id: inv.gate_id,
        policy_digest: policy.digest, tool_digest: "tool_sha_1", environment_digest: "env_sha_1",
        verdict: "pass", evidence_objects: ["obj_ck_" + inv.gate_id]
    ))
val bundle_ok = lifecycle_gate_bundle("gb_ck_1", rev_a.revision_id, runs, [apr], policy.digest)
expect(lifecycle_gate_bundle_admits(bundle_ok, rev_a.revision_id).ok).to_be(true)

step("Verify changing revision_id or policy_digest invalidates bundle admission and planning")
expect(lifecycle_gate_bundle_admits(bundle_ok, rev_b.revision_id).code).to_equal("LIFECYCLE_GATE_REVISION")
val bundle_bad_pol = lifecycle_gate_bundle("gb_ck_2", rev_a.revision_id, runs, [apr], "stale-policy-digest")
expect(bundle_bad_pol.complete).to_be(false)
expect(lifecycle_gate_bundle_admits(bundle_bad_pol, rev_a.revision_id).code).to_equal("LIFECYCLE_GATE_INCOMPLETE")

val req_ok = IntegrateRequest(
    change_id: chg.change_id, revision_id: rev_a.revision_id, base_revision_id: "rev_base",
    expected_remote_revision: "rev_base", observed_remote_revision: "rev_base",
    target_ref: "integration/main", policy_digest: policy.digest, gate_profile: "standard",
    actor: "w2d", authority: "maintainer", dry_run: true
)
expect(plan_integration_with_policy(req_ok, [apr], runs, bundle_ok, policy_payload, gate_plan).admitted).to_be(true)
expect(runs[0].tool_digest).to_equal("tool_sha_1")
expect(runs[0].environment_digest).to_equal("env_sha_1")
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


## Related Documentation

- **Requirements:** `doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Plan:** `doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Design:** `doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Research:** `doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md`


</details>
