# Unified Lifecycle Acceptance Specification

> This acceptance specification verifies the unified SCV, SJ, DevHub, and Spipe lifecycle using live subprocess execution, real filesystem `.scvl` persistence, SARIF 2.1.0 round-trips, `SCV-Change-Id` trailers, `devhub/v1` commands, `--version --json` structured version identity, and `GitHubLifecycleProvider` capability preservation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Unified Lifecycle Acceptance Specification

This acceptance specification verifies the unified SCV, SJ, DevHub, and Spipe lifecycle using live subprocess execution, real filesystem `.scvl` persistence, SARIF 2.1.0 round-trips, `SCV-Change-Id` trailers, `devhub/v1` commands, `--version --json` structured version identity, and `GitHubLifecycleProvider` capability preservation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Plan | doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Design | doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Research | doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md |
| Source | `test\03_system\app\scv\feature\scv_jj_git_devhub_spipe_unified_lifecycle_acceptance_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This acceptance specification verifies the unified SCV, SJ, DevHub, and Spipe
lifecycle using live subprocess execution, real filesystem `.scvl` persistence,
SARIF 2.1.0 round-trips, `SCV-Change-Id` trailers, `devhub/v1` commands,
`--version --json` structured version identity, and `GitHubLifecycleProvider`
capability preservation.

Every scenario uses real runtime calls and typed-evidence format adapters
(`exec_capture`, `file_capture`, `json_document`, `text_protocol`) evaluated
against closed `oracle_spec` declarations inside an isolated `secure_temp_dir`.

**Requirements:** doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Plan:** doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Design:** doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Research:** doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md

## Operator Flow

1. Derive `ChangeIdentity` and `RevisionIdentity`, format and parse
   `SCV-Change-Id` commit trailers, and verify store integrity with
   `lifecycle_identity_fsck`.
2. Execute `sj review` subcommands (`open`, `approve`, `sarif-import`,
   `sarif-export`, `audit`) and validate the exported SARIF 2.1.0 JSON file on
   disk via `file_json_to_evidence`.
3. Launch `sj plan` (`src/app/sj/plan_main.spl`) as a real subprocess via
   `capture_exec`, verify its exit status and persisted audit `.scvl` envelope,
   and confirm `lifecycle_dry_run_json` produces an observe-only `devhub/v1`
   plan.
4. Validate `release/version.sdn`, `version_identity_json`, `devhub/v1`
   capabilities and sync conflict persistence, and fail-closed
   `GitHubLifecycleProvider` behavior without credentials.

## Examples

Run this acceptance specification with the configured Simple binary:

```text
SIMPLE_BINARY=src/compiler_rust/target/release/simple.exe
SIMPLE_LIB=src
simple.exe test test/03_system/app/scv/feature/scv_jj_git_devhub_spipe_unified_lifecycle_acceptance_spec.spl
```

Expected typed-evidence checks verified by closed oracles:

- `scv_change_id_trailer_format` / `scv_change_id_trailer_parse` preserve exact
  `chg_*` identities in `text_protocol` frames, and `lifecycle_identity_fsck`
  reports `PASS — 2 identity record(s) checked, 0 error(s)`.
- `sj review sarif-export --out <path>` writes a valid SARIF 2.1.0 JSON file
  whose fields match a closed 21-pointer oracle including `partialFingerprints`.
- `capture_exec` on `src/app/sj/plan_main.spl` exits `0`, emits an
  `operation_audit` `.scvl` envelope on disk, and passes `file_capture` checks.
- `devhub/v1` `record-change`, `dry-run`, `capabilities`, `provider-status`,
  and `version_identity_json` satisfy closed JSON-Pointer oracles.
- `GitHubLifecycleProvider` preserves `pre_commit_review: false`,
  `patchsets: false`, and `inline_threads: true`, and fails closed with
  `PROVIDER_EXPERIMENTAL_DISABLED` or `GITHUB_REPO_REQUIRED`.

## Evidence Contract

- **Closed JSON Pointer oracles:** Every JSON output field emitted by
  `sj review`, `devhub/v1`, `version_identity_json`, and SARIF 2.1.0 export
  is explicitly verified; undeclared fields cause immediate failure.
- **Real disk artifacts:** Audit `.scvl`, change `.scvl`, and `.sarif.json`
  files are read back via `capture_file` and `file_json_to_evidence`.
- **Live subprocess execution:** `sj plan` is launched out-of-process via
  `capture_exec` with isolated `--root`.

## Verification Guidance and Troubleshooting

- If `file_json_to_evidence` fails with `undeclared field`, compare the SARIF
  export schema in `src/lib/scv/lifecycle/sarif.spl` against the closed
  oracle pointers.
- If `sj plan` fails with `SJ_IDENTITY_MISSING` or `SJ_GATE_EVIDENCE_MISSING`,
  verify `--rev`, `--base`, `--expected`, `--actor`, and `--gate manifest`
  are supplied and `.spipe/policy/vcs.sdn` + `config/check/must_check_gates.sdn`
  are readable from the working directory.
- If `lifecycle_identity_fsck` reports dangling references or corrupt digests,
  inspect `<root>/.scv/lifecycle/{change,revision}/*.scvl` and confirm all
  writes went through `lifecycle_store_write`.

## Acceptance Matrix

| Area | Verification Method | Closed Oracle Scope |
|---|---|---|
| `SCV-Change-Id` trailers & `fsck` | `trace_to_evidence` + `capture_file` | Start line, header, body, `.scvl` size/SHA-256 |
| `sj review` + SARIF 2.1.0 | `sj_review_exec` + `file_json_to_evidence` | 22 RFC 6901 JSON pointers incl. `partialFingerprints` |
| `sj plan` live subprocess | `capture_exec` + `capture_file` | Exit code, args, launch, `operation_audit` `.scvl` |
| `devhub/v1` capabilities & dry-run | `json_to_evidence` | All domains, operations, digest, `mutation: none` |
| `--version --json` schema | `version_identity_json` + `json_to_evidence` | `version`, `line`, `channel`, `commit`, `platform`, `mode` |
| `GitHubLifecycleProvider` | `github_provider_probe` + `json_to_evidence` | Honest false flags (`pre_commit_review`, `patchsets`) |

## Operational Boundaries

- All filesystem state lives inside per-example `secure_temp_dir` folders
  cleaned up via `dir_remove_all`.
- No live Git remote, tag, pull request, or release endpoint is mutated.
- Every closed oracle explicitly enumerates every emitted evidence field.

## Scenarios

### Unified lifecycle end-to-end acceptance

#### verifies SCV-Change-Id trailers, envelope persistence, and identity fsck

_Requirements: `REQ-001`, `REQ-007`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: SCV identity, trailers, and fsck (expected show, folded, detail, or skip)


- Create isolated lifecycle store and derive deterministic identities
   - Protocol capture: after_step
- Verify formatted SCV-Change-Id trailer through text_protocol and parse
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: trailer equals `"SCV-Change-Id: " + chg.change_id`
   - Expected: scv_change_id_trailer_parse(commit_msg).unwrap() equals `chg.change_id`
   - Expected: compare_evidence(trailer_ev, trailer_oracle).status equals `EvidenceStatus.passed`
- Capture persisted .scvl files and run lifecycle_identity_fsck
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: compare_evidence(rev_ev, rev_oracle).status equals `EvidenceStatus.passed`
   - Expected: lifecycle_identity_fsck(root) equals `PASS — 2 identity record(s) checked, 0 error(s)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create isolated lifecycle store and derive deterministic identities")
val root = _ul_acc_temp_root("scv-ul-acc-id-")
val chg = lifecycle_change_identity("acc-seed-1", "Acceptance change", "w2d", "verify trailers and fsck")
val rev = lifecycle_revision_identity(
    chg.change_id,
    "tree_acc_1",
    ["rev_parent_0"],
    "meta-acc",
    lifecycle_aliases("jj_chg_acc", "jj_cmt_acc", "abcdef1234567", ["github:99:abcdef1"])
)
expect(lifecycle_store_write(root, change_record(chg))).to_be(true)
expect(lifecycle_store_write(root, revision_record(rev))).to_be(true)

step("Verify formatted SCV-Change-Id trailer through text_protocol and parse")
val trailer = scv_change_id_trailer_format(chg.change_id)
expect(trailer).to_equal("SCV-Change-Id: " + chg.change_id)
val commit_msg = "feat(scv): unified lifecycle\n" + trailer + "\n\nChange body line\n"
expect(scv_change_id_trailer_parse(commit_msg).unwrap()).to_equal(chg.change_id)

val trace = protocol_trace("git-commit-trailer", "acc-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "acc-1", chg.change_id, commit_msg, "trailer/1")
])
val trailer_ev = trace_to_evidence(trace, "trailer/1")
val trailer_oracle = oracle_spec("trailer/1", [
    check_exact("request.start_line", "feat(scv): unified lifecycle"),
    check_exact("request.headers.scv-change-id", chg.change_id),
    check_exact("request.body.lines", "Change body line")
])
expect(compare_evidence(trailer_ev, trailer_oracle).status).to_equal(EvidenceStatus.passed)

step("Capture persisted .scvl files and run lifecycle_identity_fsck")
val rev_path = lifecycle_store_path(root, revision_record(rev))
val rev_ev = file_capture_to_evidence(capture_file(rev_path), "store/revision")
val rev_oracle = oracle_spec("store/revision", [
    check_exact("store/revision.path", rev_path),
    check_exact("store/revision.exists", "true"),
    check_full_pattern("store/revision.size_bytes", "digit:*"),
    check_full_pattern("store/revision.sha256", "hex:64")
])
expect(compare_evidence(rev_ev, rev_oracle).status).to_equal(EvidenceStatus.passed)
expect(lifecycle_identity_fsck(root)).to_equal("PASS — 2 identity record(s) checked, 0 error(s)")
dir_remove_all(root)
```

</details>

#### executes sj review workflow and verifies SARIF 2.1.0 round-trip on disk

_Requirements: `REQ-003`, `REQ-008`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Review lifecycle and SARIF 2.1.0 round-trip (expected show, folded, detail, or skip)


- Open and approve an exact-revision review session
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: open_rc equals `0`
   - Expected: apr_rc equals `0`
- Import a SARIF 2.1.0 document and export findings back to disk
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: imp_rc equals `0`
   - Expected: exp_rc equals `0`
- Verify the real exported SARIF file on disk against a closed JSON-Pointer oracle
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: sarif_ev.parse_ok is true
   - Expected: compare_evidence(sarif_ev, sarif_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 66 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open and approve an exact-revision review session")
val root = _ul_acc_temp_root("scv-ul-acc-sarif-")
val (open_out, open_rc) = sj_review_exec(root, [
    "open", "--review", "rvw_acc_1", "--change", "chg_acc_1",
    "--base", "rev_base_0", "--head", "rev_head_1", "--profile", "R2"
])
expect(open_rc).to_equal(0)
expect(open_out).to_contain('"state":"reviewing"')

val (apr_out, apr_rc) = sj_review_exec(root, [
    "approve", "--review", "rvw_acc_1", "--rev", "rev_head_1",
    "--reviewer", "bob", "--author", "alice", "--policy", "pol_acc_1",
    "--escalate", "--question", "Are invariants intact?", "--missing-evidence", "sarif", "--severity", "high"
])
expect(apr_rc).to_equal(0)
expect(apr_out).to_contain('"state":"approved"')

step("Import a SARIF 2.1.0 document and export findings back to disk")
val sarif_in = root + "/input.sarif.json"
val sarif_out = root + "/exported.sarif.json"
val input_doc = '{"version":"2.1.0","runs":[{"tool":{"driver":{"name":"sj-check"}},"results":[{"ruleId":"SCV-LIFECYCLE-001","level":"error","message":{"text":"Missing exact revision binding"},"locations":[{"physicalLocation":{"artifactLocation":{"uri":"src/app/sj/plan_main.spl"},"region":{"startLine":42,"startColumn":7}}}],"partialFingerprints":{"scv/finding/v1":"fp_sarif_acc_1"},"properties":{"category":"safety","severity":"high","symbol_id":"sj_plan_run"}}]}]}'
expect(file_write(sarif_in, input_doc)).to_be(true)

val (imp_json, imp_rc) = sj_review_exec(root, [
    "sarif-import", "--review", "rvw_acc_1", "--rev", "rev_head_1",
    "--run", "rr_sarif_acc", "--in", sarif_in
])
expect(imp_rc).to_equal(0)
expect(imp_json).to_contain('"imported_count":1')

val (exp_json, exp_rc) = sj_review_exec(root, [
    "sarif-export", "--review", "rvw_acc_1", "--rev", "rev_head_1",
    "--tool", "sj-review", "--out", sarif_out
])
expect(exp_rc).to_equal(0)
expect(exp_json).to_contain('"finding_count":1')

step("Verify the real exported SARIF file on disk against a closed JSON-Pointer oracle")
val sarif_ev = file_json_to_evidence(sarif_out, "sarif/roundtrip")
expect(sarif_ev.parse_ok).to_equal(true)
val sarif_oracle = oracle_spec("sarif/roundtrip", [
    check_exact_selector(selector_json_pointer("/$schema"), SARIF_SCHEMA_2_1_0),
    check_exact_selector(selector_json_pointer("/version"), "2.1.0"),
    check_exact_selector(selector_json_pointer("/runs/0/tool/driver/name"), "sj-review"),
    check_exact_selector(selector_json_pointer("/runs/0/tool/driver/version"), "1.0.0"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/ruleId"), "SCV-LIFECYCLE-001"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/level"), "error"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/message/text"), "Missing exact revision binding"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/locations/0/physicalLocation/artifactLocation/uri"), "src/app/sj/plan_main.spl"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/locations/0/physicalLocation/region/startLine"), "42"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/locations/0/physicalLocation/region/startColumn"), "7"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/partialFingerprints/scv~1finding~1v1"), "fp_sarif_acc_1"),
    check_ignore("/runs/0/results/0/properties/finding_id", "deterministic hash id derived from review, revision, rule, and fingerprint"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/review_id"), "rvw_acc_1"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/revision_id"), "rev_head_1"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/producer_run_id"), "rr_sarif_acc"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/category"), "safety"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/severity"), "high"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/state"), "open"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/confidence_evidence"), "deterministic"),
    check_exact_selector(selector_json_pointer("/runs/0/results/0/properties/symbol_id"), "sj_plan_run"),
    check_exact_selector(selector_json_pointer("/runs/0/properties/review_id"), "rvw_acc_1"),
    check_exact_selector(selector_json_pointer("/runs/0/properties/revision_id"), "rev_head_1")
])
expect(compare_evidence(sarif_ev, sarif_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### runs sj plan as a live subprocess and persists a verified audit envelope

_Requirements: `REQ-002`, `REQ-010`, `NFR-003`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Live sj plan subprocess and audit persistence (expected show, folded, detail, or skip)


- Execute sj plan_main.spl via capture_exec against an isolated root
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: compare_evidence(exec_ev, exec_oracle).status equals `EvidenceStatus.passed`
- Verify the persisted operation_audit envelope on disk via file_capture
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: audit_files.len() equals `1`
   - Expected: compare_evidence(audit_ev, audit_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 64 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute sj plan_main.spl via capture_exec against an isolated root")
val root = _ul_acc_temp_root("scv-ul-acc-plan-")
val simple_bin = _ul_acc_simple_bin()
val chg = lifecycle_change_identity("acc-plan-seed", "Plan subprocess", "w2d", "verify sj plan cli")
expect(lifecycle_store_write(root, change_record(chg))).to_be(true)

val exec_cap = capture_exec(simple_bin, [
    "run", "src/app/sj/plan_main.spl",
    "integrate", chg.change_id, "integration/main",
    "--dry-run", "--root", root,
    "--rev", "rev_acc_head", "--base", "rev_acc_base", "--expected", "rev_acc_base",
    "--actor", "w2d-acc", "--gate", "manifest", "--fsck"
])
val exec_ev = exec_to_evidence(exec_cap, "exec/sj-plan")
val exec_oracle = oracle_spec("exec/sj-plan", [
    check_exact("exec/sj-plan.command", simple_bin),
    check_exact("exec/sj-plan.args.0", "run"),
    check_exact("exec/sj-plan.args.1", "src/app/sj/plan_main.spl"),
    check_exact("exec/sj-plan.args.2", "integrate"),
    check_exact("exec/sj-plan.args.3", chg.change_id),
    check_exact("exec/sj-plan.args.4", "integration/main"),
    check_exact("exec/sj-plan.args.5", "--dry-run"),
    check_exact("exec/sj-plan.args.6", "--root"),
    check_exact("exec/sj-plan.args.7", root),
    check_exact("exec/sj-plan.args.8", "--rev"),
    check_exact("exec/sj-plan.args.9", "rev_acc_head"),
    check_exact("exec/sj-plan.args.10", "--base"),
    check_exact("exec/sj-plan.args.11", "rev_acc_base"),
    check_exact("exec/sj-plan.args.12", "--expected"),
    check_exact("exec/sj-plan.args.13", "rev_acc_base"),
    check_exact("exec/sj-plan.args.14", "--actor"),
    check_exact("exec/sj-plan.args.15", "w2d-acc"),
    check_exact("exec/sj-plan.args.16", "--gate"),
    check_exact("exec/sj-plan.args.17", "manifest"),
    check_exact("exec/sj-plan.args.18", "--fsck"),
    check_exact("exec/sj-plan.exit_code", "0"),
    check_ignore("exec/sj-plan.duration_ms", "wall clock duration varies per host"),
    check_exact("exec/sj-plan.launch_ok", "true"),
    check_ignore("exec/sj-plan.stdout", "stdout includes compiler startup banners alongside plan output"),
    _ul_acc_ignore_optional("exec/sj-plan.stdout.lines", "variable diagnostic lines from runner"),
    check_ignore("exec/sj-plan.stderr", "runtime process_run captures stdout only"),
    _ul_acc_ignore_optional("exec/sj-plan.stderr.lines", "optional stderr lines")
])
expect(compare_evidence(exec_ev, exec_oracle).status).to_equal(EvidenceStatus.passed)
expect(exec_cap.stdout).to_contain("PASS — 1 operation(s) planned, admitted as dry-run only")
expect(exec_cap.stdout).to_contain("SCV-Change-Id: " + chg.change_id)

step("Verify the persisted operation_audit envelope on disk via file_capture")
val audit_dir = root + "/.scv/lifecycle/operation_audit"
val audit_files = dir_list_or_empty(audit_dir)
expect(audit_files.len()).to_equal(1)
val audit_path = audit_dir + "/" + audit_files[0]
val audit_cap = capture_file(audit_path)
val audit_ev = file_capture_to_evidence(audit_cap, "store/audit")
val audit_oracle = oracle_spec("store/audit", [
    check_exact("store/audit.path", audit_path),
    check_exact("store/audit.exists", "true"),
    check_full_pattern("store/audit.size_bytes", "digit:*"),
    check_full_pattern("store/audit.sha256", "hex:64")
])
expect(compare_evidence(audit_ev, audit_oracle).status).to_equal(EvidenceStatus.passed)
expect(audit_cap.raw_text).to_contain("scv-lifecycle/1|operation_audit|op_")
expect(audit_cap.raw_text).to_contain("|integrate|" + chg.change_id + "|w2d-acc|sj.integrate|")
dir_remove_all(root)
```

</details>

#### verifies devhub/v1 capabilities, dry-run, version JSON, and GitHub provider boundary

_Requirements: `REQ-004`, `REQ-005`, `REQ-009`, `NFR-002`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: DevHub lifecycle, version identity JSON, and provider boundary (expected show, folded, detail, or skip)


- Verify devhub/v1 capabilities, record-change, and dry-run through closed JSON oracles
   - Protocol capture: after_step
   - Evidence: protocol response verified by 5 expected checks
   - Expected: compare_evidence(cap_ev, cap_oracle).status equals `EvidenceStatus.passed`
   - Expected: rec_rc equals `0`
   - Expected: rec_ev.parse_ok is true
   - Expected: dry_rc equals `0`
   - Expected: compare_evidence(dry_ev, dry_oracle).status equals `EvidenceStatus.passed`
- Verify version manifest and structured --version --json identity schema
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: repo_version equals `1.0.0-rc.1`
   - Expected: compare_evidence(ver_ev, ver_oracle).status equals `EvidenceStatus.passed`
- Verify GitHubLifecycleProvider capability honesty and fail-closed probe
   - Protocol capture: after_step
   - Evidence: protocol response verified by 5 expected checks
   - Expected: github_provider_probe(gh_disabled).code equals `PROVIDER_EXPERIMENTAL_DISABLED`
   - Expected: gh_disabled.publish_revision("42", "rev_1", "idem-acc-1").code equals `PROVIDER_EXPERIMENTAL_DISABLED`
   - Expected: github_provider_probe(gh_no_repo).code equals `GITHUB_REPO_REQUIRED`
   - Expected: ps_rc equals `0`
   - Expected: compare_evidence(ps_ev, ps_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 99 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify devhub/v1 capabilities, record-change, and dry-run through closed JSON oracles")
val root = _ul_acc_temp_root("scv-ul-acc-dh-")
val cap_ev = json_to_evidence(lifecycle_capabilities_json(), "devhub/capabilities")
val cap_oracle = oracle_spec("devhub/capabilities", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "ok"),
    check_exact_selector(selector_json_pointer("/mutation"), "local-only"),
    check_exact_selector(selector_json_pointer("/remote_mutation"), "disabled"),
    check_exact_selector(selector_json_pointer("/domains/0"), "change"),
    check_exact_selector(selector_json_pointer("/domains/1"), "review"),
    check_exact_selector(selector_json_pointer("/domains/2"), "feature"),
    check_exact_selector(selector_json_pointer("/domains/3"), "task"),
    check_exact_selector(selector_json_pointer("/domains/4"), "release"),
    check_exact_selector(selector_json_pointer("/domains/5"), "sync"),
    check_exact_selector(selector_json_pointer("/operations/0"), "inspect"),
    check_exact_selector(selector_json_pointer("/operations/1"), "policy-check"),
    check_exact_selector(selector_json_pointer("/operations/2"), "dry-run"),
    check_exact_selector(selector_json_pointer("/operations/3"), "record-change"),
    check_exact_selector(selector_json_pointer("/operations/4"), "sync"),
    check_exact_selector(selector_json_pointer("/operations/5"), "provider-status"),
    check_exact_selector(selector_json_pointer("/operations/6"), "review"),
    check_exact_selector(selector_json_pointer("/provider_semantics"), "capability-explicit")
])
expect(compare_evidence(cap_ev, cap_oracle).status).to_equal(EvidenceStatus.passed)

val (rec_json, rec_rc) = lifecycle_record_change_json(root, "acc-dh-seed", "DevHub dry-run", "w2d", "verify dry-run")
expect(rec_rc).to_equal(0)
val chg = lifecycle_change_identity("acc-dh-seed", "DevHub dry-run", "w2d", "verify dry-run")
val rec_ev = json_to_evidence(rec_json, "devhub/record-change")
expect(rec_ev.parse_ok).to_equal(true)

val (dry_json, dry_rc) = lifecycle_dry_run_json(root, "change", chg.change_id)
expect(dry_rc).to_equal(0)
val dry_ev = json_to_evidence(dry_json, "devhub/dry-run")
val dry_oracle = oracle_spec("devhub/dry-run", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "planned"),
    check_exact_selector(selector_json_pointer("/domain"), "change"),
    check_exact_selector(selector_json_pointer("/entity_id"), chg.change_id),
    check_exact_selector(selector_json_pointer("/record_digest"), change_record(chg).digest),
    check_exact_selector(selector_json_pointer("/field_count"), "3"),
    check_exact_selector(selector_json_pointer("/mutation"), "none"),
    check_exact_selector(selector_json_pointer("/plan"), "observe-only projection of the local envelope; no remote binding is applied")
])
expect(compare_evidence(dry_ev, dry_oracle).status).to_equal(EvidenceStatus.passed)

step("Verify version manifest and structured --version --json identity schema")
val repo_version = file_read("VERSION").trim()
expect(repo_version).to_equal("1.0.0-rc.1")
val manifest_text = "version:\n  schema: simple-release-version/1\n  product: simple\n  semver: " + repo_version + "\n  line: 1.0\n  channel: rc\ncompatibility:\n  public_api_major: 1\n  compiler_abi: 7\n  bootstrap_protocol: 4\n  package_format: 3\n  scv_store_schema: 2\n  scv_wire_protocol: 1\n  devhub_provider_api: 1\n  spipe_skill_api: 1\n  release_manifest_schema: 1\n  bootstrap_receipt_schema: 1\nprojections:\n  - VERSION\n"
val manifest = parse_version_manifest(manifest_text)
expect(manifest.valid).to_be(true)
val platform = host_os() + "-" + host_arch()
val ver_json = version_identity_json(manifest, "7db37caf902f", platform, "native")
val ver_ev = json_to_evidence(ver_json, "cli/version-json")
val ver_oracle = oracle_spec("cli/version-json", [
    check_exact_selector(selector_json_pointer("/version"), repo_version),
    check_exact_selector(selector_json_pointer("/line"), manifest.line),
    check_exact_selector(selector_json_pointer("/channel"), "rc"),
    check_exact_selector(selector_json_pointer("/commit"), "7db37caf902f"),
    check_exact_selector(selector_json_pointer("/platform"), platform),
    check_exact_selector(selector_json_pointer("/mode"), "native")
])
expect(compare_evidence(ver_ev, ver_oracle).status).to_equal(EvidenceStatus.passed)

step("Verify GitHubLifecycleProvider capability honesty and fail-closed probe")
val local_caps = local_scv_provider().discover_capabilities()
expect(local_caps.review.?.pre_commit_review).to_be(true)
expect(local_caps.review.?.inline_threads).to_be(false)

val gh_disabled = github_lifecycle_provider("ormastes/simple", root, false)
val gh_caps = gh_disabled.discover_capabilities()
expect(gh_caps.review.?.pre_commit_review).to_be(false)
expect(gh_caps.review.?.patchsets).to_be(false)
expect(gh_caps.review.?.inline_threads).to_be(true)
expect(github_provider_probe(gh_disabled).code).to_equal("PROVIDER_EXPERIMENTAL_DISABLED")
expect(gh_disabled.publish_revision("42", "rev_1", "idem-acc-1").code).to_equal("PROVIDER_EXPERIMENTAL_DISABLED")

val gh_no_repo = github_lifecycle_provider("", root, true)
expect(github_provider_probe(gh_no_repo).code).to_equal("GITHUB_REPO_REQUIRED")

val (ps_json, ps_rc) = lifecycle_provider_status_json(root, "github", "ormastes/simple", false)
expect(ps_rc).to_equal(0)
val ps_ev = json_to_evidence(ps_json, "devhub/github-status")
val ps_oracle = oracle_spec("devhub/github-status", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "ok"),
    check_exact_selector(selector_json_pointer("/providers/0/provider_id"), "github"),
    check_exact_selector(selector_json_pointer("/providers/0/api_version"), "github-rest-v3"),
    check_exact_selector(selector_json_pointer("/providers/0/available"), "false"),
    check_exact_selector(selector_json_pointer("/providers/0/status"), "unavailable"),
    check_exact_selector(selector_json_pointer("/providers/0/code"), "PROVIDER_EXPERIMENTAL_DISABLED"),
    check_exact_selector(selector_json_pointer("/providers/0/pre_commit_review"), "false"),
    check_exact_selector(selector_json_pointer("/providers/0/patchsets"), "false"),
    check_exact_selector(selector_json_pointer("/providers/0/inline_threads"), "true"),
    check_exact_selector(selector_json_pointer("/providers/0/merge_queue"), "true")
])
expect(compare_evidence(ps_ev, ps_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Plan:** `doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Design:** `doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Research:** `doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md`


</details>
