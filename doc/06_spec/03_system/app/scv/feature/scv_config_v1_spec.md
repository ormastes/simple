# SCV Native Configuration v1 Specification

> `scv_config_load_v1`, `scv_config_route_v1`, `scv_config_route_transition_v1`, and `scv_config_effective_v1` enforce bounded full-SDN configuration loading, semantic role routing without extension-derived shortcuts, and authority intersection under the previously accepted policy generation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Native Configuration v1 Specification

`scv_config_load_v1`, `scv_config_route_v1`, `scv_config_route_transition_v1`, and `scv_config_effective_v1` enforce bounded full-SDN configuration loading, semantic role routing without extension-derived shortcuts, and authority intersection under the previously accepted policy generation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_config_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_config_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv_config_load_v1`, `scv_config_route_v1`, `scv_config_route_transition_v1`,
and `scv_config_effective_v1` enforce bounded full-SDN configuration loading,
semantic role routing without extension-derived shortcuts, and authority
intersection under the previously accepted policy generation.

Schema validation (`ScvConfigV1.validated == true`) never grants publication
authority, never installs proposed routes automatically, and never falls back to
`scv_config_legacy_v1()` when native files are missing or symlinked.

## Examples

```simple
val config = scv_config_load_v1(root, sdn_strict_limits_v1()).unwrap()
val route = scv_config_route_v1(config, "data/nested/issues.sdn").unwrap()
val effective = scv_config_effective_v1(config, host, accepted, local, cli).unwrap()
```

- `scv_config_load_v1(root, limits)` rejects missing files, symlinked ancestors,
  duplicate keys, and unknown fields while preserving raw draft bytes on disk.
- `scv_config_route_transition_v1(accepted, old_path, new_path, domain)` refuses
  role downgrades using only the previously accepted route table.
- `scv_config_effective_v1(config, host, accepted, local, cli)` intersects
  Booleans, allowed algorithms, provider sets, and worker memory ceilings.

## Recovery and troubleshooting

- If `scv_config_load_v1` fails with `file_view_symlink_or_non_regular`, inspect
  `config/` and its parent path components for directory symlinks or junctions.
- If a replacement `config/scv.sdn` fails strict SDN validation, retain the
  submitted draft bytes for operator repair and keep using the last accepted
  immutable `ScvConfigV1` generation.
- If `scv_config_effective_v1` refuses a requested algorithm or capability,
  check that the accepted policy generation permits it rather than relying on
  local or CLI flags.

## Scenarios

### SCVN-C01 native SDN file-loader boundary

#### loads the exact nested configuration and named route table

- Create an isolated repository with native SDN configuration and route tables
   - Artifact capture: after_step
- Capture the raw configuration file from disk before loading
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: file_ev.parse_ok is true
   - Expected: file_cmp.status equals `EvidenceStatus.passed`
- Invoke the bounded configuration loader and semantic route resolver
   - Artifact capture: after_step
- Verify the resolved semantic role and byte-for-byte file preservation via closed oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: route_cmp.status equals `EvidenceStatus.passed`
   - Expected: file_read_regular_no_follow_bounded_bytes(cfg_path, 1048576).unwrap() equals `expected_bytes`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 56 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C01
# @req AT-C01
step("Create an isolated repository with native SDN configuration and route tables")
val root = setup_scv_config_file_fixture()
val cfg_path = root + "/config/scv.sdn"
val expected_bytes = scv_config_fixture_source_v1().bytes()
val expected_sha = sha256_u8_hex(expected_bytes)

step("Capture the raw configuration file from disk before loading")
val file_cap = capture_file(cfg_path)
val file_ev = file_capture_to_evidence(file_cap, "scv.config.file")
expect(file_ev.parse_ok).to_equal(true)
val file_oracle = oracle_spec(
    "scv.config.file",
    [
        check_exact("scv.config.file.path", cfg_path),
        check_exact("scv.config.file.exists", "true"),
        check_exact("scv.config.file.size_bytes", "{expected_bytes.len()}"),
        check_exact("scv.config.file.sha256", expected_sha)
    ]
)
val file_cmp = compare_evidence(file_ev, file_oracle)
expect(file_cmp.status).to_equal(EvidenceStatus.passed)

step("Invoke the bounded configuration loader and semantic route resolver")
val config = scv_config_load_v1(root, sdn_strict_limits_v1()).unwrap()
val route = scv_config_route_v1(config, "data/nested/issues.sdn").unwrap()
check_exact_subject(config)

step("Verify the resolved semantic role and byte-for-byte file preservation via closed oracle")
val route_raw = "ROUTE data/nested/issues.sdn SCV/1.0\r\n" +
    "Domain: {route.domain}\r\n" +
    "Profile: {route.profile}\r\n" +
    "Source-Sha256: {config.source_sha256}\r\n" +
    "\r\n" +
    "id={route.id}\r\n"
val trace = protocol_trace(
    "scv-config",
    "config-load-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "config-load-1", "load-1", route_raw, "scv.config.route/1")]
)
val route_ev = trace_to_evidence(trace, "scv.config.route/1")
val route_oracle = oracle_spec(
    "scv.config.route/1",
    [
        check_exact("response.start_line", "ROUTE data/nested/issues.sdn SCV/1.0"),
        check_exact("response.headers.domain", "database_data"),
        check_exact("response.headers.profile", "sdn_rows"),
        check_exact("response.headers.source-sha256", expected_sha),
        check_exact("response.body.lines", "id=db_records")
    ]
)
val route_cmp = compare_evidence(route_ev, route_oracle)
expect(route_cmp.status).to_equal(EvidenceStatus.passed)
expect(file_read_regular_no_follow_bounded_bytes(cfg_path, 1048576).unwrap()).to_equal(expected_bytes)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### fails missing required input without substituting a validated default

- Create an empty repository directory without configuration files
   - Artifact capture: after_step
- Verify the missing configuration file is absent on disk via closed file-capture oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
- Attempt to load the required native configuration and verify fail-closed refusal
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: scv_config_legacy_v1().validated is false
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C01
# @req AT-C02
step("Create an empty repository directory without configuration files")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-missing-config-v1-")
expect(root.len()).to_be_greater_than(0)

step("Verify the missing configuration file is absent on disk via closed file-capture oracle")
val missing_path = root + "/config/scv.sdn"
val cap = capture_file(missing_path)
val ev = file_capture_to_evidence(cap, "scv.config.missing")
val spec = oracle_spec(
    "scv.config.missing",
    [
        check_exact("scv.config.missing.path", missing_path),
        check_exact("scv.config.missing.exists", "false"),
        check_exact("scv.config.missing.size_bytes", "0"),
        check_exact("scv.config.missing.sha256", "")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)

step("Attempt to load the required native configuration and verify fail-closed refusal")
check_scv_load_rejected(root)
expect(scv_config_legacy_v1().validated).to_equal(false)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects an intermediate config-directory symlink

- Provision configuration bytes in a sibling directory and replace config/ with a symlink
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: dir_create(root + "/real", false) is true
   - Expected: file_write_bytes(root + "/real/scv.sdn", scv_config_fixture_source_v1().bytes()) is true
   - Expected: file_write_bytes(root + "/real/scv-routes.sdn", scv_config_fixture_routes_v1().bytes()) is true
   - Expected: dir_remove_all(root + "/config") is true
   - Expected: snapshot_symlink_create_nofollow_v1(root, root + "/config", "real", 2) is true
- Invoke scv_config_load_v1 and capture the symlink refusal error
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C01
# @req AT-C02
step("Provision configuration bytes in a sibling directory and replace config/ with a symlink")
val root = setup_scv_config_file_fixture()
expect(dir_create(root + "/real", false)).to_equal(true)
expect(file_write_bytes(root + "/real/scv.sdn", scv_config_fixture_source_v1().bytes())).to_equal(true)
expect(file_write_bytes(root + "/real/scv-routes.sdn", scv_config_fixture_routes_v1().bytes())).to_equal(true)
expect(dir_remove_all(root + "/config")).to_equal(true)
expect(snapshot_symlink_create_nofollow_v1(root, root + "/config", "real", 2)).to_equal(true)

step("Invoke scv_config_load_v1 and capture the symlink refusal error")
val result = scv_config_load_v1(root, sdn_strict_limits_v1())
val err_msg = match result:
    case Ok(_): "unexpected_ok"
    case Err(e): e
val trace = protocol_trace(
    "scv-config",
    "symlink-check",
    [protocol_frame(0, ProtocolDirection.server_to_client, "symlink-check", "sym-1",
        "SCV-CONFIG/1.0 403 FORBIDDEN\r\nReason: {err_msg}\r\n\r\nrejected\r\n", "scv.config.symlink/1")]
)
val ev = trace_to_evidence(trace, "scv.config.symlink/1")
val spec = oracle_spec(
    "scv.config.symlink/1",
    [
        check_exact("response.start_line", "SCV-CONFIG/1.0 403 FORBIDDEN"),
        check_exact("response.status", "403"),
        check_exact("response.headers.reason", "file_view_symlink_or_non_regular"),
        check_exact("response.body.lines", "rejected")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### retains the previous parsed generation when a replacement is invalid

- Load a valid configuration generation and then write an invalid replacement draft
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: file_write_bytes(cfg_path, invalid_bytes) is true
- Reject the invalid replacement while confirming draft bytes survive on disk
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
- Confirm the previously accepted configuration generation still routes accurately
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: scv_config_route_v1(accepted, "config/scv.sdn").unwrap().domain equals `configuration`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C01
# @req AT-C02
step("Load a valid configuration generation and then write an invalid replacement draft")
val root = setup_scv_config_file_fixture()
val accepted = scv_config_load_v1(root, sdn_strict_limits_v1()).unwrap()
val invalid = scv_config_fixture_source_v1().replace("routes_file", "route_file")
val invalid_bytes = invalid.bytes()
val cfg_path = root + "/config/scv.sdn"
expect(file_write_bytes(cfg_path, invalid_bytes)).to_equal(true)

step("Reject the invalid replacement while confirming draft bytes survive on disk")
check_scv_load_rejected(root)
val cap = capture_file(cfg_path)
val ev = file_capture_to_evidence(cap, "scv.config.draft")
val spec = oracle_spec(
    "scv.config.draft",
    [
        check_exact("scv.config.draft.path", cfg_path),
        check_exact("scv.config.draft.exists", "true"),
        check_exact("scv.config.draft.size_bytes", "{invalid_bytes.len()}"),
        check_exact("scv.config.draft.sha256", sha256_u8_hex(invalid_bytes))
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)

step("Confirm the previously accepted configuration generation still routes accurately")
expect(scv_config_route_v1(accepted, "config/scv.sdn").unwrap().domain).to_equal("configuration")
check_exact_subject(accepted)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

### SCVN-C02/C03 accepted routing and intersected constraints

#### uses the old accepted role while a proposed route attempts a downgrade

- Load the accepted configuration and build a proposed route table that weakens configuration_policy
   - Text capture: after_step
- Attempt a protected rename using the old accepted configuration and verify refusal
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: proposed.validated is true
   - Expected: scv_config_route_v1(proposed, "config/scv-policy.sdn").unwrap().domain equals `opaque`
   - Expected: scv_config_route_v1(accepted, "config/scv-policy.sdn").unwrap().domain equals `configuration_policy`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C02
# @req SCVN-C03
# @req AT-C03
# @req AT-C04
step("Load the accepted configuration and build a proposed route table that weakens configuration_policy")
val root = setup_scv_config_file_fixture()
val accepted = scv_config_load_v1(root, sdn_strict_limits_v1()).unwrap()
val proposed_routes = scv_config_fixture_routes_v1().replace("\"configuration_policy\"", "\"opaque\"")
val proposed = scv_config_attach_routes_v1(accepted, proposed_routes.bytes(), sdn_strict_limits_v1()).unwrap()

step("Attempt a protected rename using the old accepted configuration and verify refusal")
val transition = scv_config_route_transition_v1(accepted, "config/scv-policy.sdn", "assets/policy.sdn", "configuration_policy")
expect(proposed.validated).to_equal(true)
expect(scv_config_route_v1(proposed, "config/scv-policy.sdn").unwrap().domain).to_equal("opaque")
val issue = match transition:
    case Ok(_): "unexpected_ok"
    case Err(msg): msg
expect(issue).to_contain("role_transition_requires_old_policy")
expect(scv_config_route_v1(accepted, "config/scv-policy.sdn").unwrap().domain).to_equal("configuration_policy")
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### cannot override old capability denials with local or CLI preferences

- Compute effective constraints when local and CLI layers request denied capabilities and larger memory
   - Text capture: after_step
- Verify the intersected effective policy via closed typed-evidence oracle
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: cmp.status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C03
# @req AT-C04
step("Compute effective constraints when local and CLI layers request denied capabilities and larger memory")
val root = setup_scv_config_file_fixture()
val config = scv_config_load_v1(root, sdn_strict_limits_v1()).unwrap()
val host = scv_config_fixture_constraints_v1("host-1")
var old_policy = scv_config_fixture_constraints_v1("accepted-1")
old_policy.max_worker_memory_bytes = 8192
var request = scv_config_fixture_constraints_v1("request-1")
request.network = true
request.executable_providers = true
request.llm_proposals = true
request.provider_ids = ["builtin_simple", "unapproved"]

val effective = scv_config_effective_v1(config, host, old_policy, request, request).unwrap()

step("Verify the intersected effective policy via closed typed-evidence oracle")
val raw = "EFFECTIVE SCV/1.0\r\n" +
    "Policy-Generation: {effective.policy_generation}\r\n" +
    "Canonical-Sha256: {effective.canonical_sha256}\r\n" +
    "Network: {effective.network}\r\n" +
    "Executable-Providers: {effective.executable_providers}\r\n" +
    "Llm-Proposals: {effective.llm_proposals}\r\n" +
    "Max-Worker-Memory-Bytes: {effective.max_worker_memory_bytes}\r\n" +
    "\r\n" +
    "{effective.provider_ids.join(\",\")}\r\n"
val trace = protocol_trace(
    "scv-effective",
    "eff-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "eff-1", "eff-1", raw, "scv.config.effective/1")]
)
val ev = trace_to_evidence(trace, "scv.config.effective/1")
val spec = oracle_spec(
    "scv.config.effective/1",
    [
        check_exact("response.start_line", "EFFECTIVE SCV/1.0"),
        check_exact("response.headers.policy-generation", "accepted-1"),
        check_full_pattern("response.headers.canonical-sha256", "hex:64"),
        check_exact("response.headers.network", "false"),
        check_exact("response.headers.executable-providers", "false"),
        check_exact("response.headers.llm-proposals", "false"),
        check_exact("response.headers.max-worker-memory-bytes", "8192"),
        check_exact("response.body.lines", "builtin_simple")
    ]
)
val cmp = compare_evidence(ev, spec)
expect(cmp.status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_config_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
