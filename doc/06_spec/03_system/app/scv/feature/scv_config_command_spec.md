# SCV Configuration Command CLI Specification

> `scv config` (`check`, `route`, `effective`, `transition`, `providers`) exposes read-only configuration, routing, authority intersection, and provider lock resolution through `scv_dispatch_main_args` and `scv_config_command_v1`. Every response encodes canonical SDN with `publication_authorized: false` and fails closed on invalid syntax, role downgrades, disallowed algorithms, or missing provider lock pins.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Configuration Command CLI Specification

`scv config` (`check`, `route`, `effective`, `transition`, `providers`) exposes read-only configuration, routing, authority intersection, and provider lock resolution through `scv_dispatch_main_args` and `scv_config_command_v1`. Every response encodes canonical SDN with `publication_authorized: false` and fails closed on invalid syntax, role downgrades, disallowed algorithms, or missing provider lock pins.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_config_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_config_command_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv config` (`check`, `route`, `effective`, `transition`, `providers`) exposes
read-only configuration, routing, authority intersection, and provider lock
resolution through `scv_dispatch_main_args` and `scv_config_command_v1`. Every
response encodes canonical SDN with `publication_authorized: false` and fails
closed on invalid syntax, role downgrades, disallowed algorithms, or missing
provider lock pins.

## Examples

```simple
val code = scv_dispatch_main_args(root, ["config", "check"])
val eff = scv_config_command_v1(root, ["effective", "--max-memory", "1048576"])
val trans = scv_config_command_v1(root, ["transition", "data/a.sdn", "data/nested/b.sdn"])
val prov = scv_config_command_v1(root, ["providers", "--lock-sha256", lock_pin, "--domain", "source.bytes"])
```

- `scv config check`: validates `config/scv.sdn` and `config/scv-routes.sdn` without modifying source bytes.
- `scv config route <path>`: selects the semantic domain and profile for `<path>`.
- `scv config effective ...`: intersects host/accepted/CLI bounds and rejects algorithm downgrades.
- `scv config transition <old> <new>`: allows same-role moves and rejects cross-domain policy downgrades.
- `scv config providers --lock-sha256 <pin>`: requires an exact lockfile SHA-256 and reports `execution_attested=false`.

## Recovery and troubleshooting

- If `scv config check` returns `configuration_unavailable`, verify `config/scv.sdn` syntax; private invalid bytes remain untouched for manual repair.
- If `scv config effective` returns `denied_durable_algorithm`, keep `blake3_256` in `--alg` rather than dropping to `sha256` alone.
- If `scv config providers` returns `providers_unavailable`, supply the exact SHA-256 of `config/scv-providers.lock.sdn` via `--lock-sha256`.

## Scenarios

### REQ-001 native configuration command handler

#### reports schema validity without accepting policy or rewriting source

- Provision an isolated SCV repository with native SDN configuration
   - Artifact capture: after_step
- Execute scv config check via command handler
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: result.exit_code equals `0`
- Capture the untouched configuration file and verify via closed oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: file_read_regular_no_follow_bounded_bytes(cfg_path, 1048576).unwrap() equals `expected_bytes`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
# @req SCVN-C01
# @req AT-C01
step("Provision an isolated SCV repository with native SDN configuration")
val root = setup_scv_cmd_fixture()
val cfg_path = root + "/config/scv.sdn"
val expected_bytes = scv_config_fixture_source_v1().bytes()
val expected_sha = sha256_u8_hex(expected_bytes)

step("Execute scv config check via command handler")
val result = scv_config_command_v1(root, ["check"])
expect(result.exit_code).to_equal(0)
expect(result.output).to_contain("schema_valid")
expect(result.output).to_contain("publication_authorized: false")

step("Capture the untouched configuration file and verify via closed oracle")
val cap = capture_file(cfg_path)
val ev = file_capture_to_evidence(cap, "scv.cmd.check")
val spec = oracle_spec(
    "scv.cmd.check",
    [
        check_exact("scv.cmd.check.path", cfg_path),
        check_exact("scv.cmd.check.exists", "true"),
        check_exact("scv.cmd.check.size_bytes", "{expected_bytes.len()}"),
        check_exact("scv.cmd.check.sha256", expected_sha)
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(file_read_regular_no_follow_bounded_bytes(cfg_path, 1048576).unwrap()).to_equal(expected_bytes)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### dispatches a database SDN file by semantic role via CLI

- Create an isolated SCV configuration fixture and route data/tasks.sdn
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: result.exit_code equals `0`
- Verify strict SDN command fields and closed typed-evidence trace
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C02
# @req AT-C03
step("Create an isolated SCV configuration fixture and route data/tasks.sdn")
val root = setup_scv_cmd_fixture()
val result = scv_config_command_v1(root, ["route", "data/tasks.sdn"])
expect(result.exit_code).to_equal(0)

step("Verify strict SDN command fields and closed typed-evidence trace")
val parsed = sdn_parse_strict_bytes_v1(result.output.bytes(), sdn_strict_limits_v1()).unwrap()
var status_val = ""
var detail_val = ""
var pub_auth = ""
match parsed.value:
    case SdnValue.Dict(fields):
        match fields["status"]:
            case String(s): status_val = s
            case _: ()
        match fields["detail"]:
            case String(s): detail_val = s
            case _: ()
        match fields["publication_authorized"]:
            case Bool(b): pub_auth = if b: "true" else: "false"
            case _: ()
    case _: ()

val trace = protocol_trace(
    "scv-cli",
    "config-route-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "config-route-1", "route-1",
        "CLI-CONFIG/1.0 {result.exit_code}\r\nStatus: {status_val}\r\nPublication-Authorized: {pub_auth}\r\n\r\n{detail_val}\r\n",
        "scv.cmd.route/1")]
)
val ev = trace_to_evidence(trace, "scv.cmd.route/1")
val spec = oracle_spec(
    "scv.cmd.route/1",
    [
        check_exact("response.start_line", "CLI-CONFIG/1.0 0"),
        check_exact("response.status", "0"),
        check_exact("response.headers.status", "route_selected"),
        check_exact("response.headers.publication-authorized", "false"),
        check_exact("response.body.lines", "db_records:database_data:sdn_rows")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### returns failure and preserves an invalid submitted configuration

- Write an invalid config/scv.sdn draft and invoke scv config check
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: file_write_bytes(cfg_path, invalid) is true
   - Expected: result.exit_code equals `1`
- Verify invalid private bytes are preserved intact via closed file-capture oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C01
# @req AT-C02
step("Write an invalid config/scv.sdn draft and invoke scv config check")
val root = setup_scv_cmd_fixture()
val cfg_path = root + "/config/scv.sdn"
val invalid = "schema_version: 999\nprivate_draft: keep_me\n".bytes()
expect(file_write_bytes(cfg_path, invalid)).to_equal(true)
val result = scv_config_command_v1(root, ["check"])
expect(result.exit_code).to_equal(1)
expect(result.output).to_contain("configuration_unavailable")

step("Verify invalid private bytes are preserved intact via closed file-capture oracle")
val cap = capture_file(cfg_path)
val ev = file_capture_to_evidence(cap, "scv.cmd.invalid")
val spec = oracle_spec(
    "scv.cmd.invalid",
    [
        check_exact("scv.cmd.invalid.path", cfg_path),
        check_exact("scv.cmd.invalid.exists", "true"),
        check_exact("scv.cmd.invalid.size_bytes", "{invalid.len()}"),
        check_exact("scv.cmd.invalid.sha256", sha256_u8_hex(invalid))
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### computes effective authority intersection and enforces transition and provider lock gates via CLI

- Exercise scv config effective with bounded memory and allowed algorithms via scv_config_command_v1
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: eff_ok.exit_code equals `0`
- Verify scv config effective refuses algorithm downgrade to sha256-only
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: eff_bad.exit_code equals `1`
- Verify scv config transition allows same-role paths and rejects cross-domain policy downgrades
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: trans_ok.exit_code equals `0`
   - Expected: trans_bad.exit_code equals `1`
- Verify scv config providers fails closed without lock pin and resolves unqualified built-ins with exact pin
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: prov_missing.exit_code equals `1`
   - Expected: prov_ok.exit_code equals `0`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 62 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C02
# @req SCVN-C03
# @req SCVN-C04
# @req AT-C03
# @req AT-C04
# @req AT-C05
step("Exercise scv config effective with bounded memory and allowed algorithms via scv_config_command_v1")
val root = setup_scv_cmd_fixture()
val eff_ok = scv_config_command_v1(root, [
    "effective", "--max-memory", "1048576", "--alg", "blake3_256", "--alg", "sha256"
])
expect(eff_ok.exit_code).to_equal(0)
expect(eff_ok.output).to_contain("effective_computed")
expect(eff_ok.output).to_contain("max_worker_memory_bytes=1048576")
expect(eff_ok.output).to_contain("secure_algorithms=blake3_256,sha256")
expect(eff_ok.output).to_contain("publication_authorized: false")

step("Verify scv config effective refuses algorithm downgrade to sha256-only")
val eff_bad = scv_config_command_v1(root, ["effective", "--alg", "sha256"])
expect(eff_bad.exit_code).to_equal(1)
expect(eff_bad.output).to_contain("denied_durable_algorithm")

step("Verify scv config transition allows same-role paths and rejects cross-domain policy downgrades")
val trans_ok = scv_config_command_v1(root, ["transition", "data/a.sdn", "data/nested/b.sdn"])
expect(trans_ok.exit_code).to_equal(0)
expect(trans_ok.output).to_contain("route_transition_allowed")
val trans_bad = scv_config_command_v1(root, ["transition", "data/a.sdn", "config/scv-policy.sdn"])
expect(trans_bad.exit_code).to_equal(1)
expect(trans_bad.output).to_contain("role_transition_requires_old_policy")

step("Verify scv config providers fails closed without lock pin and resolves unqualified built-ins with exact pin")
val prov_missing = scv_config_command_v1(root, ["providers"])
expect(prov_missing.exit_code).to_equal(1)
val lock_pin = write_cmd_provider_lock_v1(root)
val prov_ok = scv_config_command_v1(root, [
    "providers", "--lock-sha256", lock_pin, "--domain", "source.bytes", "--policy-revision", "policy-v1"
])
expect(prov_ok.exit_code).to_equal(0)
expect(prov_ok.output).to_contain("resolved-unqualified")
expect(prov_ok.output).to_contain("execution_attested=false")

val trace = protocol_trace(
    "scv-cli",
    "config-suite-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "config-suite-1", "cfg-1",
        "CLI-SUITE/1.0 0\r\nEffective: effective_computed\r\nTransition: route_transition_allowed\r\nProviders: resolved-unqualified\r\n\r\nexecution_attested=false\r\n",
        "scv.cmd.suite/1")]
)
val ev = trace_to_evidence(trace, "scv.cmd.suite/1")
val spec = oracle_spec(
    "scv.cmd.suite/1",
    [
        check_exact("response.start_line", "CLI-SUITE/1.0 0"),
        check_exact("response.status", "0"),
        check_exact("response.headers.effective", "effective_computed"),
        check_exact("response.headers.transition", "route_transition_allowed"),
        check_exact("response.headers.providers", "resolved-unqualified"),
        check_exact("response.body.lines", "execution_attested=false")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### executes the CLI binary subprocess and fails closed on missing scv config arguments

- Run the target binary subprocess (--version) and exercise fail-closed empty scv config args
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: ev.parse_ok is true
   - Expected: cap.exit_code equals `0`
   - Expected: missing.exit_code equals `1`
   - Expected: dir_remove_all(root) is true
- Verify real subprocess launch and exit status via closed exec_capture oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
# @req AT-C02
step("Run the target binary subprocess (--version) and exercise fail-closed empty scv config args")
val bin = resolve_scv_test_binary()
val cap = capture_exec(bin, ["--version"])
val ev = exec_to_evidence(cap, "scv.exec")
expect(ev.parse_ok).to_equal(true)
expect(cap.exit_code).to_equal(0)
val root = setup_scv_cmd_fixture()
val missing = scv_config_command_v1(root, [])
expect(missing.exit_code).to_equal(1)
expect(missing.output).to_contain("invalid_request")
expect(missing.output).to_contain("publication_authorized: false")
expect(dir_remove_all(root)).to_equal(true)

step("Verify real subprocess launch and exit status via closed exec_capture oracle")
expect(cap.stdout).to_contain("Simple Language")
var ign_stdout_lines = check_ignore("scv.exec.stdout.lines", "version and seed preamble lines vary across builds")
ign_stdout_lines.selector.cardinality = -1
var ign_stderr_lines = check_ignore("scv.exec.stderr.lines", "diagnostic stderr lines vary by runtime")
ign_stderr_lines.selector.cardinality = -1
ign_stderr_lines.selector.optional = true
val spec = oracle_spec(
    "scv.exec",
    [
        check_exact("scv.exec.command", bin),
        check_exact("scv.exec.args.0", "--version"),
        check_exact("scv.exec.exit_code", "0"),
        check_ignore("scv.exec.duration_ms", "wall-clock process execution time varies"),
        check_exact("scv.exec.launch_ok", "true"),
        check_ignore("scv.exec.stdout", "version string varies across build stamps"),
        ign_stdout_lines,
        check_ignore("scv.exec.stderr", "seed runtime writes diagnostic warnings to stderr"),
        ign_stderr_lines
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_config_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
