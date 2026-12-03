# phase_c_fullcli_dispatch_probe_spec

> Validate the Phase C FullCLI dispatch probe before publishing a tool-owner

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# phase_c_fullcli_dispatch_probe_spec

Validate the Phase C FullCLI dispatch probe before publishing a tool-owner

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/01_unit/scripts/phase_c_fullcli_dispatch_probe_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Validate the Phase C FullCLI dispatch probe before publishing a tool-owner
receipt. Native candidate qualification requires an actual FullCLI build;
these deterministic process fixtures qualify the probe logic only.

## Scenarios

### Phase C FullCLI dispatch probe

#### accepts a linked help response with optional package lookup disabled

- Invoke the actual probe with a deterministic linked-command candidate


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke the actual probe with a deterministic linked-command candidate")
run_probe_case("linked")
```

</details>

#### rejects a slim-core optional command refusal

- Run the actual probe against a candidate that refuses the optional command


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the actual probe against a candidate that refuses the optional command")
run_probe_case("slim")
```

</details>

#### rejects successful execution of the wrong command

- Run a candidate returning only generic help with status zero


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run a candidate returning only generic help with status zero")
run_probe_case("wrong-help")
```

</details>

#### rejects an ambiguous adjacent optional tool before dispatch

- Place an external tool in the sibling essentials directory and refuse the probe


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Place an external tool in the sibling essentials directory and refuse the probe")
run_probe_case("ambiguous")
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
