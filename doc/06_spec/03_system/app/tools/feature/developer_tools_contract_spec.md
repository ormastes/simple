# Developer Tools Capability Honesty, Onboarding Links & Robustness Profile

> Verifies Gate 3 developer-tooling and onboarding contracts: 1. `LocalAdapter` DAP capabilities accurately hide unsupported watchpoints, reverse stepping, and address breakpoints while advertising reset/reload. 2. `simple lsp --help` references the canonical `ormastes/simple` repository and versioned documentation paths. 3. `README.md` links resolve to real in-tree files (including the runtime family support matrix and clean-host 1.0 install guide). 4. `extreme_public_api_effective_profile_summary_v1()` reports the effective profile, flag state, disposition, and cached admission refusal setting.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Developer Tools Capability Honesty, Onboarding Links & Robustness Profile

Verifies Gate 3 developer-tooling and onboarding contracts: 1. `LocalAdapter` DAP capabilities accurately hide unsupported watchpoints, reverse stepping, and address breakpoints while advertising reset/reload. 2. `simple lsp --help` references the canonical `ormastes/simple` repository and versioned documentation paths. 3. `README.md` links resolve to real in-tree files (including the runtime family support matrix and clean-host 1.0 install guide). 4. `extreme_public_api_effective_profile_summary_v1()` reports the effective profile, flag state, disposition, and cached admission refusal setting.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-008 |
| Category | Developer Tools |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/tools/feature/developer_tools_contract_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 developer-tooling and onboarding contracts:
1. `LocalAdapter` DAP capabilities accurately hide unsupported watchpoints,
   reverse stepping, and address breakpoints while advertising reset/reload.
2. `simple lsp --help` references the canonical `ormastes/simple` repository
   and versioned documentation paths.
3. `README.md` links resolve to real in-tree files (including the runtime
   family support matrix and clean-host 1.0 install guide).
4. `extreme_public_api_effective_profile_summary_v1()` reports the effective
   profile, flag state, disposition, and cached admission refusal setting.

## Syntax
```simple
use app.dap.adapter.local.{LocalAdapter}
use compiler.common.api_publication_activation_v1.{extreme_public_api_effective_profile_summary_v1}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/tools/feature/developer_tools_contract_spec.spl
```

## Compatibility and limitations
Pure in-process checks plus repository file validation; runs cleanly without
requiring a live editor client or external network.

## Scenarios

### Developer tools contract, onboarding links, and robustness visibility

#### DAP local interpreter adapter capability honesty

#### hides unsupported watchpoints, reverse-step, and memory/address breakpoints

- Create LocalAdapter with a minimal AdapterConfig
- Assert supported interpreter capabilities are advertised
   - Expected: caps.can_reset is true
   - Expected: caps.can_reload is true
   - Expected: caps.can_clear_context is true
- Assert unimplemented capabilities are explicitly false
   - Expected: caps.supports_watchpoints is false
   - Expected: caps.max_watchpoints equals `0`
   - Expected: caps.supports_reverse is false
   - Expected: caps.supports_memory is false
- Verify unsupported operations return explicit errors
   - Expected: adapter.reverse_step().is_err() is true
   - Expected: adapter.set_breakpoint_at_addr(4096).is_err() is true
   - Expected: adapter.set_watchpoint("x", "write").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create LocalAdapter with a minimal AdapterConfig")
val cfg = AdapterConfig.local("sample.spl")
val adapter = LocalAdapter.create(cfg)
val caps = adapter.get_capabilities()

step("Assert supported interpreter capabilities are advertised")
expect(caps.can_reset).to_equal(true)
expect(caps.can_reload).to_equal(true)
expect(caps.can_clear_context).to_equal(true)

step("Assert unimplemented capabilities are explicitly false")
expect(caps.supports_watchpoints).to_equal(false)
expect(caps.max_watchpoints).to_equal(0)
expect(caps.supports_reverse).to_equal(false)
expect(caps.supports_memory).to_equal(false)

step("Verify unsupported operations return explicit errors")
expect(adapter.reverse_step().is_err()).to_equal(true)
expect(adapter.set_breakpoint_at_addr(4096).is_err()).to_equal(true)
expect(adapter.set_watchpoint("x", "write").is_err()).to_equal(true)
```

</details>

#### LSP help and README onboarding links

#### points LSP help and README to valid in-tree documentation and install guide

- Inspect src/app/lsp/main.spl usage documentation links
   - Expected: lsp_src does not contain `simple-lang/simple/doc/status`
- Inspect README.md runtime matrix and install guide links
   - Expected: readme does not contain `(doc/04_architecture/runtime_family_support_matrix.md)`
- Confirm both linked documentation targets exist on disk
   - Expected: file_exists("doc/04_architecture/runtime/runtime_family_support_matrix.md") is true
   - Expected: file_exists("doc/07_guide/install/simple_1_0_install.md") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect src/app/lsp/main.spl usage documentation links")
val lsp_src = file_read("src/app/lsp/main.spl")
expect(lsp_src).to_contain("https://github.com/ormastes/simple/blob/release/1.0.0/")
expect(lsp_src.contains("simple-lang/simple/doc/status")).to_equal(false)

step("Inspect README.md runtime matrix and install guide links")
val readme = file_read("README.md")
expect(readme).to_contain("doc/04_architecture/runtime/runtime_family_support_matrix.md")
expect(readme).to_contain("doc/07_guide/install/simple_1_0_install.md")
expect(readme.contains("(doc/04_architecture/runtime_family_support_matrix.md)")).to_equal(false)

step("Confirm both linked documentation targets exist on disk")
expect(file_exists("doc/04_architecture/runtime/runtime_family_support_matrix.md")).to_equal(true)
expect(file_exists("doc/07_guide/install/simple_1_0_install.md")).to_equal(true)
```

</details>

#### robustness rule effective profile visibility

#### publishes profile, flag, disposition, and cached admission refusal in summary

- Query extreme_public_api_effective_profile_summary_v1()
   - Expected: extreme_public_api_active_v1() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Query extreme_public_api_effective_profile_summary_v1()")
val summary = extreme_public_api_effective_profile_summary_v1()
expect(extreme_public_api_active_v1()).to_equal(true)
expect(summary).to_contain("profile=")
expect(summary).to_contain("flag=")
expect(summary).to_contain("disposition=")
expect(summary).to_contain("denies_cached_admission=")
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
