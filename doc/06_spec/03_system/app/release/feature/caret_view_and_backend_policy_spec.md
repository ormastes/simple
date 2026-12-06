# Caret Qualification View, Admitted Backend Policy & Onboarding Link Integrity

> Verifies three Gate 1 / Gate 3 production-readiness contracts: 1. Windows MSVC vs. MinGW independent backend policy selection (`target_backend_policy_v1`): `x86_64-pc-windows-msvc` resolves its default backend to `llvm` from admitted capabilities and rejects explicit `cranelift` requests fail-closed without silent fallback, while `x86_64-pc-windows-gnu` admits both `llvm` and `cranelift`. 2. Caret qualification view projection (`caret_qualification_view_v1`): projects multi-target `QualificationReceiptV2` inputs into `product -> target -> scenario -> failing_phase` SDN and Markdown tables, ensuring runner-resolution failures explicitly report `suites_executed: 0` and `failing_phase: "runner_resolution"` with exact command and `log_ref`. 3. Clean-host onboarding & compatibility link integrity: verifies `README.md`, `doc/07_guide/install/simple_1_0_install.md`, and `doc/07_guide/release/simple_1_x_compatibility_policy.md` resolve to valid in-tree authority, runtime-matrix, and tooling documentation files.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Caret Qualification View, Admitted Backend Policy & Onboarding Link Integrity

Verifies three Gate 1 / Gate 3 production-readiness contracts: 1. Windows MSVC vs. MinGW independent backend policy selection (`target_backend_policy_v1`): `x86_64-pc-windows-msvc` resolves its default backend to `llvm` from admitted capabilities and rejects explicit `cranelift` requests fail-closed without silent fallback, while `x86_64-pc-windows-gnu` admits both `llvm` and `cranelift`. 2. Caret qualification view projection (`caret_qualification_view_v1`): projects multi-target `QualificationReceiptV2` inputs into `product -> target -> scenario -> failing_phase` SDN and Markdown tables, ensuring runner-resolution failures explicitly report `suites_executed: 0` and `failing_phase: "runner_resolution"` with exact command and `log_ref`. 3. Clean-host onboarding & compatibility link integrity: verifies `README.md`, `doc/07_guide/install/simple_1_0_install.md`, and `doc/07_guide/release/simple_1_x_compatibility_policy.md` resolve to valid in-tree authority, runtime-matrix, and tooling documentation files.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-001 |
| Category | Release Engineering & CI Qualification |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/caret_view_and_backend_policy_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies three Gate 1 / Gate 3 production-readiness contracts:
1. Windows MSVC vs. MinGW independent backend policy selection (`target_backend_policy_v1`):
   `x86_64-pc-windows-msvc` resolves its default backend to `llvm` from admitted
   capabilities and rejects explicit `cranelift` requests fail-closed without silent
   fallback, while `x86_64-pc-windows-gnu` admits both `llvm` and `cranelift`.
2. Caret qualification view projection (`caret_qualification_view_v1`):
   projects multi-target `QualificationReceiptV2` inputs into
   `product -> target -> scenario -> failing_phase` SDN and Markdown tables,
   ensuring runner-resolution failures explicitly report `suites_executed: 0`
   and `failing_phase: "runner_resolution"` with exact command and `log_ref`.
3. Clean-host onboarding & compatibility link integrity:
   verifies `README.md`, `doc/07_guide/install/simple_1_0_install.md`, and
   `doc/07_guide/release/simple_1_x_compatibility_policy.md` resolve to valid
   in-tree authority, runtime-matrix, and tooling documentation files.

## Syntax
```simple
use app.release.target_backend_policy_v1.{
    resolve_target_backend_v1, format_target_backend_decision_sdn_v1
}
use app.release.caret_qualification_view_v1.{
    project_receipt_to_caret_row_v1,
    format_caret_qualification_view_sdn_v1,
    format_caret_qualification_summary_md_v1
}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/release/feature/caret_view_and_backend_policy_spec.spl
```

## Compatibility and limitations
Pure in-process policy evaluation, receipt projection, and repository file
verification; does not require network access or external CI runners.

## Scenarios

### Caret qualification view, admitted backend policy, and onboarding link integrity

#### Windows MSVC vs MinGW independent backend selection

#### selects llvm by default for Windows MSVC, rejects cranelift fail-closed, and admits MinGW independently

- Resolve default backend and explicit cranelift request for x86_64-pc-windows-msvc
   - Expected: msvc_default.admitted is true
   - Expected: msvc_default.selected_backend equals `llvm`
   - Expected: msvc_cranelift.admitted is false
   - Expected: msvc_cranelift.selected_backend equals ``
- Resolve backend selection independently for x86_64-pc-windows-gnu
   - Expected: gnu_default.admitted is true
   - Expected: gnu_default.selected_backend equals `llvm`
   - Expected: gnu_cranelift.admitted is true
   - Expected: gnu_cranelift.selected_backend equals `cranelift`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve default backend and explicit cranelift request for x86_64-pc-windows-msvc")
val msvc_default = resolve_target_backend_v1("x86_64-pc-windows-msvc", "")
val msvc_cranelift = resolve_target_backend_v1("x86_64-pc-windows-msvc", "cranelift")
expect(msvc_default.admitted).to_equal(true)
expect(msvc_default.selected_backend).to_equal("llvm")
expect(msvc_cranelift.admitted).to_equal(false)
expect(msvc_cranelift.selected_backend).to_equal("")
expect(msvc_cranelift.reason).to_contain("no silent fallback")

val msvc_sdn = format_target_backend_decision_sdn_v1(msvc_cranelift)
expect(msvc_sdn).to_contain(TARGET_BACKEND_POLICY_SCHEMA_V1)
expect(msvc_sdn).to_contain("admitted: false")

step("Resolve backend selection independently for x86_64-pc-windows-gnu")
val gnu_default = resolve_target_backend_v1("x86_64-pc-windows-gnu", "auto")
val gnu_cranelift = resolve_target_backend_v1("x86_64-pc-windows-gnu", "cranelift")
expect(gnu_default.admitted).to_equal(true)
expect(gnu_default.selected_backend).to_equal("llvm")
expect(gnu_cranelift.admitted).to_equal(true)
expect(gnu_cranelift.selected_backend).to_equal("cranelift")
```

</details>

#### Caret product -> target -> scenario -> failing_phase projection

#### projects multi-target receipts and displays 0 suites executed on runner-resolution failure

- Project passing Linux x86-64, failing macOS, and runner-blocked Windows MSVC receipts
- Format Caret SDN and Markdown views and verify runner-blocked zero counts


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Project passing Linux x86-64, failing macOS, and runner-blocked Windows MSVC receipts")
val linux_ok = _receipt_for_caret("x86_64-unknown-linux-gnu", "gnu", "llvm", 4, 12, 12, 0, 0, "passed", false)
val mac_fail = _receipt_for_caret("aarch64-apple-darwin", "macho", "llvm", 4, 12, 11, 1, 0, "failed", false)
val msvc_blocked = _receipt_for_caret("x86_64-pc-windows-msvc", "msvc", "llvm", 4, 0, 0, 0, 0, "blocked", false)

val rows = [
    project_receipt_to_caret_row_v1(linux_ok, "whole_test_sspec", "bin/simple test --system", ""),
    project_receipt_to_caret_row_v1(mac_fail, "macos_serial_closure", "bin/simple test serial", "native_link"),
    project_receipt_to_caret_row_v1(msvc_blocked, "whole_test_runner", "sh scripts/check/run-whole-test-lanes.shs", "")
]

step("Format Caret SDN and Markdown views and verify runner-blocked zero counts")
val sdn = format_caret_qualification_view_sdn_v1("c3b4c62ded5", rows)
val md = format_caret_qualification_summary_md_v1("c3b4c62ded5", rows)
expect(sdn).to_contain(CARET_QUALIFICATION_VIEW_SCHEMA_V1)
expect(sdn).to_contain("row_count: 3")
expect(sdn).to_contain("failing_phase: \"native_link\"")
expect(sdn).to_contain("failing_phase: \"runner_resolution\"")
expect(sdn).to_contain("suites_executed: 0")
expect(sdn).to_contain("command: \"sh scripts/check/run-whole-test-lanes.shs\"")
expect(sdn).to_contain("log_ref: \"https://ci.example/logs/x86_64-pc-windows-msvc.log\"")
expect(md).to_contain("| hosted_sdk | x86_64-pc-windows-msvc | whole_test_runner | blocked | runner_resolution | 0/12 |")
```

</details>

#### clean-host onboarding and compatibility doc link integrity

#### confirms README, install guide, and compatibility policy point to existing repository files

- Check primary onboarding and policy docs exist
   - Expected: file_exists("README.md") is true
   - Expected: file_exists("doc/07_guide/install/simple_1_0_install.md") is true
   - Expected: file_exists("doc/07_guide/release/simple_1_x_compatibility_policy.md") is true
- Check all referenced authority and tooling documentation paths exist on disk
   - Expected: file_exists(target_path) is true
   - Expected: install_doc does not contain `../tooling/ai_cli_registration.md`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check primary onboarding and policy docs exist")
expect(file_exists("README.md")).to_equal(true)
expect(file_exists("doc/07_guide/install/simple_1_0_install.md")).to_equal(true)
expect(file_exists("doc/07_guide/release/simple_1_x_compatibility_policy.md")).to_equal(true)

step("Check all referenced authority and tooling documentation paths exist on disk")
val required_targets = [
    "release/version.sdn",
    "release/support.sdn",
    "config/ci_platform_tiers.sdn",
    "doc/04_architecture/runtime/runtime_family_support_matrix.md",
    "doc/07_guide/app/llm/ai_cli_registration.md",
    "doc/07_guide/tooling/lsp_revision_bound_code_actions.md"
]
for target_path in required_targets:
    expect(file_exists(target_path)).to_equal(true)

val install_doc = file_read("doc/07_guide/install/simple_1_0_install.md")
expect(install_doc).to_contain("../app/llm/ai_cli_registration.md")
expect(install_doc.contains("../tooling/ai_cli_registration.md")).to_equal(false)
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
