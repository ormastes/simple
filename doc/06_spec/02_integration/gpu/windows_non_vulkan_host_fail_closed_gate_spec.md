# Windows Non-Vulkan Host Fail-Closed Vulkan/8K Gate Specification

> Purpose: ensures the Windows Vulkan readiness wrapper and strict evidence

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Windows Non-Vulkan Host Fail-Closed Vulkan/8K Gate Specification

Purpose: ensures the Windows Vulkan readiness wrapper and strict evidence

## At a Glance

| Field | Value |
|-------|-------|
| Category | GPU & SIMD |
| Status | Active |
| Source | `test/02_integration/gpu/windows_non_vulkan_host_fail_closed_gate_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: ensures the Windows Vulkan readiness wrapper and strict evidence
validator never emit a false pass when `vulkaninfo.exe` exists on disk but
`vulkaninfo --summary` fails to enumerate any physical Vulkan GPU, and confirms
the 8K display admission script fails closed on non-8K / Windows hosts.
Audience: GPU/display release engineers qualifying Windows Vulkan lanes.

## Scenarios

### Windows non-Vulkan host fail-closed GPU gates

#### verifies vulkaninfo --summary execution before marking vulkaninfo pass

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Inspect setup-gui-web-2d-vulkan-env.ps1 for live vulkaninfo --summary probing
- Verify strict evidence checker requires vulkaninfoStatus == pass and positive metrics


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W1-FAIL-CLOSED
step("Inspect setup-gui-web-2d-vulkan-env.ps1 for live vulkaninfo --summary probing")
val setup_src = file_read_text(SETUP_PS1)
expect(setup_src).to_contain("Invoke-ProcessBound $vulkanInfoSource @(\"--summary\")")
expect(setup_src).to_contain("blocked:vulkaninfo-no-physical-device")

step("Verify strict evidence checker requires vulkaninfoStatus == pass and positive metrics")
val strict_src = file_read_text(STRICT_PS1)
expect(strict_src).to_contain("$vulkaninfoStatus -ne \"pass\"")
expect(strict_src).to_contain("simple-vulkan-readback-metrics")
```

</details>

#### rejects missing EDID and sub-80Hz modes in the 8K physical display parser

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Run check-engine2d-vulkan-window-8k.shs --self-test
   - Expected: saw_pass is true
- Confirm check-engine2d-vulkan-window-8k.shs still requires physical EDID and >=80Hz mode


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PLAN10-W1-8K-ADMISSION
step("Run check-engine2d-vulkan-window-8k.shs --self-test")
val lines = shell_lines("sh scripts/check/check-engine2d-vulkan-window-8k.shs --self-test")
var saw_pass = false
for line in lines:
    if line.contains("engine2d_vulkan_window_8k_selftest=pass"):
        saw_pass = true
expect(saw_pass).to_equal(true)

step("Confirm check-engine2d-vulkan-window-8k.shs still requires physical EDID and >=80Hz mode")
val gate_src = file_read_text(WIN_8K_SHS)
expect(gate_src).to_contain("physical-edid-8k80-mode-not-active")
expect(gate_src).to_contain("physical-display-unreachable")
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


</details>
