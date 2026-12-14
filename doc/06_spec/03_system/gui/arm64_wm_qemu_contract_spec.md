# Arm64 Wm Qemu Contract Specification

> <details>

<!-- sdn-diagram:id=arm64_wm_qemu_contract_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=arm64_wm_qemu_contract_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

arm64_wm_qemu_contract_spec -> std
arm64_wm_qemu_contract_spec -> os
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=arm64_wm_qemu_contract_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Arm64 Wm Qemu Contract Specification

## Scenarios

### ARM64 SimpleOS WM QEMU contract

#### keeps the guide bound to the ARM64 WM entry and ramfb target

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(rt_file_exists(_guide_path())).to_equal(true)
expect(rt_file_exists(_entry_path())).to_equal(true)
expect(rt_file_exists(_io_path())).to_equal(true)
val guide = rt_file_read_text(_guide_path())
expect(guide).to_contain("examples/09_embedded/simple_os/arch/arm64/wm_entry.spl")
expect(guide).to_contain("--target aarch64-unknown-none")
expect(guide).to_contain("qemu-system-aarch64")
expect(guide).to_contain("-machine virt")
expect(guide).to_contain("-serial file:build/os/arm64_wm_serial.log")
expect(guide).to_contain("-kernel build/os/simpleos_arm64_wm.elf")
expect(guide).to_contain("-device ramfb")
expect(guide).to_contain("build/os/simpleos_arm64_wm.elf")
expect(guide).to_contain("bin/simple os build --scenario=arm64-wm-ramfb")
expect(guide).to_contain("bin/simple os run --scenario=arm64-wm-ramfb")
expect(guide).to_contain("bin/simple os test --scenario=arm64-wm-ramfb")
```

</details>

#### keeps documented serial markers present in the ARM64 WM source

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val guide = rt_file_read_text(_guide_path())
val entry = rt_file_read_text(_entry_path())
val io = rt_file_read_text(_io_path())
expect(guide).to_contain("[WM] Framebuffer allocated and registered")
expect(guide).to_contain("[WM] fw_cfg sig: 81 69 77 85")
expect(guide).to_contain("[WM] Found etc/ramfb in fw_cfg")
expect(guide).to_contain("[WM] ramfb configured successfully via fw_cfg DMA")
expect(guide).to_contain("[WM] Glass desktop rendered!")
expect(entry).to_contain("[WM] Framebuffer allocated and registered")
expect(entry).to_contain("[WM] Glass desktop rendered!")
expect(io).to_contain("[WM] fw_cfg sig:")
expect(io).to_contain("[WM] Found etc/ramfb in fw_cfg")
expect(io).to_contain("[WM] ramfb configured successfully via fw_cfg DMA")
```

</details>

#### documents the platform-specific adapter boundary instead of x86 reuse

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val entry = rt_file_read_text(_entry_path())
val io = rt_file_read_text(_io_path())
expect(entry).to_contain("Framebuffer via QEMU ramfb device")
expect(entry).to_contain("PL011 UART serial input")
expect(entry).to_contain("No port I/O")
expect(entry).to_contain("No mouse support")
expect(io).to_contain("FW_CFG_BASE: u64 = 0x09020000")
expect(io).to_contain("etc/ramfb")
```

</details>

#### has a host readiness probe for the live ARM64 QEMU ramfb lane

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val guide = rt_file_read_text(_guide_path())
expect(rt_file_exists(_readiness_script_path())).to_equal(true)
expect(guide).to_contain("scripts/check/check-simpleos-arm64-wm-qemu-readiness.shs")
val result = rt_process_run_timeout("sh", [_readiness_script_path()], 10000)
if result[2] != 0:
    print "[arm64_wm_qemu_contract_spec] readiness probe failed:\n{result[0]}{result[1]}"
expect(result[2]).to_equal(0)
expect(result[0]).to_contain("arm64_wm_qemu_readiness: ready")
expect(result[0]).to_contain("qemu_system: qemu-system-aarch64")
expect(result[0]).to_contain("machine_virt: true")
expect(result[0]).to_contain("ramfb_device: true")
expect(result[0]).to_contain("dry_run_parse: true")
expect(result[0]).to_contain("accelerator: hvf")
expect(result[0]).to_contain("cpu: host")
```

</details>

#### defines a host-runnable ARM64 WM QEMU target and launch command

<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val target = get_arm64_wm_qemu_target()
val build_args = os_native_build_args(target, "llvm")
expect(build_args).to_contain("examples/09_embedded/simple_os/arch/arm64/wm_entry.spl")
expect(build_args).to_contain("aarch64-unknown-none")
expect(build_args).to_contain("examples/09_embedded/simple_os/arch/arm64/linker.ld")
expect(build_args).to_contain("build/os/simpleos_arm64_wm.elf")
expect(build_args).to_contain("--entry-closure")
expect(build_args).to_contain("--timeout")
expect(build_args).to_contain("180")

val qemu_args = build_qemu_command(target)
expect(qemu_args).to_contain("qemu-system-aarch64")
expect(qemu_args).to_contain("-machine")
expect(qemu_args).to_contain("virt")
expect(qemu_args).to_contain("-accel")
expect(qemu_args).to_contain("hvf")
expect(qemu_args).to_contain("-cpu")
expect(qemu_args).to_contain("host")
expect(qemu_args).to_contain("-kernel")
expect(qemu_args).to_contain("build/os/simpleos_arm64_wm.elf")
expect(qemu_args).to_contain("-device")
expect(qemu_args).to_contain("ramfb")
expect(qemu_args).to_contain("-display")
expect(qemu_args).to_contain("none")
expect(qemu_args).to_contain("-serial")
expect(qemu_args).to_contain("stdio")
```

</details>

#### exposes the ARM64 WM ramfb lane as a named QEMU scenario

<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val scenario_opt = get_scenario("arm64-wm-ramfb")
expect(scenario_opt != nil).to_equal(true)
if scenario_opt == nil:
    return
val scenario = scenario_opt
val target = scenario_target(scenario)
expect(target.entry).to_equal("examples/09_embedded/simple_os/arch/arm64/wm_entry.spl")
expect(target.output).to_equal("build/os/simpleos_arm64_wm.elf")
val cmd = build_scenario_command(scenario, target.output)
expect(cmd).to_contain("qemu-system-aarch64")
expect(cmd).to_contain("-machine")
expect(cmd).to_contain("virt")
expect(cmd).to_contain("-cpu")
expect(cmd).to_contain("host")
expect(cmd).to_contain("-accel")
expect(cmd).to_contain("hvf")
expect(cmd).to_contain("-m")
expect(cmd).to_contain("384M")
expect(cmd).to_contain("-kernel")
expect(cmd).to_contain("build/os/simpleos_arm64_wm.elf")
expect(cmd).to_contain("-device")
expect(cmd).to_contain("ramfb")
```

</details>

#### uses documented ARM64 WM markers for scenario acceptance

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val scenario_opt = get_scenario("arm64-wm-ramfb")
expect(scenario_opt != nil).to_equal(true)
if scenario_opt == nil:
    return
val scenario = scenario_opt
val complete = _complete_arm64_wm_serial()
expect(qemu_scenario_serial_acceptance_reason(scenario, "", complete)).to_equal("ready")
expect(qemu_scenario_serial_acceptance_reason(scenario, "off", complete)).to_equal("ready")
val missing_ramfb = "[WM] Framebuffer allocated and registered\n" +
    "[WM] fw_cfg sig: 81 69 77 85\n" +
    "[WM] Found etc/ramfb in fw_cfg\n" +
    "[WM] Glass desktop rendered!\n"
expect(qemu_scenario_serial_acceptance_reason(scenario, "", missing_ramfb)).to_equal(
    "missing-marker:[WM] ramfb configured successfully via fw_cfg DMA"
)
expect(scenario_test_timeout_ms(scenario)).to_equal(120000)
```

</details>

#### keeps SimpleOS CLI scenario dispatch wired to the ARM64 WM scenario

<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("keeps SimpleOS CLI scenario dispatch wired to the ARM64 WM scenario")
val dispatch = file_read_text("src/app/cli/full_tools_dispatch.spl")
expect(dispatch).to_contain("case \"os\" | \"simpleos\":\n            handle_os_inline(tail)")
val commands = file_read_text("src/app/cli/_CliMain/os_commands.spl")
expect(commands).to_contain("return handle_os_build_inline(")
expect(commands).to_contain("if not scenario_exists(scenario_name):")
expect(commands).to_contain("build_scenario(scenario_by_name_direct(scenario_name))")
expect(commands).to_contain("handle_os(args)")

val cli = file_read_text("src/os/cli.spl")
expect(cli).to_contain("\"run\":\n            handle_os_run(rest)")
expect(cli).to_contain("\"test\":\n            handle_os_test(rest)")
expect(cli).to_contain("os_parse_scenario_arg(args)")
expect(cli).to_contain("if not scenario_exists(scenario_name):")
expect(cli).to_contain("val scenario = scenario_by_name_direct(scenario_name)")
expect(cli).to_contain("val ok = build_scenario(scenario)")
expect(cli).to_contain("val built = build_scenario(scenario)")
expect(cli).to_contain("val ok = if scenario_sealed_run_supported_v1(scenario):")
expect(cli).to_contain("run_scenario_sealed_v1(scenario)")
expect(cli).to_contain("run_scenario(scenario)")
expect(cli).to_contain("val ok = test_scenario(scenario, scenario_test_timeout_ms(scenario))")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/gui/arm64_wm_qemu_contract_spec.spl` |
| Updated | 2026-06-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering:
- ARM64 SimpleOS WM QEMU contract

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
