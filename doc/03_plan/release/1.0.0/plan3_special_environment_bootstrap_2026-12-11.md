# Plan 3: Special Environment & Bootstrap Gap Closure (`2026-12-11`)

- **Date:** 2026-12-11
- **Pinned Base:** `7dfdc5d890b` (`origin/release/1.0.0`)
- **Lane / Branch:** Lane 5 (`work/plan3-docs-20261211`, `/tmp/wt-plan3-docs`)
- **Companion Design:** [release_1_0_0_plan3_next_wave_design_2026-12-11.md](../../../05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md)
- **Feature Expert Skill:** [doc/00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md](../../../00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md)
- **SPipe State:** [.spipe/plan3_special_env_bootstrap/state.md](../../../../.spipe/plan3_special_env_bootstrap/state.md)

Plan 3 partitions the 25 remaining special-environment, toolchain, verification, and hardware-gated items (**5 TODOs + 20 Bugs**) into four execution waves:
- **Waves 1–3 (9 items):** Locally actionable on host `thor` (`aarch64` Linux) across parallel worker Lanes 1–4.
- **Wave 4 (16 items):** Explicitly environment-, hardware-, or Stage-4-Full-CLI-gated dispositions with exact missing capability probes and deterministic resume commands.

---

## 1. Host Inventory & Capability Matrix (`thor`, 2026-12-11)

Measured directly on `thor` against `/home/yoon/dev/simple` and `/tmp/wt-plan3-docs` (with `SIMPLE_LIB=/tmp/wt-plan3-docs/src` for worktree spec execution):

| Subsystem / Capability | Status on `thor` | Exact Measured Identity / Version / Path | Notes / Routing |
|---|---|---|---|
| **OS / Kernel / Arch** | Present | `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug  6 21:56:04 PDT 2026 aarch64` | Native `aarch64-unknown-linux-gnu` host |
| **Pure-Simple Stage-3 CLI (`bin/simple`)** | Present in root repo only | `/home/yoon/dev/simple/bin/simple` -> `release/aarch64-unknown-linux-gnu/simple-runtime`; SHA-256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`; `Simple Language v1.0.0-rc.1` (`build-commit: f900ca27a82fe7ca37cef599929993d332a80319`) | Untracked binary; absent from `/tmp/wt-plan3-docs/bin/`. Stage-4 Full CLI (`#508/#882/#725`) still pending |
| **Rust Bootstrap Seed (`bin/local/simple`)** | Present in root repo only | `/home/yoon/dev/simple/bin/local/simple`; SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`; `simple-bootstrap 1.0.0-rc.1` | Bootstrap/diagnostic interpreter fallback (`--mode=interpreter`). Never substitute for Stage-3/4 native proof |
| **SimpleOS Clang / LLD Toolchain** | Present outside default `$PATH` | `/home/yoon/.local/simpleos-tools/bin/`: `clang-18` (`Ubuntu clang version 18.1.3 (1ubuntu1)`, target `aarch64-unknown-linux-gnu`), `clang`, `clang++`, `clang++-18`, `ld.lld-18` (`Ubuntu LLD 18.1.3`), `ld.lld`, `lld`, `llvm-ar`, `llvm-nm`, `llvm-objcopy`, `llvm-objcopy-18`, `llvm-objdump`, `llvm-readelf` | Must prepend `/home/yoon/.local/simpleos-tools/bin` to `PATH`; `clang-18` is not in `/usr/bin` |
| **QEMU System Emulators** | Present outside default `$PATH` | `/home/yoon/.local/simpleos-tools/bin/qemu-system-{aarch64,arm,i386,riscv32,riscv64,x86_64}` — all `QEMU emulator version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.20)` | System emulators present; disk/ISO helpers (`qemu-img`, `xorriso`, `genisoimage`, `mcopy`) absent |
| **Host C / Rust Toolchain** | Partial | `/usr/bin/gcc` present; `cargo` / `rustc` present (nightly `aarch64-unknown-linux-gnu`) | Sufficient for host C/Rust `--lib` & SFFI `.so` probes |
| **Vulkan GPU** | Headless GPU present | `vulkaninfo --summary`: `Vulkan Instance Version: 1.4.321`; `GPU0: NVIDIA Thor` (`PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU`, `apiVersion 1.4.329`, `driverVersion 595.78.0.0`, `vendorID 0x10de`, `deviceID 0x2b00`, `conformanceVersion 1.4.3.3`) | Compute/headless Vulkan available; WSI display surface unavailable |
| **Display Server (`DISPLAY`)** | **Absent** | `DISPLAY=<unset>` (`vulkaninfo`: `'DISPLAY' environment variable not set... skipping surface info`) | Blocks physical 8K display / live WSI window capture gates |
| **Firmware (`ovmf-ia32`)** | **Absent** | `/usr/share/OVMF` and `/usr/share/ovmf` do not exist | Blocks 32-bit x86 UEFI firmware boot (`OVMF32_CODE_4M.fd`) |
| **FAT Image Tools (`mtools`)** | **Absent** | `which mcopy` -> not found | Blocks SimpleOS FAT ESP image inspection/staging (`mcopy`) |
| **QEMU Disk / ISO Tools** | **Absent** | `which qemu-img xorriso genisoimage` -> not found | Blocks `check-freebsd-bootstrap-qemu.shs --smoke` & cloud-init ISO generation |
| **HDL Simulator / FPGA / Boards** | **Absent** | `which ghdl` -> not found; no KV260 FT4232H JTAG or VisionFive2 hardware attached | Blocks GHDL RTL simulation, KV260 silicon, and VisionFive2 board bringup |
| **Foreign OS Hosts** | **Absent** | `thor` is Linux `aarch64` only | Blocks macOS host / Apple EndpointSecurity signing and Windows D3D11 / MSVC hosts |

---

## 2. Live 2026-12-11 Baseline Measurements (Waves 2–3)

### 2.1 TODO 501 — WM Glass Theme Host & SimpleOS Evidence
Run inside `/tmp/wt-plan3-docs` with `SIMPLE_LIB=/tmp/wt-plan3-docs/src` via `/home/yoon/dev/simple/bin/local/simple test --mode=interpreter`:

- `test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl`:
  - Verdict: `SPEC FILE VERDICT: test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl outcome=OK declared>=7 executed=7 passed=7 failed=0 skipped=0 blocked=0 dropped=0`
  - Summary: `Results: 7 total, 7 passed, 0 failed` (`Duration: 48602ms`, exit `0`)
- `test/03_system/app/simple_wm/feature/wm_glass_theme_host_simpleos_spec.spl`:
  - Verdict: `SPEC FILE VERDICT: test/03_system/app/simple_wm/feature/wm_glass_theme_host_simpleos_spec.spl outcome=ERROR declared>=7 executed=7 passed=6 failed=1 skipped=0 blocked=0 dropped=0`
  - Summary: `Results: 7 total, 6 passed, 1 failed` (`Duration: 43224ms`, exit `1`)
  - Failing example: `should preserve one Aetheric glass material through host and canonical SimpleOS rendering` — fails closed with `wm glass theme combined evidence failed closed (pass/unavailable): simpleos-qemu-guest-not-executed-on-host-runner`.

### 2.2 `check_script_wiring_orphans_2026-08-01` — Live Script & Wiring Census
Reproduced on `/tmp/wt-plan3-docs` at `7dfdc5d890b` using tracked `git ls-files`, `/usr/bin/grep -h -F -o`, and `sh scripts/check/check-guard-wiring.shs`:

| Metric | 2026-12-08 Baseline (from bug doc) | 2026-12-11 Live Measurement (`7dfdc5d890b`) |
|---|---:|---:|
| Tracked scripts (`scripts/check/`, `scripts/audit/`, `scripts/check-*.shs`) | — | **2,198** (`1,804` `scripts/check/` + `389` `scripts/audit/` + `5` `scripts/check-*.shs`) |
| `.github/workflows/*.yml` files | — | **86** |
| Direct `/usr/bin/grep` basename hits (workflows / `pre-commit` / union) | — | **575** / **7** / **578** (`1,618` unreferenced directly) |
| `check-guard-wiring.shs --selftest` | — | **45 / 45** fixtures correct |
| `guard_total` (checked by `check-guard-wiring.shs`) | 2,182 | **2,196** |
| `guard_invoked` (transitive BFS from workflows + hooks) | 984 | **990** |
| `guard_orphaned` (`guard_optout_listed` + `guard_unwired_baselined` + `NEW`) | 1,173 | **1,181** (`590` opted out + `584` baselined + `7` NEW) |
| `guard_unwired_new` | 0 (`rc=0`) | **7** (`guard_wiring_ok=false`, exit `1`) |

The **7 NEW unwired guards** surfaced by `check-guard-wiring.shs` at `7dfdc5d890b` (from PR #15980 / `work/pure-simple-m0-m3-parallel-20261211`):
1. `check-aarch64-startup-native.shs`
2. `check-file-view-separate-artifact-dual-run.shs`
3. `check-pure-array-pilot-bench.shs`
4. `check-runtime-mem-trace-append.shs`
5. `check-shs-clean-room-bootstrap.shs`
6. `generate-prsb-m0-census.shs`
7. `undeclared-imported-symbols-census.shs`

### 2.3 `simple_pipe_codebase_duplicate_scan_2026-08-24` — Live Source Inspection
`grep -rn 'handle_simple_pipe_codebase' src/` shows two active duplicate handlers:
- `src/app/mcp/main_lazy_query_tools.spl:556` (dispatched at `:449`)
- `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577` (dispatched at `:483`)

Both handlers still execute the three-way unindexed fan-out on every `simple_pipe` codebase request:
1. `_simple_pipe_search_text(query, kind, scope, file)` (`rg` tree walk)
2. `_simple_pipe_workspace_symbols(query, kind, requester)` (spawns child `simple run src/app/cli/query.spl lsp-workspace-symbols-json`)
3. Optional `_simple_pipe_context_sql_query(query, db_path, source_filter, format)` when `sql=true` or `db` is provided.

No overflow/loss-aware filesystem watcher or MCP declaration index is wired into either handler yet; closing this bug remains gated on the shared freshness/order contract in [release_1_0_0_plan3_next_wave_design_2026-12-11.md](../../../05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md).

---

## 3. Complete 25-Row Plan 3 Work Register (`5 TODOs + 20 Bugs`)

### Wave 1 — P1 Locally Actionable (`2 TODOs`)

| # | Kind | ID / Slug | Prio | Lane | Current / Baseline State (2026-12-11) | Target Evidence / PR Receipt |
|---:|---|---|---:|---|---|---|
| 1 | TODO | `#759` (`remaining-safe-array-codegen`) | P1 | Lane 1 (`work/plan3-todo759-20261211`) | Checked-array & checked-byte lowering (`rt_bytes_u8_at` / `rt_bytes_u8_set`) + BCE `mem_version` invalidation (`bounds_check_elim.spl`); Stage-3 `checked_array_loop` passed 13 modes earlier; full admitted `compiler_checked_array_loop_spec` + A03/A11 timing gated on `#725` | `[TO BE FILLED BY INTEGRATOR]` |
| 2 | TODO | `#913` (`sffi_receipt_binding_linux_e2e`) | P1 | Lane 2 (`work/plan3-todo913-20261211`) | `sffi_receipt_handle_binding_spec.spl` (7/7), `sffi_receipt_handle_binding_integration_spec.spl` (3/3), `sffi_admission_spec.spl` (13/13) PASS in interpreter mode; Stage-3 native AOT `sffi_receipt_binding_linux_e2e_probe.spl` exercises live `.so` + `E-SFFI-021`/`E-SFFI-019`/`E-SFFI-004` | `[TO BE FILLED BY INTEGRATOR]` |

### Wave 2 — P2 Locally Actionable (`1 TODO + 2 Bugs`)

| # | Kind | ID / Slug | Prio | Lane | Current / Baseline State (2026-12-11) | Target Evidence / PR Receipt |
|---:|---|---|---:|---|---|---|
| 3 | Bug | `simpleos_ssp_codegen_feature_lag_2026-06-28` | P2 | Lane 3 (`work/plan3-simpleos-ssp-20261211`) | Host Clang (`-fstack-protector-strong`), LLVM (`sspstrong` via `resolve_hardening`), `native_hardening_spec.spl` (7/7) & `simpleos_ssp_codegen_spec.spl` (5/5) PASS; `check-simpleos-ssp-linkage.shs` runnable with `/home/yoon/.local/simpleos-tools/bin/` on PATH; Cranelift `0.116` lacks canary placement (`cranelift_sffi.rs`) | `[TO BE FILLED BY INTEGRATOR]` |
| 4 | Bug | `cargo_test_lib_129_failures_triage_2026-08-10` | P2 | Lane 3 (`work/plan3-e2e-cargo-20261211`) | Historical 129-failure premise obsolete (`5,373/1/9` non-`native_project` on `thor` 2026-12-08, 0 persistent non-`native_project` failures); `pipeline::native_project` residual slice being re-verified on `thor` | `[TO BE FILLED BY INTEGRATOR]` |
| 5 | TODO | `#501` (`wm_glass_theme_host_simpleos_spec`) | P2 | Lane 5 (measured) / Lane 3 | Live 2026-12-11 on `thor`: `wm_glass_theme_evidence_spec.spl` **7/7 PASS** (48.6s); `wm_glass_theme_host_simpleos_spec.spl` **6/7 PASS, 1 FAIL** (`simpleos-qemu-guest-not-executed-on-host-runner`, 43.2s) | `[TO BE FILLED BY INTEGRATOR]` |

### Wave 3 — P3 Locally Actionable (`2 TODOs + 2 Bugs`)

| # | Kind | ID / Slug | Prio | Lane | Current / Baseline State (2026-12-11) | Target Evidence / PR Receipt |
|---:|---|---|---:|---|---|---|
| 6 | TODO | `#74` (`native_backend_e2e_spec.spl:378`) | P3 | Lane 4 (`work/plan3-e2e-cargo-20261211`) | `read_elf_header` returns mock `[0x7f, 0x45, 0x4c, 0x46]` without reading real ELF64 `e_machine` (`EM_X86_64=62` / `EM_AARCH64=183`) | `[TO BE FILLED BY INTEGRATOR]` |
| 7 | TODO | `#75` (`llvm_backend_e2e_spec.spl:196`) | P3 | Lane 4 (`work/plan3-e2e-cargo-20261211`) | Minimal `MirModule` compilation test still TODO; `llc` detection + backend creation checked only | `[TO BE FILLED BY INTEGRATOR]` |
| 8 | Bug | `check_script_wiring_orphans_2026-08-01` | P3 | Lane 5 (measured) / Lane 4 | Live 2026-12-11: **2,198** tracked scripts (`2,196` checked); `578` direct basename hits in `86` workflows + `pre-commit`; transitive BFS = `990` invoked, `1,181` orphaned (`590` optout + `584` baseline + **7 NEW unwired** from PR #15980 -> `rc=1`) | `[TO BE FILLED BY INTEGRATOR]` |
| 9 | Bug | `simple_pipe_codebase_duplicate_scan_2026-08-24` | P3 | Lane 5 (inspected) / Lane 4 | Live 2026-12-11: `handle_simple_pipe_codebase` in `src/app/mcp/main_lazy_query_tools.spl:556` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577` still spawn `rg` + `query.spl` child; blocked on overflow-aware watcher + declaration index | `[TO BE FILLED BY INTEGRATOR]` |

### Wave 4 — Environment / Hardware / Stage-4 Gated Dispositions (`16 Bugs`)

All 16 Wave 4 rows are **honestly gated (NOT runnable to closure on headless `thor`)**. None may be closed without its required host, hardware, or Stage-4 Full CLI capability.

| # | Bug ID (`doc/08_tracking/bug/`) | Prio | Gating Bucket | Exact Missing Capability on `thor` | Exact Resume Command (when capability is provisioned) |
|---:|---|---:|---|---|---|
| 10 | `engine2d_vulkan_physical_display_8k_gate_2026-08-12` | P2 | `DISPLAY` / 8K physical display | `DISPLAY=<unset>`, no physical 8K display / WSI swapchain attached | `DISPLAY=:0 sh scripts/check/check-engine2d-vulkan-window-8k.shs` |
| 11 | `engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31` | P3 | `DISPLAY` / 8K physical display | `DISPLAY=<unset>`, headless Xvfb proxy cannot prove physical 8K swapchain presentation | `DISPLAY=:0 bin/simple test test/03_system/engine2d/vulkan_window_8k_spec.spl` |
| 12 | `baremetal_i686_no_real_firmware_boot_lane_2026-11-16` | P3 | `ovmf-ia32` | `/usr/share/OVMF` absent; `ovmf-ia32` (`OVMF32_CODE_4M.fd`) not installed | `sudo apt-get install ovmf-ia32 && PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-i686-uefi-qemu.shs` |
| 13 | `simpleos_physical_board_bringup_hardware_blocked_2026-08-11` | P3 | `mtools` + physical board | `mcopy` (`mtools`), `gdisk`, `dosfstools`, `grub-efi-amd64-bin` absent; no physical USB target board | `sudo apt-get install mtools gdisk dosfstools grub-efi-amd64-bin && sh scripts/check/check-simpleos-x86_64-board-usb-image.shs` |
| 14 | `simpleos_wm_lane_not_board_runnable_2026-08-08` | P2 | `mtools` + Stage-4 + `DISPLAY` | `mcopy` (`mtools`) absent; Stage-4 freestanding desktop ELF + live QEMU WM pixel/input capture pending | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-x86-64-wm-render-event-evidence.shs` |
| 15 | `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09` | P1 | `mtools` + Stage-3/4 LLVM x86_64 | `mcopy` (`mtools`) absent; Stage-3/4 LLVM x86_64 desktop build + QEMU rung (d) required | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-wm-fullscreen-evidence.shs` |
| 16 | `kv260_ps_bd_pl_clk0_unreachable_jtag_bringup_2026-07-24` | P2 | `GHDL` / KV260 hardware | `ghdl` absent; physical AMD Kria KV260 board (`0403:6011` FT4232H JTAG) not attached | `sh scripts/fpga/check_kv260_telnet_serial_system.shs` (on host with Vivado/XSDB + attached KV260) |
| 17 | `kv260_rv32_fabric_uart_not_routed_golden_is_sim_2026-07-25` | P2 | `GHDL` / KV260 hardware | `ghdl` absent; physical KV260 PMOD J2 / H12 UART fabric bitstream not attached | `bin/simple test test/03_system/app/hardware/feature/kv260_simpleos_boot_silicon_spec.spl` (on KV260 host) |
| 18 | `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | P3 | `GHDL` + Stage-4 CLI | `ghdl` absent (`vhdl_backend` elaboration unrunnable) and Stage-4 CLI (`#508/#882/#725`) pending | `sudo apt-get install ghdl && bin/simple test test/01_unit/compiler/backend/vhdl_backend_spec.spl` |
| 19 | `simpleos_riscv64_nvfs_root_board_blocked_2026-10-03` | P3 | `VisionFive2` board | Physical StarFive VisionFive 2 RISC-V64 board + Tigard/JTAG serial probe absent (QEMU `virt` passes) | `bin/simple test test/03_system/app/hardware/feature/riscv32_riscv64_fpga_simpleos_production_spec.spl` (with VisionFive 2 probe attached) |
| 20 | `macos_full_cli_gui_admission_process_proof_2026-07-27` | P3 | `macOS` host / ES signing | `thor` is Linux `aarch64`; no Darwin host and no Apple EndpointSecurity signing identity/entitlement | `sh scripts/check/check-macos-gui-es-admission.shs` (on code-signed macOS host; sibling `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` also macOS-gated) |
| 21 | `directx_gpu_text_deferred_no_windows_host_2026-09-06` | P3 | `Windows` host | `thor` is Linux `aarch64`; no Windows D3D11/DXGI host (`windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` also Windows-gated) | `bin/simple.exe test test/03_system/gpu_lane/directx_gpu_text_spec.spl` (on Windows D3D11 host) |
| 22 | `sosix_qemu_matrix_remaining_owners_2026-08-14` | P2 | `FreeBSD` media + `qemu-img`/`xorriso` | `qemu-img`, `xorriso`/`genisoimage`, and checksum-admitted FreeBSD 14.4 `qcow2` media absent on `thor` | `sh scripts/qemu/simple-freebsd-media.shs --check && sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke` (after provisioning `qemu-img`, `xorriso`, and FreeBSD 14.4 media) |
| 23 | `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22` | P1 | Stage-4 Full CLI (`#508/#882/#725`) | No admitted non-hand-linked Stage-4 Full CLI (`#508/#882/#725`); sibling `retained_manual_system_link_old_seed_abi_2026_10_25` also gated | `sh scripts/bootstrap/build-phase3-phase4.shs --phase=all` + `sh scripts/bootstrap/bootstrap-phase-verification.shs --phase=stage4` |
| 24 | `resource_borrow_pinning_not_enforced_2026-08-07` | P2 | `resource` `WP-B..H` + Stage-4 native | `55.borrow` static specs pass (20/20), but architectural call-scoped runtime pinning (`WP-G` runtime half) + Stage-4 native execution pending | `bin/simple test test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl` (with Stage-4 CLI & runtime pinning) |
| 25 | `resource_decl_and_sffi_attribute_not_parsed_2026-08-07` | P2 | `resource` `WP-B..H` | Structural parser/SFFI attribute pipeline across `WP-B..H` incomplete (`resource_sffi_pilot_spec.spl` still structural RED) | `bin/simple test test/01_unit/compiler/resource/resource_sffi_pilot_spec.spl` |

> **Sibling cross-references retained (not duplicated as extra rows):** `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` (covered by Row 20 macOS host gate), `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (covered by Row 21 Windows host gate), `draw_ir_8k_native_evidence_blocked_2026-08-12` (covered by Rows 10–11 `DISPLAY` / Stage-4 8K gates), and `retained_manual_system_link_old_seed_abi_2026_10_25` (covered by Row 23 Stage-4 Full CLI gate).
