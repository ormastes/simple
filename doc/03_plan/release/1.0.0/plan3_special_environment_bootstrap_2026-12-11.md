# Plan 3: Special Environment & Bootstrap Gap Closure (`2026-12-11`)

- **Date:** 2026-12-11
- **Pinned Base:** `7dfdc5d890b` (`origin/release/1.0.0`); integration branch rebased on `origin/release/1.0.0` @ `b68f6670075`
- **Companion Design:** [release_1_0_0_plan3_next_wave_design_2026-12-11.md](../../../05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md)
- **Feature Expert Skill:** [doc/00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md](../../../00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md)
- **SPipe State:** [.spipe/plan3_special_env_bootstrap/state.md](../../../../.spipe/plan3_special_env_bootstrap/state.md)

Plan 3 partitions the 25 open unreserved special-environment, toolchain, verification, and hardware-gated items (**5 TODOs + 20 Bugs**) into four execution waves:
- **Wave 1 (2 P1 TODOs):** `#759` and `#913` executed first in parallel with Stage-3 native AOT probes and differentiating unit/integration specs.
- **Wave 2 (1 P2 TODO + 2 P2 Bugs):** Locally actionable P2 items (`simpleos_ssp_codegen_feature_lag_2026-06-28`, `cargo_test_lib_129_failures_triage_2026-08-10`, `#501`).
- **Wave 3 (2 P3 TODOs + 2 P3 Bugs):** Locally actionable P3 items (`#74`, `#75`, `check_script_wiring_orphans_2026-08-01`, `simple_pipe_codebase_duplicate_scan_2026-08-24`).
- **Wave 4 (16 Bugs):** Explicitly environment-, hardware-, or Stage-4-Full-CLI-gated dispositions with exact missing capability probes and deterministic resume commands.

---

## 1. Host Inventory & Capability Matrix (`thor`, 2026-12-11)

Measured directly on `thor` against `/home/yoon/dev/simple` and isolated worktrees (with `SIMPLE_LIB=<wt>/src` for worktree spec execution):

| Subsystem / Capability | Status on `thor` | Exact Measured Identity / Version / Path | Notes / Routing |
|---|---|---|---|
| **OS / Kernel / Arch** | Present | `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug 6 21:56:04 PDT 2026 aarch64` | Native `aarch64-unknown-linux-gnu` host |
| **Pure-Simple Stage-3 CLI (`bin/simple`)** | Present in root repo only | `/home/yoon/dev/simple/bin/simple` -> `release/aarch64-unknown-linux-gnu/simple-runtime`; SHA-256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`; `simple-bootstrap 1.0.0-rc.1` | Untracked binary (`native-build`, `compile --format=smf`); lacks `test`/`run`. Stage-4 Full CLI (`#508/#882/#725`) still pending |
| **Rust Bootstrap Seed (`bin/local/simple`)** | Present in root repo only | `/home/yoon/dev/simple/bin/local/simple`; SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`; `Simple Language v1.0.0-rc.1` (`build-commit: f900ca27a82fe7ca37cef599929993d332a80319`) | Bootstrap/diagnostic interpreter fallback (`--mode=interpreter`). Never substitute for Stage-3/4 native proof |
| **LLVM 23 (`llc`, `clang-23`, `lld`)** | Present outside default `$PATH` | `/usr/lib/llvm-23/bin/{llc,clang,clang-23,lld,ld.lld,FileCheck}` (with `/usr/bin/clang-23` symlinked) | Prepend `/usr/lib/llvm-23/bin` to `PATH` for `llc` object compilation (`llvm_backend_e2e_spec.spl`) |
| **SimpleOS Clang-18 / LLD-18 Toolchain** | Present outside default `$PATH` | `/home/yoon/.local/simpleos-tools/bin/`: `clang-18` (`Ubuntu clang version 18.1.3 (1ubuntu1)`, target `aarch64-unknown-linux-gnu`), `ld.lld-18` (`Ubuntu LLD 18.1.3`), `llvm-{ar,nm,objcopy,objdump,readelf}` | Prepend `/home/yoon/.local/simpleos-tools/bin` to `PATH` for SimpleOS SSP / ELF probes |
| **QEMU System Emulators** | Present outside default `$PATH` | `/home/yoon/.local/simpleos-tools/bin/qemu-system-{aarch64,arm,i386,riscv32,riscv64,x86_64}` — all `QEMU emulator version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.20)` | System emulators present; disk/ISO helpers (`qemu-img`, `xorriso`, `genisoimage`, `mcopy`) absent |
| **Host C / Rust Toolchain** | Present | `/usr/bin/gcc` (`13.3.0`), `rustc` (`1.100.0-nightly 574ff7d98`), `cargo` | Host C/Rust `--lib` & SFFI `.so` probes |
| **Vulkan GPU** | Headless GPU present | `vulkaninfo --summary`: `Vulkan Instance Version: 1.4.321`; `GPU0: NVIDIA Thor` (`apiVersion 1.4.329`, `driverVersion 595.78.0.0`, `vendorID 0x10de`, `deviceID 0x2b00`) | Compute/headless Vulkan available; WSI display surface unavailable |
| **Display Server (`DISPLAY`)** | **Absent** | `DISPLAY=<unset>` (`vulkaninfo`: `'DISPLAY' environment variable not set... skipping surface info`) | Blocks physical 8K display / live WSI window capture & glyph-oracle calibration |
| **Firmware (`ovmf-ia32`)** | **Absent** | `/usr/share/OVMF` and `/usr/share/ovmf` do not exist (`QEMU_EFI.fd` exists only for aarch64) | Blocks 32-bit x86 UEFI firmware boot (`OVMF32_CODE_4M.fd`) |
| **FAT Image Tools (`mtools`)** | **Absent** | `which mcopy` -> not found | Blocks SimpleOS FAT ESP image inspection/staging (`mcopy`) |
| **QEMU Disk / ISO Tools** | **Absent** | `which qemu-img xorriso genisoimage` -> not found | Blocks `check-freebsd-bootstrap-qemu.shs --smoke` & cloud-init ISO generation |
| **HDL Simulator / FPGA / Boards** | **Absent** | `which ghdl` -> not found; no KV260 / VisionFive 2 hardware attached | Blocks GHDL RTL simulation, KV260 silicon, and VisionFive 2 board bringup |
| **Foreign OS Hosts** | **Absent** | `thor` is Linux `aarch64` only | Blocks macOS host / Apple EndpointSecurity signing and Windows path-duality hosts |

---

## 2. Live 2026-12-11 Baseline Measurements (Waves 2–3)

### 2.1 TODO 501 — WM Glass Theme Host & SimpleOS Evidence
Run with `SIMPLE_LIB=<wt>/src /home/yoon/dev/simple/bin/local/simple test --mode=interpreter`:
- `test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl`: `7 total, 7 passed, 0 failed` (`Duration: 48602ms`, exit `0`).
- `test/03_system/app/simple_wm/feature/wm_glass_theme_host_simpleos_spec.spl`: `7 total, 6 passed, 1 failed` (`Duration: 43224ms`, exit `1`); fails closed on `simpleos-qemu-guest-not-executed-on-host-runner`.

### 2.2 `check_script_wiring_orphans_2026-08-01` — Live Script & Wiring Census
Reproduced at `7dfdc5d890b` using tracked `git ls-files`, `/usr/bin/grep -h -F -o`, and `sh scripts/check/check-guard-wiring.shs`:
- Tracked scripts (`scripts/check/`, `scripts/audit/`, `scripts/check-*.shs`): **2,198** (`1,804` `scripts/check/` + `389` `scripts/audit/` + `5` `scripts/check-*.shs`).
- Direct `/usr/bin/grep` basename hits across `86` `.github/workflows/*.yml` + `scripts/hooks/pre-commit`: **575** / **7** / **578** union (`1,618` unreferenced directly).
- `check-guard-wiring.shs`: selftest `45/45`; `guard_total=2196`, `guard_invoked=990`, `guard_orphaned=1181` (`590` opted out + `584` baselined + `7` NEW unwired from PR #15980 -> `guard_wiring_ok=false`, exit `1`).

### 2.3 `simple_pipe_codebase_duplicate_scan_2026-08-24` — Live Source Inspection
`handle_simple_pipe_codebase` remains duplicated in `src/app/mcp/main_lazy_query_tools.spl:556` (called `:449`) and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577` (called `:483`), executing `_simple_pipe_search_text` (`rg`) + `_simple_pipe_workspace_symbols` (spawning `query.spl`) + optional `_simple_pipe_context_sql_query`.

---

## 3. Complete 25-Row Plan 3 Work Register (`5 TODOs + 20 Bugs`)

### Wave 1 — P1 Locally Actionable (`2 TODOs`)

| # | Kind | ID / Slug | Prio | Owner Lane | 2026-12-11 Verified Execution & Status |
|---:|---|---|---:|---|---|
| 1 | TODO | `759` (`remaining-safe-array-codegen`) | P1 | Lane 2 (`94a60a2acb2`) | **OPEN (P1)**: Added 5 differentiating checked-byte BCE unit cases in `test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl` (`19/19 PASS`; `llvm_bounds_guard_spec` `2/2`; `mir_interp_bounds_check_spec` `6/6`). Natively built `checked_array_loop` (`74,920` B, SHA `0b4c15d3db4e6ad94334fec5d28b40abec1a89e82c8f9407121d1f7c7a8c15e2`) with Stage-3 `bin/simple` (`ffd2e436...`) and passed all 21 mode checks (`read`, `grow`, `alias-grow`, `replace`, `oob`, `extreme-*`, `negative`, `word-oob`, `word-negative`, missing/unknown). Full admitted Stage-4 `compiler_checked_array_loop_spec` and paired A03/A11 timing still await `#725`. |
| 2 | TODO | `913` (`sffi_receipt_binding_linux_e2e`) | P1 | Lane 1 (`eee50b33c16`) | **OPEN (P1)**: Added live post-retire `E-SFFI-021` checks to `sffi_receipt_handle_binding_integration_spec.spl` and `sffi_receipt_binding_linux_e2e_probe.spl`. Built `sffi_e2e_probe` (SHA `c6fc6df5765476ed83707286ff860f5f8444439ea2268cc0822a14946b50bd40`) via Stage-3 `bin/simple native-build` against `libprobe.so` (`fef1050a4c7f...`): `SFFI_RECEIPT_BINDING_LINUX_E2E: failures=0` (exit `0`). Diagnostic seed specs: `7/7`, `3/3`, `2/2`, `13/13` PASS. Native Stage-4 `simple test` CLI execution of the 4 `_spec.spl` files still awaits `#508/#882`. |

### Wave 2 — P2 Locally Actionable (`1 TODO + 2 Bugs`)

| # | Kind | ID / Slug | Prio | Owner Lane | 2026-12-11 Verified Execution & Status |
|---:|---|---|---:|---|---|
| 3 | Bug | `simpleos_ssp_codegen_feature_lag_2026-06-28` | P2 | Lane 3 (`67cbeb92075`) | **fix-implemented-verification-pending**: Wired `CraneliftSimpleOsSspPolicy` and fail-closed `E-BACKEND-CRANELIFT-SSP` guard in `cranelift_codegen_adapter.spl`; added 3 policy/refusal blocks in `simpleos_ssp_codegen_spec.spl` (`8/8 PASS`; `native_hardening_spec` `7/7`; `hardening_preset_policy_spec` `12/12`; Cranelift neighbor specs `5/5`, `11/11`, `8/8`, `8/8` PASS; `direct-env-runtime-guard` PASS). Clang-18 `-fstack-protector-strong` probe verified `__stack_chk_guard`/`__stack_chk_fail`. Guest runtime fault-path execution awaits SimpleOS QEMU/board link artifacts. |
| 4 | Bug | `cargo_test_lib_129_failures_triage_2026-08-10` | P2 | Lane 4 (`d813baefc16`) + Integrator | **OPEN (P2)**: Targeted `cargo test -p simple-compiler --lib -j 4 -- opens_a_real_root primitive_field_method_call_is_builtin_qualified` passed **2/2 (`0 failed`, `5,975 filtered out`, `0.01s`, exit `0`)** on `thor` (`aarch64` Linux); `pipeline::native_project` remains open. |
| 5 | TODO | `501` (`wm_glass_theme_host_simpleos_spec`) | P2 | Lane 5 (measured) | **OPEN (P2)**: Live 2026-12-11 on `thor`: `wm_glass_theme_evidence_spec.spl` **7/7 PASS**; `wm_glass_theme_host_simpleos_spec.spl` **6/7 PASS, 1 FAIL** failing closed on `simpleos-qemu-guest-not-executed-on-host-runner`. |

### Wave 3 — P3 Locally Actionable (`2 TODOs + 2 Bugs`)

| # | Kind | ID / Slug | Prio | Owner Lane | 2026-12-11 Verified Execution & Status |
|---:|---|---|---:|---|---|
| 6 | TODO | `74` (`native_backend_e2e_spec.spl:378`) | P3 | Lane 4 (`d813baefc16`) | **CLOSED (verified)**: Replaced mock `read_elf_header` with real binary `file_read_bytes` reader + `elf_machine_le16` checking ELF magic `[0x7f, 0x45, 0x4c, 0x46]` and `e_machine == 62` (`EM_X86_64`). `native_backend_e2e_spec.spl`: **12/12 PASS** (exit `0`, `--mode=interpreter`). |
| 7 | TODO | `75` (`llvm_backend_e2e_spec.spl:196`) | P3 | Lane 4 (`d813baefc16`) + Integrator (`llvm_backend.spl`) | **CLOSED (verified)**: Implemented `make_minimal_llvm_mir_module()`, fixed stale `x86-64-v1` assertion, and fixed `LlvmBackend.compile_module` IR header ordering (`src/compiler/70.backend/backend/llvm_backend.spl`: removed prepended `runtime_decls` before `source_filename`). Verified with `PATH="/usr/lib/llvm-23/bin:$PATH"`: **27/27 PASS, 0 failed, 0 skipped** (exit `0`, `--mode=interpreter`, real `llc`/`clang-23` object emission). |
| 8 | Bug | `check_script_wiring_orphans_2026-08-01` | P3 | Lane 5 (measured) | **OPEN (P3)**: Re-measured at `7dfdc5d890b`: `2,198` tracked scripts (`2,196` checked), `578` direct grep hits across `86` workflows + `pre-commit`; `check-guard-wiring.shs` reports `990` invoked, `1,181` orphaned (`590` opt-out + `584` baselined + `7` NEW unwired from PR #15980 -> exit `1`). Remediation design in companion design doc §4.2. |
| 9 | Bug | `simple_pipe_codebase_duplicate_scan_2026-08-24` | P3 | Lane 5 (inspected) | **OPEN (P3)**: Confirmed duplicate `handle_simple_pipe_codebase` in `src/app/mcp/main_lazy_query_tools.spl:556` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577`; unified declaration index + overflow-aware watcher design in companion design doc §4.3. |

### Wave 4 — Environment / Hardware / Stage-4 Gated Dispositions (`16 Bugs`)

All 16 Wave 4 rows are **honestly gated** (not closable on headless `thor` without the listed external host, hardware, or upstream dependency).

| # | Bug ID (`doc/08_tracking/bug/`) | Prio | Gating Bucket | Exact Missing Capability / Upstream Blocker | Exact Resume Command |
|---:|---|---:|---|---|---|
| 10 | `comment_cheat_absent_capabilities_2026-08-10` | P2 | `arm64` EL0 kernel concurrency | Kernel feature (`src/os/kernel/arch/arm64/user_entry.spl:68-69`: PID-keyed EL0 handoffs & nested resume frames unimplemented) | `bin/simple test test/03_system/os/kernel/arm64/el0_handoff_spec.spl` (after kernel EL0 concurrency impl) |
| 11 | `engine2d_vulkan_physical_display_8k_gate_2026-08-12` | P2 | `DISPLAY` / 8K physical display | `DISPLAY=<unset>` on headless `thor`; no physical 8K WSI display attached | `DISPLAY=:0 ENGINE2D_VULKAN_PHYSICAL=1 sh scripts/check/check-engine2d-vulkan-window-8k.shs` |
| 12 | `fs_exec_ring3_fork_unreachable_spawnwait_2026-08-06` | P2 | SimpleOS x86_64 kernel + Stage-4 | `x86_64_fs_exec_ring3.spl:311` bypasses scheduler `Task` creation; in-guest QEMU ELF/Clang payload verification blocked | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-x86-64-fs-exec.shs` |
| 13 | `hosted_wm_glyph_oracle_uncalibratable_2026-08-01` | P2 | `DISPLAY` / X11 + Stage-4 native | `DISPLAY=<unset>`, `GLYPH_RGB_SHA256=pending` at `check-linux-hosted-wm-live-window-evidence.shs:18` requires live X11 capture on x86_64 | `DISPLAY=:0 sh scripts/check/check-linux-hosted-wm-live-window-evidence.shs` |
| 14 | `resource_decl_and_sffi_attribute_not_parsed_2026-08-07` | P2 | `resource` `WP-B..H` + Stage-3/4 | Rust seed parser rejects soft keyword `resource` (`resource_sffi_pilot_spec.spl` stays RED until Stage-3/4 spec runner + `WP-B..H` complete) | `bin/simple test test/01_unit/compiler/resource/resource_sffi_pilot_spec.spl` (on Stage-4 CLI) |
| 15 | `simpleos_in_guest_toolchain_execution` | P2 | SimpleOS QEMU guest + `mtools` | `mcopy` absent; standalone guest compiler payloads & live kernel exec control transfer unimplemented | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-in-guest-toolchain.shs` |
| 16 | `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14` | P2 | Stage-4 CLI + SimpleOS x86_64 + `mtools` | 6 named blockers (`B-HOST-CLI`, `B-TARGET-SIMPLE`, `B-GUEST-LLD`, `B-IMAGE`, `B-DESKTOP-LIVE`, `B-PHYSICAL`) + `mtools` absent | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-toolchain-desktop-boot.shs` |
| 17 | `simpleos_wm_lane_not_board_runnable_2026-08-08` | P2 | `mtools` + Stage-4 + QEMU WM media | `mcopy` (`mtools`) absent; no bootable SimpleOS WM disk image/ELF staged yet | `PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-simpleos-x86-64-wm-render-event-evidence.shs` |
| 18 | `sosix_qemu_matrix_remaining_owners_2026-08-14` | P2 | FreeBSD/macOS/Windows + `qemu-img`/`xorriso` + Stage-4 | `qemu-img`, `xorriso`/`genisoimage`, FreeBSD 14.4 media, Darwin/Windows hosts, and admitted Stage-4 CLI absent | `sh scripts/qemu/simple-freebsd-media.shs --check && sh scripts/check/check-sosix-qemu-matrix.shs --all-guests --run` |
| 19 | `baremetal_i686_no_real_firmware_boot_lane_2026-11-16` | P3 | `ovmf-ia32` | `/usr/share/OVMF` (`OVMF32_CODE_4M.fd`) & `i386-unknown-windows` EFI stub absent; residual `fw_xc` boot + board run open | `sudo apt-get install ovmf-ia32 && PATH="/home/yoon/.local/simpleos-tools/bin:$PATH" sh scripts/check/check-baremetal-efi-boot.shs --arch i686` |
| 20 | `macos_full_cli_gui_admission_process_proof_2026-07-27` | P3 | `macOS` host / ES signing | `thor` is Linux `aarch64`; no Darwin host or Apple EndpointSecurity signing identity | `sh scripts/check/check-macos-gui-es-admission.shs` (on code-signed macOS arm64 host) |
| 21 | `rv32_exec_core_no_external_debug_ports_2026-07-22` | P3 | `GHDL` / KV260 hardware | `ghdl` and physical KV260 JTAG absent; RTL Gaps 1–3 already implemented in `rv32_exec_core.vhd`, awaiting GHDL/OpenOCD+GDB/KV260 | `ghdl -a ... && ./tb_hart_integration` (on GHDL / KV260 host) |
| 22 | `simpleos_physical_board_bringup_hardware_blocked_2026-08-11` | P3 | `mtools` + physical board | `mtools` absent and no physical SimpleOS target board attached | `sudo apt-get install mtools && sh scripts/check/check-simpleos-x86_64-board-usb-image.shs` |
| 23 | `simpleos_riscv64_nvfs_root_board_blocked_2026-10-03` | P3 | `VisionFive 2` board | Physical StarFive VisionFive 2 RISC-V64 board + serial/JTAG probe absent (QEMU `virt` passes) | `bin/simple test test/03_system/app/hardware/feature/riscv32_riscv64_fpga_simpleos_production_spec.spl` (with VF2 probe) |
| 24 | `simpleos_vulkan_board_gap_venus_is_qemu_only` | P3 | Native board KMS/DRM + Vulkan driver | Architectural: Venus is QEMU `virtio-gpu` command forwarding only; no native board KMS/DRM + GPU Vulkan driver exists | Native KMS/DRM + board GPU Vulkan driver implementation (design in `ws_e_vulkan_detail.md`) |
| 25 | `windows_path_duality_native_vs_shell_tmp_2026-09-18` | P3 | `Windows` host | `thor` is Linux `aarch64`; requires Git-Bash/MSYS vs Win32 native `/tmp` path-boundary unification & verification on Windows | `bin/simple.exe test test/01_unit/app/duplicate_check/cache_spec.spl` (on Windows host) |
