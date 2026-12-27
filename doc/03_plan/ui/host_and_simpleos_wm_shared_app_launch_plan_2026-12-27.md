# Carbon Shared Host WM <-> SimpleOS WM App Launch Unification Plan via SOSIX (2026-12-27)

- **Date:** 2026-12-27
- **Target Branch:** `ormastes/simple` `release/1.0.0` (with lockstep forward-port to `ormastes/simple-os` `main` carrying `Allow-Frozen-Legacy-Update: simple-os`)
- **Canonical Plan Path:** `doc/03_plan/ui/host_and_simpleos_wm_shared_app_launch_plan_2026-12-27.md`
- **Audited Base Commits:**
  - `origin/release/1.0.0` (`91e8afed059`, including PR `#21567` / `575f901fd75` Waves A–D zero-diff WM unification, PR `#21605` / `426bdc76eb6` SOSIX `share_notify_provider.spl` + fence deadline expiry, Wave C3 `wm_desktop_live.spl` 69-LOC thin launcher, and PR `#21634` real Simple Browser & 10-Dock app wiring on Host WM)
- **Upstream Architecture Authorities:**
  - `doc/03_plan/ui/host_and_simpleos_wm_sosix_zero_diff_unification_plan_2026-12-27.md` (PR `#21549` / `#21567` / `#21605`)
  - `doc/04_architecture/ui/simple_web_to_simple_2d_layering_2026-12-27.md` (PR `#21539` — `Simple Web -> Simple 2D ONLY -> {vulkan, metal, cpu, simd}`)
  - `doc/05_design/ui/host_wm_real_app_launch_and_browser_wiring_2026-12-27.md` (PR `#21634` / `91e8afed059`)

> [!IMPORTANT]
> **Architectural Mandate:** *"app launch host wm, simple os wm should do through sosix."*  
> Both Host WM (`macOS` / `Linux` / `Windows` / `*BSD`) and SimpleOS WM (`x86_64` / `arm64` / `riscv64`) MUST execute **one single shared launcher state machine, SCI catalog/manifest projection, shortcut dispatcher, process/window lifecycle tracker, and `SimpleAppLaunchV1` byte-arena consumer (`src/os/services/launcher/*`)**, routing **100% of process spawn, signal, liveness probe, executable size/existence/prefetch, and IPC port effects through SOSIX (`src/os/sosix/*`)**. No ad-hoc launcher-only platform provider outside SOSIX is permitted, and the duplicated 583-line `src/os/services/launcher/host_launcher_service.spl` fork introduced in PR `#21634` is **deleted in full (`-583` LOC)** while Wave C3's 69-LOC thin `src/app/liquid_showcase/wm_desktop_live.spl` launcher remains strictly `<= 80` code lines.

---

## 1. Duplication & Baremetal Boundary Inventory (`91e8afed059`)

### 1.1 Exact Baseline File & LOC Audit

| File Path | Baseline LOC (`91e8afed059`) | Current Role & State Ownership | Baremetal / Non-SOSIX Coupling or Duplication Defect |
|---|---:|---|---|
| `src/os/services/launcher/launcher.spl` | `858` | Public launcher service hub: `launcher_init` (15 seeded apps), `launcher_register`, `launcher_launch`, `launcher_prefetch_app_path`, `launcher_shortcut_dispatch`, `launcher_terminate`, `launcher_poll_processes`, `launcher_note_window_{opened,closed}`, `launcher_start` | Imports `os.userlib.syscall_raw.{syscall}`, `os.kernel.process_compat.{posix_spawn_with_args, posix_kill}`, `os.userlib.process.{spawn, get_task_info}`, `os.kernel.loader.app_registry.{app_registry_cached_bytes, app_registry_cache_bytes}`, `os.services.vfs.vfs_init.{g_vfs_read_executable_bytes}` |
| `src/os/services/launcher/launcher_registry.spl` | `940` | Sole owner of fixed-size baremetal tables (`app_*[32]`, `process_*[64]`, `scoped_*_v1[32]`), `_launcher_spawn_under_recipe`, `launcher_launch_path_with_args`, `launcher_open_path`, `_size_refusal` | Imports `os.kernel.loader.kernel_start.{kernel_start_program}` (pulls `rt_x86_kernel_start`), `os.kernel.loader.spawn_recipes`, `os.kernel.loader.artifact_manifest` (pulls `spawn_authority` -> `extern fn serial_println`), `os.kernel.log.klog_api.{log_raw_println}`, `os.services.vfs.vfs_boot_state.{vfs_get_manager}` (pulls NVMe/PCI/MMIO/`mutex_raw_create`/`serial_println`), plus dead unused imports (`syscall`, `posix_kill`, `spawn`, `get_task_info`, `g_vfs_read_file_text`) |
| `src/os/services/launcher/launcher_app_launch_consumer.spl` | `212` | SCI `SimpleAppLaunchV1` byte-arena consumer (`launcher_prepare_composition_app_launch_v1`, `launcher_validate_app_launch_arena_v1`, `launcher_consume_app_launch_arena_v1`, `launcher_dispatch_composition_app_v1`) | Imports `os.kernel.loader.artifact_manifest.{...}` and `os.kernel.loader.spawn_recipes.{SPAWN_RECIPE_APP_LAUNCHER, spawn_recipe_exec_prefix}` (transitively pulling `spawn_authority.spl:48` `extern fn serial_println`) |
| `src/os/services/launcher/launcher_composition.spl` | `179` | SCI image decoder & capability projector (`launcher_load_composition_bytes_v1`, `_launcher_commit_composition_v1`) | Imports `os.kernel.loader.artifact_manifest.{...}` (same transitive `spawn_authority` -> `serial_println` link hazard) |
| `src/os/services/launcher/launcher_catalog_projection.spl` | `310` | Atomic SCI catalog replacement & live PID slot migration (`composition_owned_*_v1[32]`, `launcher_replace_composition_catalog_v1`) | **Clean pure logic (`0` kernel/VFS imports)** — bypassed on Host in PR `#21634` only because `launcher_registry.spl` pulled baremetal modules |
| `src/os/services/launcher/launcher_association_registry.spl` | `81` | Authoritative SCI file-extension association table (`association_*_v1[64]`) | **Clean pure logic (`0` imports)** |
| `src/os/services/launcher/launcher_identity.spl` | `97` | Pure `/sys/apps/*` & FAT32 8.3 alias canonicalizer (`text_has_prefix`, `canonical_sys_app_name`, `canonical_sys_app_identity`) | **Clean pure logic (`0` imports)** |
| `src/os/services/launcher/launcher_path_helpers.spl` | `34` | `launcher_path_exists(path)` | Imports `os.services.vfs.vfs_init.{g_vfs_file_size}` (pulls full VFS/NVMe/FAT32 boot graph) + raw `extern fn rt_file_exists(path: text) -> bool` |
| `src/os/services/launcher/launcher_app_launch_wire.spl` | `263` | Fixed-header `SimpleAppLaunchV1` (`32 B`) arena encoder/decoder | **Clean pure wire codec** (`std.nogc_sync_mut.composition.types` + `rt_bytes_to_text`/`rt_text_to_bytes`) |
| `src/os/services/launcher/program_provider.spl` | `110` | Cooperative round-robin turn/launch table (`program_provider_install`, `program_provider_turn`) | Ad-hoc callback list predating `os.sosix.process_launch_provider_v1`; PR `#21634` added `program_provider_install_host` outside SOSIX |
| `src/os/services/launcher/host_launcher_service.spl` | **`583`** | **100% duplicated Host copy** of `app_*[32]`, `process_*[64]`, `composition_owned_*[32]`, 15 seeded apps, `launcher_init`, `launcher_launch*`, `launcher_replace_composition_catalog_v1`, `launcher_dispatch_composition_app_v1`, `launcher_note_window_*`, `launcher_terminate`, `launcher_poll_processes` | **P0 Duplication Debt (`583` LOC):** drifts from `launcher_catalog_projection.spl` (omits live-PID slot migration on reload) and `launcher_app_launch_consumer.spl` (omits `SimpleArtifactManifest` & scoped-capability word enforcement) |
| `src/os/desktop/shell.spl` (+ `_DesktopShell/*.spl`) | `3,250` *(498+2,752)* | Unified `DesktopShell`: `_sync_launcher_registry_with_manifests`, `launch_app`, `materialize_process_launch`, `reconcile_dead_process_windows`, `launcher_open_path` | Decoupled from `klog_api`/`syscall_raw`/`g_vfs_*` via `shell_sosix_provider.spl` (`140` LOC), now sharing catalog sync & launch-to-window binding with Host WM via `wm_app_launch_coordinator.spl` |
| `src/app/liquid_showcase/wm_real_app_launcher.spl` | `1,507` | Host WM 10-Dock catalog (`WmAppLaunchSpec`), `_host_provider_spawn_with_args`, `HostSimpleBrowserSession`, `HostWmAppRuntime` (`launch_dock_slot`, `close_dock_slot`, `poll`) | Imported `host_launcher_service` instead of `os.services.launcher.*`; used ad-hoc `_host_provider_*` callbacks instead of dispatching `ProcessLaunchSpecV1` through `os.sosix.process_launch_provider_v1` |
| `src/app/liquid_showcase/wm_desktop_live.spl` | `69` | Wave C3 thin launcher delegating directly to `os.desktop.wm_main` (`wm_unified_boot`) and `DesktopShell` | Already unified in Wave C3 (`<= 80` code lines enforced by `wm-single-codebase-guard.shs`); kept thin & untouched |
| `src/os/sosix/process_launch_provider_v1.spl` | `56` | Pure SOSIX `ProcessLaunchSpecV1` planner & capability-checked dispatcher (`SosixProcessLaunchPlanV1`, `sosix_process_launch_plan_v1`, `sosix_process_launch_dispatch_v1`) | Canonical SOSIX process-launch gate now wired into `os.services.launcher.*` for both Host WM and SimpleOS WM |

### 1.2 Exact Root Cause of the PR `#21634` Fork

In Simple's default `file -> obj` native build (`--entry-closure`), **every static `use` edge in the reachable module graph is compiled and linked**. Even if a baremetal call site is skipped at runtime via `if provided != -38: return provided`, a static `use` of `kernel_start`, `vfs_init`, `vfs_boot_state`, or `artifact_manifest` inside `src/os/services/launcher/*.spl` pulls unresolved baremetal symbols (`rt_x86_kernel_start`, `c_fat32_read_path*`, `mmio_read32*`, `spl_mutex_create`, `serial_println`, `syscall`) into Host WM builds.

Applying the `ps2_port_provider.spl` (`575f901fd75`) **zero-kernel-import SOSIX hub + OS backend registration** pattern inside `src/os/sosix/*` eliminates every link blocker and lets Host WM and SimpleOS WM execute the **exact same `src/os/services/launcher/*.spl` files**.

---

## 2. Exact SOSIX Provider Seam Design & Freestanding Sized-Array Rules

### 2.1 End-to-End SOSIX App Launch Topology

```mermaid
flowchart TD
    subgraph WMC["Unified WM & Host Showcase Callers (0 OS Branches in Launch State Machine)"]
        DS["DesktopShell + wm_desktop_live.spl (shell.spl, wm_main.spl)"]
        HR["HostWmAppRuntime (src/app/liquid_showcase/wm_real_app_launcher.spl)"]
        CAT["Shared WM App Catalog & Lifecycle Coordinator (src/os/desktop/wm_app_launch_coordinator.spl)"]
    end

    subgraph LCH["Single Shared Launcher Service (src/os/services/launcher/* - Imports ONLY os.sosix.*)"]
        LH["launcher.spl (15 seeded apps, shortcuts, window counts, poll, terminate, prefetch)"]
        LR["launcher_registry.spl (Sole owner of app_*[32], process_*[64], scoped_*_v1[32])"]
        LC["launcher_app_launch_consumer.spl + launcher_app_launch_wire.spl (SimpleAppLaunchV1 arena)"]
        LP["launcher_catalog_projection.spl + launcher_composition.spl + launcher_association_registry.spl"]
        LI["launcher_identity.spl + launcher_path_helpers.spl + primary_tool_artifact_gate.spl"]
    end

    subgraph SX["Pure SOSIX Process-Launch & Policy Seam (src/os/sosix/* - ZERO os.kernel.* / vfs_init Imports)"]
        PLP["process_launch_provider_v1.spl (SosixProcessLaunchPlanV1, sosix_process_launch_plan_v1, sosix_process_launch_dispatch_v1)"]
        PLR["process_launch_runtime_v1.spl (Live SosixCapabilityRef + spawn/signal/probe/turn/stat/exists/prefetch/ipc hooks)"]
        LMP["launch_manifest_policy_v1.spl (Pure SimpleArtifactManifest + ManifestScopedCapabilityV1 + recipe scope)"]
    end

    subgraph OSB["OS-Specific Backends Behind SOSIX (Registered at Boot Composition Roots Only)"]
        SOS["SimpleOS SOSIX Backend (src/os/sosix/simpleos_process_launch_backend.spl -> kernel_start_program, sosix/process.spl, VFS, syscall)"]
        HST["Host SOSIX Adapter (src/os/sosix/host/host_process_launch_adapter.spl -> process_ops child spawn + synthetic >=0x40001000 sessions)"]
    end

    DS --> CAT
    HR --> CAT
    CAT --> LH
    CAT --> LC
    CAT --> LP
    LH --> LR
    LC --> LR
    LP --> LR
    LR --> LI

    LH --> PLR
    LR --> PLR
    LI --> PLR
    LC --> LMP
    LP --> LMP
    LR --> LMP
    PLR --> PLP

    SOS -. "sosix_simpleos_process_launch_install()" .-> PLR
    HST -. "sosix_host_process_launch_install()" .-> PLR
```

### 2.2 Freestanding Cranelift / LLVM Sized-Array & State Ownership Rules (MANDATORY)

1. **Zero Cross-Module Fixed-Size Array (`[T; N]`) Boundaries:**
   - `src/os/services/launcher/launcher_registry.spl` remains the **sole storage owner** of `app_name..app_active` (`[T; 32]`), `process_pid..process_active` (`[T; 64]`), and `scoped_*_v1` (`[T; 32]`).
   - `launcher_association_registry.spl` remains the sole owner of `association_*_v1` (`[text; 64]`); `launcher_catalog_projection.spl` remains the sole owner of `composition_owned_*_v1` (`[text; 32]`).
   - Never pass or return `[T; N]` across module boundaries.
2. **Function-Pointer Callback Slots (`fn(...) -> ...`) Instead of Trait Objects:**
   - `src/os/sosix/process_launch_runtime_v1.spl` uses module-level `var _fn: fn(...) -> ... = _default_*` slots initialized to pure default free functions (`ps2_port_provider.spl` / `share_notify_provider.spl` pattern).
3. **No Module-Level Struct / Dynamic-Vector `val` Initializers on Freestanding Paths:**
   - Capability handles in `process_launch_runtime_v1.spl` are stored in plain `u32` scalar globals (`_service_slot`, `_service_generation`) wrapped by `sosix_process_launch_service_cap_v1() -> SosixCapabilityRef`.
4. **Canonical Synthetic vs. Process-Backed PID Partition (`0x40000000`):**
   - Real OS / Kernel processes use `0 < pid < 0x40000000` (`_is_process_backed_record == true`, probed by `sosix_process_probe_v1`, signaled by `sosix_process_signal_v1`).
   - In-process resident WM app sessions use synthetic PIDs `>= 0x40001000` (`_is_synthetic_pid == true`), so `launcher_note_window_closed(pid)` (`launcher.spl`) deterministically marks them `"exited"` (`code = 0`) when their last window closes.
5. **Preserve Seeded-Shortcut & Full-Table PID Scan Guards:**
   - Keep `_seeded_app_index_by_path`, `_ensure_seeded_app_slot`, `_dispatch_seeded_shortcut`, and `_process_index_by_pid`'s `0..MAX_PROCESSES` scan intact in `launcher.spl` / `launcher_registry.spl`.

---

## 3. Exact File-by-File Change List & Adapter LOC Budgets

| Action | File Path | Target LOC Budget | Responsibility |
|---|---|---:|---|
| **DELETE** | `src/os/services/launcher/host_launcher_service.spl` | **`0` (`-583`)** | Delete duplicated 583-line Host launcher state machine, catalog, and SCI consumer |
| **CREATE** | `src/os/sosix/process_launch_runtime_v1.spl` | `~175` | Pure SOSIX launch runtime hub over `process_launch_provider_v1.spl` (`0` kernel/VFS/userlib imports) |
| **CREATE** | `src/os/sosix/launch_manifest_policy_v1.spl` | `~210` | Pure SOSIX `SimpleArtifactManifest` + `ManifestScopedCapabilityV1` + recipe prefix policy (`0` `serial_println` / `os.kernel.*` leaks) |
| **CREATE** | `src/os/sosix/simpleos_process_launch_backend.spl` | **`<= 120` code lines** | Thin SimpleOS SOSIX backend binding `kernel_start_program`, `posix_kill`, `get_task_info`, VFS stat/exists/prefetch, IPC syscalls |
| **CREATE** | `src/os/sosix/host/host_process_launch_adapter.spl` | **`<= 150` code lines** | Thin Host SOSIX adapter dispatching `ProcessLaunchSpecV1` to `process_ops` child spawns or synthetic `>= 0x40001000` sessions + host stat/exists |
| **CREATE** | `src/os/desktop/wm_app_launch_coordinator.spl` | `~165` | Shared Host <-> SimpleOS catalog bootstrap, SCI launch dispatch, and window-open/close lifecycle helpers |
| **MODIFY** | `src/os/sosix/host/__init__.spl` | `~74` | Re-export Host SOSIX process-launch adapter symbols |
| **MODIFY** | `src/os/kernel/loader/artifact_manifest.spl` | `~780` | Re-export pure manifest & scoped-capability types/functions from `os.sosix.launch_manifest_policy_v1` |
| **MODIFY** | `src/os/services/launcher/{launcher,launcher_registry,launcher_path_helpers,launcher_app_launch_consumer,launcher_composition}.spl` | *(in-place)* | Route 100% of process/VFS/manifest/IPC calls through `os.sosix.*`; zero `os.kernel.*`/`os.userlib.*`/`os.services.vfs.*` imports |
| **MODIFY** | `src/os/desktop/shell.spl` + `src/app/liquid_showcase/wm_real_app_launcher.spl` | *(in-place)* | Share `wm_app_launch_coordinator.spl` and `sosix_host_process_launch_install`; keep `wm_desktop_live.spl` untouched at `69` LOC |
| **MODIFY** | SimpleOS baremetal entries (`examples/09_embedded/simple_os/arch/{x86_64,arm64,riscv64}/gui_entry_desktop.spl`, `x86_64/{desktop_e2e_entry,gui_entry}.spl`, `riscv64/ssh_live_entry.spl`) | *(+2 lines each)* | Install `sosix_simpleos_process_launch_install_quiet()` / `sosix_simpleos_process_launch_install()` at boot |
| **MODIFY** | `scripts/audit/wm-single-codebase-guard.shs` | `~550` | Block `host_launcher_service.spl`, ban kernel/VFS/host-process imports in `src/os/services/launcher/*.spl`, verify SOSIX mediation, and enforce adapter LOC caps (`17/17` selftest fixtures) |
| **CREATE / MODIFY** | `test/01_unit/os/sosix/sosix_shared_app_launch_spec.spl`, `test/01_unit/os/services/launcher/{launcher_spec.spl,smoke_host_launcher_spec.spl}` | `~520` | Verify `ProcessLaunchSpecV1` fail-closed admission and identical Host <-> SimpleOS launcher transitions |

---

## 4. Verification & Guard Checklist

1. `sh -n scripts/audit/wm-single-codebase-guard.shs` && `sh scripts/audit/wm-single-codebase-guard.shs --selftest` && `sh scripts/audit/wm-single-codebase-guard.shs --working` && `--repo` -> `PASS`
2. `sh scripts/audit/phased-build-guard.shs --working` -> `PASS`
3. `sh scripts/audit/direct-env-runtime-guard.shs --working` -> `PASS`
4. `sh scripts/audit/simple-web-2d-layer-guard.shs --repo` -> `PASS`
5. `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD` -> `PASS (0 public primitives added)`
6. `sh scripts/check/check-nil-outside-unsafe-added.shs --changed origin/release/1.0.0..HEAD` -> `PASS (0 nil added)`
7. `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` -> `PASS (version_bump_required: 0)`
8. `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
9. Launcher & SOSIX interpreter unit specs (`process_launch_provider_v1_spec.spl`, `program_provider_spec.spl`, `launcher_spec.spl`, `launcher_app_launch_consumer_spec.spl`, `launcher_composition_spec.spl`, `launcher_scoped_cap_atomic_catalog_spec.spl`, `sosix_shared_app_launch_spec.spl`, `smoke_host_launcher_spec.spl`) -> `PASS`
10. Commit trailer `Allow-Frozen-Legacy-Update: simple-os` included for Gate #18 (`push-frozen-migrated-sources`).
