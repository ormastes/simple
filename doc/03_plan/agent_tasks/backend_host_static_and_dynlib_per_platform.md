<!-- codex-design -->
# Agent Tasks: Per-Platform Host-Static P3 Spy-Debug & P4 Debug-Spy-First -> Release Backend Dynlibs

**Status:** active / updated 2026-11-29 (Unified `.shs` + CI user-permission guard + macOS spy/dylib shipped; Tier 1/2 rollout on next new bootstrap).  
**Detail Design:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10).  
**Master Plan:** `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21).  
**System Test Plan:** `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`.

## 1. Coordination Rules

- **Isolated worktrees:** Every implementation lane works in an isolated worktree and lands via `work/<topic>` PRs; never commit or push directly to `main` or `release/*`.
- **Merge owner:** `/root` (highest-capability root agent) owns conflict resolution, `config/check/bootstrap_protected_scripts.sdn` resealing, and PR merge ordering.
- **Final independent reviewer:** Best available normal/highest-capability reviewer (distinct from lane implementer) verifies all diffs, generated SSpec manuals, `sh scripts/audit/direct-env-runtime-guard.shs`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Ownership tags:** `host-dyn:<lane>:<step>`. One lane claims a tag before editing; zero overlapping file writes across parallel lanes.
- **Lower-model sidecar policy:** **N/A** for this plan — compiler C-ABI shims (`provider_entry_v1.c`, `runtime_backend_plugin.c`, `xray_llvm_runtime_*.c`), protected bootstrap `.shs` scripts, and W^X / CRT / `codesign` loader boundaries are high-risk systems surfaces where normal/highest-capability agents implement and verify directly without delegating code generation to lower-model sidecars.
- **Stop guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

## 2. Frozen Shared Interfaces & Helpers (Wave 0 Freeze)

The Wave 0 root lane freezes these exact names before parallel platform fan-out starts:

1. **C ABI & Foreign Descriptor Wire:**
   - Entrypoint symbol: `simple_backend_plugin_v1` (`src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h`)
   - Forwarding `--no-mangle` Simple symbols (`provider_entry_v1.c` <-> `provider_shim.spl`):
     - `spl_provider_open_session_v1`
     - `spl_provider_compile_module_v1`
     - `spl_provider_finalize_object_v1`
     - `spl_provider_diagnostics_v1`
     - `spl_provider_close_session_v1`
     - `spl_provider_release_buffer_v1`
   - Foreign descriptor bridge (`src/runtime/runtime_backend_plugin.c`): `spl_backend_plugin_descriptor_v1(handle) -> [u8]` returning `SBP1` envelope
   - Sidecar schemas: `<artifact>.provider.sdn` (`schema: provider_descriptor_v1`, plus optional `windows_abi: gnu|msvc`) and `<artifact>.lib.sdn` (`libver_admit`)
2. **Observer Route & Spy Backends:**
   - `TraceBuildRouteKindV1`: `Off`, `LinuxLlvmCandidate`, `LinuxSimpleCandidate`, `WindowsLlvmFlagGuardCandidate`, `DarwinLlvmFlagGuardCandidate`, `BsdLlvmFlagGuardCandidate`, `SimpleOsBmSpyCandidate`
   - `XrayBackendV1` constructors: `.linux(...)`, `.windows(...)`, `.darwin(...)`, `.bsd(...)` plus `BmSpyDrainV1` -> `XraySpyV1.ingest()`
   - Cross-platform Windows/ARM64 counter extern: `rt_perf_cycle_counter`
3. **SSpec Frozen `step("...")` & Checker Helpers:**
   - Steps: `"verify unified shs policy and host triple"`, `"build phase3 host static compiler in spy debug mode"`, `"run phase3 hello and spy edge smoke"`, `"build phase4a simple-debug and debug spy backend dynlibs"`, `"run phase4a dynlib abi admission and spy trace sanity"`, `"verify phase4a failure blocks phase4b"`, `"build phase4b release cli and release backend dynlibs"`, `"verify release artifacts contain zero xray sleds and pass parity"`
   - Checkers: `check_unified_shs_dry_run`, `check_p3_host_static_spy_only`, `check_p4a_debug_spy_plugin`, `check_p4a_failure_blocks_p4b`, `check_p4b_release_no_xray_and_parity`, `check_provider_sidecar_sbp1`
   - Unimplemented SSpec checkers must fail immediately with `fail("host/dynlib oracle not implemented")`.

## 3. Parallel Carbon Lanes, Priority Tiers & Strict File Ownership

### Bootstrap Continuity & Rollout Priority Rule (2026-11-29)

- **Already-Started Bootstrap Continuity:** Any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 platform changes apply when each platform begins its **next new bootstrap**.
- **Shipped Today (`work/macos-spy-dynlib-unified-shs-ci-20261129`):** Unified `build-phase3-phase4.shs` + thin `.sh`/`.bat` shims + `check-protected-bootstrap-user-permission.shs` CI guard (`required-gates.yml` + `bootstrap-scripts-contract.yml`) + full macOS spy + `.dylib` (`DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl`, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl`, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`).
- **Priority Tier 1 (Apply on Each Platform's Next New Bootstrap):**
  1. **Linux `x86_64` & `aarch64` (`gnu`):** Complete `dynlib` backend plugins (`provider_entry_v1.c` `spl_provider_*_v1` + `SBP1` foreign descriptor + per-backend `provider_entry.spl` + `plugin_search.spl` + lift Linux `shared == true` block + `dl_iterate_phdr` DSO spy) into `P3 -> P4a -> P4b`.
  2. **Windows `aarch64` (`gnu` / `llvm-mingw` UCRT) + `x86_64` (`gnu`):** Complete `aarch64-pc-windows-gnu` primitive archive + `.dll` backend `dynlib` (`windows_abi: gnu` CRT isolation gate); run plain debug (`--profile=dev --debug --no-strip`, `xray=0`) on `windows-aarch64` until ARM64 spy lands.
  3. **SimpleOS Complete + SMF `dynload` (`x86_64`, `aarch64`, `riscv64`):** Complete SimpleOS `P3 -> P4` using **SMF (role-2 library envelope) dynamic loading** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`/`loader_dynsym`/`loader_dynclose`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`), running plain debug (`xray=0`) until `bm_spy_emitter` compiler lowering lands.
- **Priority Tier 2 (Deferred After Tier 1):**
  4. **Linux `musl` (`*-unknown-linux-musl`), Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), and `linux-riscv64`:** Deferred until Tier 1 lands; use plain debug (`--profile=dev --debug --no-strip`, no `--xray`).

### Wave 0 — Common ABI, Unified `.shs` Script, CI Guard & macOS Spy+Dylib (Shipped 2026-11-29)

| Lane ID | Owner / Role | Exact Owned Files (Exclusive) | Deliverables & Gate |
|---|---|---|---|
| `L0-SHS-CI` | Lane B / Bootstrap & CI Owner | `scripts/bootstrap/build-phase3-phase4.shs`, `scripts/bootstrap/build-phase3-phase4.sh`, `scripts/bootstrap/build-phase3-phase4.bat`, `scripts/bootstrap/stage3-native-host-link-policy.shs`, `config/check/bootstrap_protected_scripts.sdn`, `scripts/check/check-protected-bootstrap-user-permission.shs`, `.github/workflows/required-gates.yml`, `.github/workflows/bootstrap-scripts-contract.yml` | **Shipped:** Unified POSIX `#!/bin/sh` `.shs` (`P3` `one-binary` spy/plain-debug -> `P4a` `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` -> `P4b` `cli-release` -> `dynlib-backends-release`, `actions=17/19`); CI PR guard requiring `allow-protected-bootstrap-change` or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1` |
| `L0-MACOS-SPY` | Lane A / Darwin Spy + Dylib Owner | `src/lib/common/trace/observer_build_route_v1.spl`, `src/compiler/80.driver/driver_xray_policy.spl`, `src/compiler/80.driver/driver_xray_llvm_link.spl`, `src/compiler/80.driver/driver_aot_native_output.spl`, `src/runtime/xray/xray_llvm_runtime_darwin.c`, `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec.md` | **Shipped:** `DarwinLlvmFlagGuardCandidate`, shared `.dylib` `--xray` linking, append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*` |
| `L0-DOCS-SPECS` | Lane C / Whole-System Docs & 5 SSpecs Owner | Plans/design docs, 10 skills/rules/wiki/guides, and the 5 non-macOS SSpec suites + `.md` manuals (`common`, `linux`, `windows`, `bsd`, `simpleos`) | **Shipped:** Updated priority tiers, `.shs` + CI permission guard, spy-vs-plain-debug contracts, SimpleOS SMF `dynload` symbols, `check-self-review-guidance.shs` PASS |

### Wave 1 (Priority Tier 1) — Common ABI + Tier 1 Platforms (Apply on Next New Bootstrap)

| Lane ID | Platform Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Platform Gate |
|---|---|---|---|---|
| `T1-COMMON-ABI` | Common Backend Plugin ABI (`L0-ABI`) | `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c`, `src/runtime/runtime_backend_plugin.c`, `src/app/build/targets/provider_shim.spl`, `src/compiler/70.backend/backend_plugin/loader.spl`, `src/compiler/70.backend/backend_plugin/plugin_search.spl`, `src/compiler/70.backend/backend/native/mod.spl`, `src/plugins/backend_*/provider_entry.spl`, `config/build/backends_*.sdn` | `N/A` | `spl_provider_*_v1` forwarding, `SBP1` `spl_backend_plugin_descriptor_v1`, per-backend `provider_entry.spl` |
| `T1-LINUX-GNU` | Linux `x86_64` & `aarch64` (`gnu`) | `src/compiler/80.driver/driver_xray_llvm_link.spl` (lift Linux `shared == true` block), `src/runtime/xray/xray_llvm_image_linux.c` (`dl_iterate_phdr` DSO spy), `test/03_system/app/compiler/feature/backend_host_static_dynlib_linux_spec.spl` | `N/A` | Linux `gnu` `G-P3-HOST-SPY`, `G-P4A-DYN-SPY-SANITY`, `G-P4B-RELEASE-DYN` |
| `T1-WIN-GNU` | Windows `aarch64` (`gnu` UCRT) + `x86_64` (`gnu`) | `src/lib/nogc_sync_mut/trace/xray_win_flag_leaf_v1.spl`, `src/app/build/targets/provider_gate.spl`, `src/app/build/targets/provider_entry.spl`, `src/runtime/platform/platform_win.h`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_windows_spec.spl` | `N/A` | `aarch64-pc-windows-gnu` primitive archive + `.dll` dynlib (`windows_abi: gnu` CRT isolation); plain debug on `windows-aarch64` until ARM64 spy lands |
| `T1-SIMPLEOS-SMF` | SimpleOS (`x86_64`, `aarch64`, `riscv64`) Complete + SMF `dynload` | `src/app/gui_perf/simpleos_smf_dynload.spl`, `src/os/kernel/loader/loader_api.spl`, `src/os/smf/dynsmf_session.spl`, `src/app/startup/dynsmf_component_bridge.spl`, `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec.spl` | `N/A` | Complete `P3 -> P4` with role-2 **SMF `dynload`** in plain debug (`xray=0`) until `bm_spy_emitter` compiler lowering lands |

### Wave 2 (Priority Tier 2 — Deferred After Tier 1)

| Lane ID | Platform Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Platform Gate |
|---|---|---|---|---|
| `T2-LINUX-MUSL-RV` | Linux `musl` & `riscv64` | `scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}` (musl detection), `src/compiler/80.driver/driver_xray_{link,llvm_link,policy}.spl` (`riscv64`/`musl`) | `N/A` | Dynamic `ld-musl-<arch>.so.1` (never `-static`), plain debug (`xray=0`) until Tier 2 spy lands |
| `T2-WIN-ARM-MSVC` | Windows `aarch64` `msvc` | `src/app/build/targets/provider_gate.spl` (`aarch64-pc-windows-msvc`), Windows ARM64 MSVC runtime | `N/A` | Plain debug (`xray=0`) until Tier 2 ARM64 spy lands |
| `T2-BSD` | BSD (`FreeBSD`, `OpenBSD`, `NetBSD`) | `scripts/bootstrap/stage3-native-host-link-policy.sdn` (OpenBSD/NetBSD records), `src/runtime/xray/xray_llvm_runtime_bsd.c`, `src/lib/nogc_sync_mut/sffi/dynamic*.spl`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec.spl` | `N/A` | Plain debug (`xray=0`) until Tier 2 `BsdLlvmFlagGuardCandidate` (OpenBSD W^X, `libc`-only link) lands |

## 4. Merge Order & Verification Policy

1. Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`): `L0-SHS-CI` + `L0-MACOS-SPY` + `L0-DOCS-SPECS`.
2. Already-started bootstraps (such as `mac_rc` Stage-4) complete undisturbed; Tier 1 (`T1-COMMON-ABI` -> `T1-LINUX-GNU`, `T1-WIN-GNU`, `T1-SIMPLEOS-SMF`) applies when each platform starts its next new bootstrap.
3. Tier 2 (`T2-LINUX-MUSL-RV`, `T2-WIN-ARM-MSVC`, `T2-BSD`) executes after Tier 1 lands, running plain debug (`--profile=dev --debug --no-strip`, `xray=0`) in the interim.
4. Independent verification checks: `sh scripts/check/fast-verify-bootstrap-scripts.shs`, `sh scripts/check/check-protected-bootstrap-user-permission.shs`, `sh scripts/check/check-self-review-guidance.shs`, `sh scripts/audit/direct-env-runtime-guard.shs`, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, and all 6 SSpec suites.
