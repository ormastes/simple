<!-- codex-design -->
# Agent Tasks: Per-Platform Host-Static P3 Spy-Debug & P4 Debug-Spy-First -> Release Backend Dynlibs

**Status:** planned (2026-11-29).  
**Detail Design:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§9).  
**Master Plan:** `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§20).  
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

## 3. Parallel Carbon Lanes & Strict File Ownership

### Wave 0 — Common ABI, Unified `.shs` Script & ISA Gating (Blocking Prerequisite)

| Lane ID | Owner / Role | Exact Owned Files (Exclusive) | Deliverables & Gate |
|---|---|---|---|
| `L0-SHS` | Root / Bootstrap Owner | `scripts/bootstrap/build-phase3-phase4.shs`, `scripts/bootstrap/build-phase3-phase4.sh`, `scripts/bootstrap/build-phase3-phase4.bat`, `scripts/bootstrap/stage3-native-host-link-policy.shs`, `config/check/bootstrap_protected_scripts.sdn` | Unified POSIX `#!/bin/sh` `.shs` script enforcing `P3` (static host + spy debug ONLY) -> `P4a` (debug CLI + debug spy backend `dynlib`s + sanity) -> `P4b` (release CLI + tools + release `dynlib`s); resealed manifest; dry-run & `sh -n` pass |
| `L0-ABI` | Root / Backend ABI Owner | `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c`, `src/runtime/runtime_backend_plugin.c`, `src/app/build/targets/provider_shim.spl`, `src/compiler/70.backend/backend_plugin/loader.spl`, `src/compiler/70.backend/backend_plugin/plugin_search.spl`, `src/compiler/70.backend/backend/native/mod.spl` | `spl_provider_*_v1` forwarding, `SBP1` `spl_backend_plugin_descriptor_v1`, deletion of synthetic descriptor in `loader.spl:66-75`, `@when(arch = ...)` gating in `native/mod.spl`, `plugin_search.spl` |
| `L0-XRAY-SHARED` | Root / Observer Owner | `src/compiler/80.driver/driver_xray_llvm_link.spl` (shared policy check), `src/lib/common/trace/observer_build_route_v1.spl` (enum & route skeleton), `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl` (trait/constructors skeleton) | Lift `shared == true` hard refusal in `driver_xray_llvm_link.spl:33-42` for debug spy plugins; freeze `TraceBuildRouteKindV1` and `XrayBackendV1` signatures |

### Wave 1 — Per-Platform Lanes (Run in Parallel After Wave 0 Merges)

Each Wave 1 lane owns only its platform-specific files and its platform SSpec + manual:

| Lane ID | Platform Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Platform Gate |
|---|---|---|---|---|
| `L1-LINUX` | Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`) | `src/compiler/80.driver/driver_xray_link.spl`, `src/compiler/80.driver/driver_xray_policy.spl` (Linux triples), `src/runtime/xray/xray_llvm_image_linux.c`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_linux_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_linux_spec.md` | `N/A` | Linux `G-P3-HOST-SPY`, `G-P4A-DYN-SPY-SANITY`, `G-P4B-RELEASE-DYN` |
| `L1-WIN` | Windows (`x86_64`, `aarch64`, MinGW UCRT & MSVC) | `src/lib/nogc_sync_mut/trace/xray_win_flag_leaf_v1.spl`, `src/app/build/targets/provider_gate.spl`, `src/app/build/targets/provider_entry.spl`, `src/runtime/platform/platform_win.h`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_windows_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_windows_spec.md` | `N/A` | Windows `aarch64`/`x86_64`, multi-DLL ring drain, `windows_abi` CRT isolation, `verify_stage3_dynlibs` |
| `L1-MACOS` | macOS (`arm64`, `x86_64`) | `src/runtime/xray/xray_llvm_runtime_darwin.c`, `src/compiler/70.backend/backend_plugin/dynamic_loader.spl`, `src/app/build/targets/target_executor.spl` (Darwin `codesign` & `.dylib` suffix), `test/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec.md` | `N/A` | macOS `DarwinLlvmFlagGuardCandidate`, dyld add-image hook, `codesign -s - --force` |
| `L1-BSD` | BSD (`FreeBSD`, `OpenBSD`, `NetBSD`) | `scripts/bootstrap/stage3-native-host-link-policy.sdn` (OpenBSD/NetBSD records), `src/runtime/xray/xray_llvm_runtime_bsd.c`, `src/lib/nogc_sync_mut/sffi/dynamic.spl`, `src/lib/nogc_sync_mut/sffi/dynamic_versioned.spl`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec.md` | `N/A` | BSD `BsdLlvmFlagGuardCandidate`, OpenBSD W^X, `libc`-only link (no `-ldl`), FreeBSD QEMU smoke |
| `L1-SIMPLEOS` | SimpleOS (`x86_64`, `aarch64`, `riscv64`) | `src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl`, `src/lib/nogc_async_mut_noalloc/spy/bm_spy_emitter.spl`, `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl`, `test/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec.md` | `N/A` | `SimpleOsBmSpyCandidate`, `BmSpyDrainV1` -> `XraySpyV1.ingest()`, `guest_dlopen` vs cross-hosted separation |

*(Note: shared edits to `observer_build_route_v1.spl`, `xray_spy_v1.spl`, `dynamic.spl`, and `dynamic_versioned.spl` beyond Wave 0 stubs are routed through `L0-XRAY-SHARED` / `L1-BSD` / `/root` merge ownership so no two Wave 1 lanes touch the same file simultaneously.)*

### Wave 2 — Backend Provider Entries, `backends_dynamic` & Build Groups

| Lane ID | Owner / Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Gate |
|---|---|---|---|---|
| `L2-PROVIDERS` | Backend Packaging Owner | `src/plugins/backend_{c,wasm,vhdl,vulkan,cuda,hip,opencl,lua,lean,native,llvm_lib}/provider_entry.spl`, `config/build/backends_{c,wasm,cuda,rocm,vhdl,vulkan}.sdn`, `config/build/cross_targets.sdn`, `src/compositions/backends_dynamic/**`, `src/compiler/simple.sdn` (`placement: dynamic`) | `N/A` | All host-supported debug spy & release backend `dynlib`s build and pass `G-P4A-DYN-SPY-SANITY` -> `G-P4B-RELEASE-DYN` |

### Wave 3 — Common System Spec, Manuals & Final Independent Verification

| Lane ID | Owner / Role | Exact Owned Files (Exclusive) | Gate |
|---|---|---|---|
| `L3-VERIFY` | Independent Highest-Capability Reviewer | `test/03_system/app/compiler/feature/backend_host_static_dynlib_common_spec.spl`, `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_common_spec.md`, manual quality review of all 6 `doc/06_spec/03_system/app/compiler/feature/backend_host_static_dynlib_*_spec.md` | Full `verify` PASS: zero stubs, `P4a` blocks `P4b` verified, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, `direct-env-runtime-guard.shs` PASS, `/root` lands merged PRs |

## 4. Merge Order & Handoff Deliverables

1. **Wave 0 (`L0-SHS` -> `L0-ABI` -> `L0-XRAY-SHARED`)** lands first on `main` via reviewed `work/*` PRs.
2. **Wave 1 (`L1-LINUX`, `L1-WIN`, `L1-MACOS`, `L1-BSD`, `L1-SIMPLEOS`)** executes in parallel worktrees rebased on Wave 0; `/root` merges non-overlapping PRs in order `L1-LINUX` -> `L1-MACOS` -> `L1-WIN` -> `L1-BSD` -> `L1-SIMPLEOS`.
3. **Wave 2 (`L2-PROVIDERS`)** wires all backend `provider_entry.spl`, target-qualified `-debug`/release `.sdn` outputs, and `backends_dynamic` (`simple.sdn` `placement: dynamic`).
4. **Wave 3 (`L3-VERIFY`)** completes the Common system spec, generates/audits all 6 SSpec manuals, verifies all receipts (`G-P3-HOST-SPY`, `G-P4A-DYN-SPY-SANITY`, `G-P4B-RELEASE-DYN`), and records the final `STATUS: PASS` report.

Each lane must return: (1) claimed `host-dyn:*` tag and exact changed files; (2) focused check/test commands executed once with real receipt paths; (3) isolated commit hash (`work/<topic>`) ready for `/root` review and merge.
