<!-- codex-design -->
# System Test Plan: Per-Platform Host-Static P3 Spy-Debug & P4 Debug-Spy-First -> Release Backend Dynlibs

**Status:** active / updated 2026-11-29 (Unified `.shs` + CI user-permission guard + macOS spy/dylib shipped; Tier 1/2 rollout on next new bootstrap).  
**Detail Design:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10).  
**Master Plan:** `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21).

## 1. Objective

Verify end-to-end across **Common, Linux, Windows, macOS, BSD, and SimpleOS** that:
1. Unified POSIX `#!/bin/sh` `scripts/bootstrap/build-phase3-phase4.shs` (with thin `.sh`/`.bat` wrappers resealed in `config/check/bootstrap_protected_scripts.sdn` and protected by `scripts/check/check-protected-bootstrap-user-permission.shs` in `.github/workflows/{required-gates,bootstrap-scripts-contract}.yml`) drives `P3` -> `P4a` -> `P4b` without bashisms or platform-skip loopholes (`actions=17` non-Darwin / `actions=19` Darwin).
2. **Phase 3 (`G-P3-HOST-SPY`)** defaults `LINK_MODE` to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero `src/plugins`), building in **spy debug (`--profile=dev --debug --no-strip --xray`, `xray=1`)** on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`) and **plain debug (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`)** on platforms without spy yet.
3. **Phase 4a (`G-P4A-DYN-SPY-SANITY`)** runs **first** in Phase 4 (`cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity`), building `simple-debug` + debug core/backend `dynlib`s (`--xray` when spy-capable else plain debug `--profile=dev --debug --no-strip`), validating `SBP1` / `SPL-PROVIDER-ABI-001` admission, compiling a 3-fn fixture via `--backend-plugin`, verifying trace events on spy-capable hosts, and blocking `P4b` on any mandatory failure.
4. **Phase 4b (`G-P4B-RELEASE-DYN`)** runs **only after `P4a` PASS** (`cli-release` -> `dynlib-backends-release` -> Stage-5 tools), building `simple` Release + release backend `dynlib`s + Stage-5 essential tools with `--profile=prod --release --strip` and zero `--xray` sleds (`xray=0`).
5. **Bootstrap continuity & priority tiers:** Any already-started bootstrap (e.g., active `mac_rc` Stage-4) finishes undisturbed first; Priority Tier 1 (`Linux gnu dynlib`, `Windows aarch64 gnu` + `x86_64 gnu`, `SimpleOS` complete + SMF `dynload`) applies on each platform's next new bootstrap, while Tier 2 (`linux-musl`, `windows-aarch64-msvc`, `BSD`, `linux-riscv64`) is deferred after Tier 1 using plain debug.

## 2. Baseline Executable Specs & Mirrored Manuals (Shipped Today + Wave 0–3 Target Gates)

Six real baseline executable SSpec suites (24 passing examples total, zero placeholders) and their six mirrored Markdown manuals are shipped today to verify current Stage-3 host-link policies, Phase 3/4 dry-run/path-check contracts, `SPL-PROVIDER-ABI-001` admission, `observer_build_route_v1` fail-closed routes, and Darwin Mach-O `.dylib` codesign/symbol contracts. As Waves 0–3 land, each spec extends to full native `G-P3-HOST-SPY` -> `G-P4A-DYN-SPY-SANITY` -> `G-P4B-RELEASE-DYN` build receipts while preserving manual-first SSpec rules (`doc/07_guide/infra/sspec_antipatterns.md`), built-in matchers only (`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`), zero `pass_todo` or `expect(true).to_equal(true)`, and mirrored Markdown manuals under `doc/06_spec/03_system/app/compiler/feature/` (never placing `*_spec.spl` under `doc/06_spec/`).

| Platform | Executable Spec (`test/03_system/app/compiler/feature/`) | Mirrored Manual (`doc/06_spec/03_system/app/compiler/feature/`) | Machine Evidence Root |
|---|---|---|---|
| Common | `backend_host_static_dynlib_common_spec.spl` | `backend_host_static_dynlib_common_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_common_spec/` |
| Linux | `backend_host_static_dynlib_linux_spec.spl` | `backend_host_static_dynlib_linux_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_linux_spec/` |
| Windows | `backend_host_static_dynlib_windows_spec.spl` | `backend_host_static_dynlib_windows_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_windows_spec/` |
| macOS | `backend_host_static_dynlib_macos_spec.spl` | `backend_host_static_dynlib_macos_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_macos_spec/` |
| BSD | `backend_host_static_dynlib_bsd_spec.spl` | `backend_host_static_dynlib_bsd_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_bsd_spec/` |
| SimpleOS | `backend_host_static_dynlib_simpleos_spec.spl` | `backend_host_static_dynlib_simpleos_spec.md` | `build/test-artifacts/03_system/app/compiler/feature/backend_host_static_dynlib_simpleos_spec/` |

## 3. Shared `step("...")` Helpers & Checker Contract

All 6 specs freeze and share the following `step("...")` names and checker helper signatures (defined in the shared test support module during Wave 0 before fan-out; unimplemented placeholders must fail immediately with `fail("host/dynlib oracle not implemented")`):

### Frozen `step("...")` Flow
1. `step("verify unified shs policy and host triple")`
2. `step("build phase3 host static compiler in spy debug mode")`
3. `step("run phase3 hello and spy edge smoke")`
4. `step("build phase4a simple-debug and debug spy backend dynlibs")`
5. `step("run phase4a dynlib abi admission and spy trace sanity")`
6. `step("verify phase4a failure blocks phase4b")`
7. `step("build phase4b release cli and release backend dynlibs")`
8. `step("verify release artifacts contain zero xray sleds and pass parity")`

### Frozen Checker Helpers
- `check_unified_shs_dry_run(platform_tag: text, win_config: text) -> Result<DryRunPlan, text>`
- `check_p3_host_static_spy_only(build_dir: text, binary_path: text, triple: text) -> Result<P3Receipt, text>`
- `check_p4a_debug_spy_plugin(cli_debug_bin: text, plugin_path: text, expected_backend: text, fixture_path: text) -> Result<P4aPluginReceipt, text>`
- `check_p4a_failure_blocks_p4b(script_path: text, injected_failure: text) -> Result<bool, text>`
- `check_p4b_release_no_xray_and_parity(cli_rel_bin: text, plugin_path: text, fixture_path: text) -> Result<P4bReleaseReceipt, text>`
- `check_provider_sidecar_sbp1(plugin_path: text, expected_triple: text) -> Result<bool, text>`

## 4. Requirements Traceability (`REQ-HOST-DYN-*-001..004`)

### 4.0 Path-Check & Spy-vs-Plain-Debug Matrix (`build-phase3-phase4.shs`)

| Platform Scope | Priority / Status (2026-11-29) | `--path-check` `script=` & `actions=` | P3 Default `link_mode` & Debug Flag (`xray=`) | P4a (`cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity`) |
|---|---|---|---|---|
| **macOS (`aarch64`, `x86_64`)** | **Shipped Now** (`work/macos-spy-dynlib-unified-shs-ci-20261129`) | `script=build-phase3-phase4.shs`, `actions=19` | `one-binary`, `--xray` (`xray=1`) | `--xray` (`xray=1`), `.dylib` + `_dyld_register_func_for_add_image` + `codesign` |
| **Linux `gnu` (`x86_64`, `aarch64`)** | **Priority Tier 1** (Next New Bootstrap) | `script=build-phase3-phase4.shs`, `actions=17` | `one-binary`, `--xray` (`xray=1`) | `--xray` (`xray=1`), `.so` + `dl_iterate_phdr` (`xray_llvm_image_linux.c`) |
| **Windows `x86_64` (`gnu`/`msvc`)** | **Priority Tier 1** (`gnu` UCRT) | `script=build-phase3-phase4.shs`, `actions=17` | `one-binary`, `--xray` (`xray=1`) | `--xray` (`xray=1`), `.dll` + `windows_abi` CRT isolation |
| **Windows `aarch64` (`gnu` Tier 1; `msvc` Tier 2)** | **Tier 1 (`gnu`)** / **Tier 2 (`msvc`)** | `script=build-phase3-phase4.shs`, `actions=17` | `one-binary`, **plain debug** (`xray=0`) | **Plain debug** (`--profile=dev --debug --no-strip`, `xray=0`) until ARM64 spy lands |
| **SimpleOS (`x86_64`, `aarch64`, `riscv64`)** | **Priority Tier 1** (Complete + SMF `dynload`) | `script=build-phase3-phase4.shs`, `actions=17` | `one-binary`, **plain debug** (`xray=0`) | **Plain debug** (`xray=0`) + **SMF role-2 `dynload`** until `bm_spy_emitter` lowering lands |
| **Linux `musl` / `riscv64` & BSD (`FreeBSD`/`OpenBSD`/`NetBSD`)** | **Priority Tier 2** (Deferred After Tier 1) | `script=build-phase3-phase4.shs`, `actions=17` | `one-binary`, **plain debug** (`xray=0`) | **Plain debug** (`--profile=dev --debug --no-strip`, `xray=0`) until Tier 2 spy lands |

### 4.1 Common (`REQ-HOST-DYN-COMMON-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-COMMON-001` | Unified POSIX `build-phase3-phase4.shs` (`sh -n`, `--path-check`, sealed `.sh`/`.bat` wrappers in `bootstrap_protected_scripts.sdn`) executes `P3` (`link_mode=one-binary` + `backends_host_only` + spy/plain debug) before `P4a`, and `P4a` (`cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity`) before `P4b` (`cli-release` -> `dynlib-backends-release` -> Stage-5 tools); `check-protected-bootstrap-user-permission.shs` (in `required-gates.yml` & `bootstrap-scripts-contract.yml`) blocks unauthorized PR edits without `allow-protected-bootstrap-change` or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`. | `out` `to_contain("PATH_SUMMARY|script=build-phase3-phase4.shs")`, `actions=17` or `19`, `perm_guard` `to_contain("allow-protected-bootstrap-change")` |
| `REQ-HOST-DYN-COMMON-002` | `provider_entry_v1.c` forwards to `spl_provider_*_v1` and `spl_backend_plugin_descriptor_v1` returns `SBP1` wire decoded by `loader.spl` (zero synthetic descriptor projection). | `descriptor.bridge_projected` `to_be(false)`, `admit_status` `to_equal("OK")` |
| `REQ-HOST-DYN-COMMON-003` | `P4a` builds `libbackend_<name>-<triple>-v1-debug.<ext>` (`--emit-shared --profile=dev --debug --no-strip` + `--xray` on spy-capable hosts), compiles 3-fn fixture via `--backend-plugin`, and records non-empty `XraySpyV1` trace events on spy-capable hosts; `P4a` failure blocks `P4b` (`p4b_invoked` is `false`). | `p4a.spy_event_count` `to_be_greater_than(0)`, `blocked.p4b_invoked` `to_be(false)` |
| `REQ-HOST-DYN-COMMON-004` | `P4b` builds `simple` + Stage-5 essentials + `libbackend_<name>-<triple>-v1.<ext>` (`--profile=prod --release --strip`, zero `--xray`), passes 3-fn output parity with `P4a`, and `native/mod.spl` excludes non-host ISAs under `@when(arch = ...)`. | `p4b.xray_symbol_count` `to_equal(0)`, `p4b.output_text` `to_equal(p4a.output_text)` |

### 4.2 Linux (`REQ-HOST-DYN-LINUX-001..004`: Tier 1 `gnu` vs Tier 2 `musl`/`riscv64`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-LINUX-001` | `P3` host static supports `{x86_64,aarch64,riscv64gc}-unknown-linux-gnu` (`actions=17`, `link_mode=one-binary`): `x86_64`/`aarch64` `gnu` run spy debug (`xray=1`), while Tier 2 `riscv64` and `*-unknown-linux-musl` use plain debug (`xray=0`) until Tier 2 spy lands. | `p3.archive_name` `to_start_with("libsimple-primitive-linux-")`, `out` `to_contain("actions=17")` |
| `REQ-HOST-DYN-LINUX-002` | Tier 1 (`x86_64`/`aarch64` `gnu` on next new bootstrap): `P4a` links `simple-debug` and debug spy `.so` plugins dynamically (`cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity`, `xray=1`), lifts `shared == true` block in `driver_xray_llvm_link.spl`, and scans loaded `.so` DSOs via `dl_iterate_phdr` (`xray_llvm_image_linux.c`). Tier 2 `musl` links dynamically against `ld-musl-<arch>.so.1` (never `-static`) in plain debug (`xray=0`). | `p4a.plugin_ext` `to_equal(".so")`, `out` `to_contain("script=build-phase3-phase4.shs")` |
| `REQ-HOST-DYN-LINUX-003` | `P4a` validates host-supported plugins (`c`, `wasm`, `vhdl`, cross CPU, and `cuda`/`rocm`/`vulkan` when SDK present) AND enforces cross-arch/cross-libc `gnu <-> musl` isolation (`SPL-PROVIDER-ABI-001` refusal) before `P4b`. | `p4a.admitted_plugins` `to_contain("backend_c")`, `cross_libc_err` `to_contain("SPL-PROVIDER-ABI-001")` |
| `REQ-HOST-DYN-LINUX-004` | `P4b` emits release dynamic `simple` + `libbackend_<name>-<triple>-v1.so` + `.provider.sdn` + `.lib.sdn` (`cli-release` -> `dynlib-backends-release`, `xray=0`) with zero `.xray_instr_map` / `.data.xray_fn_slots` sections. | `p4b.xray_section_count` `to_equal(0)` |

### 4.3 Windows (`REQ-HOST-DYN-WIN-001..004`: Tier 1 `gnu` UCRT; Tier 2 `aarch64` `msvc`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-WIN-001` | `P3` host static (`llvm` backend) supports `x86_64-pc-windows-{gnu,msvc}` (spy debug `xray=1`, `WindowsLlvmFlagGuardCandidate`) and `aarch64-pc-windows-{gnu,msvc}` (plain debug `xray=0` until ARM64 spy lands); Tier 1 prioritizes `aarch64` `gnu` (`llvm-mingw` UCRT) + `x86_64` `gnu` on next new bootstrap, while `aarch64` `msvc` is Tier 2. | `p3.route_kind` `to_equal("WindowsLlvmFlagGuardCandidate")`, `out` `to_contain("actions=17")` |
| `REQ-HOST-DYN-WIN-002` | `build-phase3-phase4.shs` (`--path-check --phase=all --simulate-host=windows-<cpu>`) emits `script=build-phase3-phase4.shs`, `actions=17`, `xray=1` (`x86_64`) vs `xray=0` (`aarch64` plain debug), and enables `verify_stage3_dynlibs` on Windows (`dynlib-backends-debug` -> `dynlib-backends-sanity` before `dynlib-backends-release`). | `out` `to_contain("actions=17|status=PASS")`, `p4a.plugin_ext` `to_equal(".dll")` |
| `REQ-HOST-DYN-WIN-003` | `.provider.sdn` and `provider_gate.spl` enforce `windows_abi: gnu\|msvc` CRT isolation: cross-CRT load is refused with `SPL-PROVIDER-ABI-001`. | `cross_crt_err` `to_contain("SPL-PROVIDER-ABI-001")` |
| `REQ-HOST-DYN-WIN-004` | `P4b` builds release `.dll`s (`mingw` UCRT default and optional `msvc`) via `build-phase3-phase4.bat` -> `build-phase3-phase4.shs` with zero `__simple_xray_*` exports. | `p4b.xray_export_count` `to_equal(0)` |

### 4.4 macOS (`REQ-HOST-DYN-MACOS-001..004`: Shipped Now)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-MACOS-001` | **Shipped:** `observer_build_route_v1.spl` admits `aarch64-apple-darwin` / `x86_64-apple-darwin` as `DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admits Darwin `--xray`, and `xray_llvm_runtime_darwin.c` + `XrayDarwinFlagLeafV1` + `XrayBackendV1.darwin*` (`xray_spy_v1.spl`) run `P3` host static spy debug (`one-binary`, `actions=19`, `xray=1`). | `p3.route_kind` `to_equal("DarwinLlvmFlagGuardCandidate")`, `p3.spy_event_count` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-MACOS-002` | **Shipped:** `P4a` (`driver_xray_llvm_link.spl` + `driver_aot_native_output.spl`) links shared `.dylib`s with `--xray`, `xray_llvm_runtime_darwin.c` uses append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1` forwarding, and post-link runs `codesign -s - --force`. | `p4a.plugin_ext` `to_equal(".dylib")`, `p4a.dyld_slot_events` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-MACOS-003` | **Shipped:** Unsigned or invalidly signed `.dylib` fails admission cleanly; valid ad-hoc signed `.dylib` passes `SBP1` and 3-fn fixture execution. | `unsigned_err` `to_start_with("BACKEND_PLUGIN_")`, `signed_ok` `to_be(true)` |
| `REQ-HOST-DYN-MACOS-004` | **Shipped:** `P4b` builds signed release `.dylib`s (`libbackend_<name>-<triple>-v1.dylib`) with zero `(__DATA,__xray_fn_slots)` sections and zero `__TEXT` self-modification. | `p4b.xray_slot_section_bytes` `to_equal(0)` |

### 4.5 BSD (`REQ-HOST-DYN-BSD-001..004`: Priority Tier 2 — Plain Debug Until Tier 2 Spy)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-BSD-001` | `stage3-native-host-link-policy.{sdn,shs}` and `dynamic*.spl` recognize `freebsd` (and Tier 2 `openbsd`/`netbsd` across `x86_64`, `aarch64`); `build-phase3-phase4.shs` (`actions=17`) emits `link_mode=one-binary` and plain debug (`xray=0`) while BSD spy is deferred to Tier 2. | `out` `to_contain("script=build-phase3-phase4.shs")`, `out` `to_contain("actions=17|status=PASS")` |
| `REQ-HOST-DYN-BSD-002` | Tier 2 target: `BsdLlvmFlagGuardCandidate` + `xray_llvm_runtime_bsd.c` writable ELF data slots (`.data.xray_fn_slots`) compliant with OpenBSD W^X (`wxallowed`), requiring zero `mprotect(PROT_WRITE|PROT_EXEC)`. Until Tier 2 spy lands, `P3`/`P4a` run plain debug (`--profile=dev --debug --no-strip`, `xray=0`). | `p3.wx_violation_count` `to_equal(0)`, `p3.xray` `to_equal("0")` |
| `REQ-HOST-DYN-BSD-003` | BSD provider sidecar admission (`{x86_64,aarch64}-unknown-{freebsd,openbsd,netbsd}`) enforces kernel/CPU isolation (`SPL-PROVIDER-ABI-001`); Tier 2 `P4a` links `.so` plugins through `libc` only (zero `-ldl` / `-lrt`). | `p4a.has_libdl` `to_be(false)`, `refusal` `to_start_with("SPL-PROVIDER-ABI-001")` |
| `REQ-HOST-DYN-BSD-004` | `P4b` emits release `libbackend_<name>-<bsd_triple>-v1.so` + `.provider.sdn` passing `G-P4B-RELEASE-DYN` (FreeBSD validated via `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`). | `p4b.gate_status` `to_equal("PASS")` |

### 4.6 SimpleOS (`REQ-HOST-DYN-SIMPLEOS-001..004`: Priority Tier 1 Complete + SMF `dynload`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-SIMPLEOS-001` | SimpleOS `P3 -> P4` (`build-phase3-phase4.shs --path-check`, `actions=17`, `link_mode=one-binary`) runs **plain debug (`--profile=dev --debug --no-strip`, `xray=0`)** until `bm_spy_emitter` compiler lowering (`SimpleOsBmSpyCandidate`) lands. | `out` `to_contain("script=build-phase3-phase4.shs")`, `out` `to_contain("xray=0")` |
| `REQ-HOST-DYN-SIMPLEOS-002` | Bare-metal spy drain path (`std.spy.bm_spy_emitter` + `BmSpyDrainV1` -> `XraySpyV1.ingest()`) remains verified as the future spy target while `trace_build_route_v1` fails closed (`UnsupportedTarget`) until compiler lowering lands. | `route_err` `to_equal(TraceFailureV1.UnsupportedTarget)` |
| `REQ-HOST-DYN-SIMPLEOS-003` | **Tier 1 SMF `dynload`:** SimpleOS in-guest dynamic loading uses **SMF (role-2 library envelope)** via `simpleos_smf_dynload.spl` (`GuiSimpleOsSmfDynloadEvidence`, `gui_simpleos_smf_dynload_probe`), `loader_api.spl` (`loader_dynopen_smf_library_bytes_for_arch`, `loader_dynsym`, `loader_dynsym_is_process_callable`, `loader_dynclose`), `dynsmf_session.spl` (`DynSmfSession`, `dynsmf_default_manifest`), `dynsmf_component_bridge.spl` (`dynsmf_component_catalog`, `dynsmf_component_startup_plan`), `smf_enums.spl`, and `guest_dlopen.spl`, distinct from cross-hosted compiler plugins. | `smf_probe` `to_contain("loader_dynopen_smf_library_bytes_for_arch")` |
| `REQ-HOST-DYN-SIMPLEOS-004` | `P4b` emits release SimpleOS cross/guest plugins with zero `bm_spy_emit` instrumentation calls and matches `P4a` 3-fn ELF/SMF output bytes. | `p4b.bm_spy_call_count` `to_equal(0)`, `p4b.elf_sha256` `to_equal(p4a.elf_sha256)` |

## 5. Negative & Fault-Injection Matrix

- `--p4-phase` given a failing `P4a` plugin (`SBP_STATUS_UNSUPPORTED`, missing `SBP1` magic, wrong `host_triple`, tampered sha256, or `0` spy trace events) -> `G-P4A-DYN-SPY-SANITY` returns `FAIL` and `P4b` never starts.
- `--profile=prod --release --xray` -> rejected with `TARGET-PROFILE-E-CONFLICT`.
- Windows `gnu` host loading `msvc` `.dll` -> rejected with `SPL-PROVIDER-ABI-001`.
- macOS unsigned `.dylib` or modified after `codesign` -> rejected by `DynLib.load_checked` / `dynamic_loader.spl`.
- OpenBSD/FreeBSD `P3`/`P4a` attempt with `-ldl` or `PROT_WRITE|PROT_EXEC` -> rejected by BSD link/W^X assertion.
- SimpleOS host triple passed to native `P3` host build on Linux (`native_host_match_required: true`) -> rejected with `STAGE3-E-NATIVE-HOST-MISMATCH`.

## 6. Stop Policy

Verify each platform gate at most once per implementation session (maximum 3 verify/fix cycles per lane). Never mark a platform green from dry-run policy checks alone: `G-P3-HOST-SPY`, `G-P4A-DYN-SPY-SANITY`, and `G-P4B-RELEASE-DYN` require real compiled binary/dynlib execution receipts and non-empty `XraySpyV1` / `BmSpyDrainV1` event logs on the target OS/QEMU host.
