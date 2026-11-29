<!-- codex-design -->
# System Test Plan: Per-Platform Host-Static P3 Spy-Debug & P4 Debug-Spy-First -> Release Backend Dynlibs

**Status:** planned (2026-11-29).  
**Detail Design:** `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§9).  
**Master Plan:** `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§20).

## 1. Objective

Verify end-to-end across **Common, Linux, Windows, macOS, BSD, and SimpleOS** that:
1. Unified POSIX `#!/bin/sh` `scripts/bootstrap/build-phase3-phase4.shs` (with thin `.sh`/`.bat` wrappers resealed in `config/check/bootstrap_protected_scripts.sdn`) drives `P3` -> `P4a` -> `P4b` without bashisms or platform-skip loopholes.
2. **Phase 3 (`G-P3-HOST-SPY`)** builds a host-only static-lib CPU compiler (`--mode one-binary`, `libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero `src/plugins`) in **spy debug mode ONLY** (`--profile=dev --debug --no-strip --xray`), passing bounded `Hello` and non-empty `XraySpyV1` / `BmSpyDrainV1` edge capture.
3. **Phase 4a (`G-P4A-DYN-SPY-SANITY`)** runs **first** in Phase 4, builds `simple-debug` + debug core `dynlib`s + all host-supported debug spy backend `dynlib`s (`libbackend_<name>-<host_triple>-v1-debug.<dll|dylib|so>` + `.provider.sdn`), validates `SBP1` descriptor + `SPL-PROVIDER-ABI-001` admission, compiles a 3-fn fixture via `--backend-plugin`, verifies target IR/object/RTL/kernel output AND non-empty `XraySpyV1` / `BmSpyDrainV1` trace events, and blocks `P4b` on any mandatory failure.
4. **Phase 4b (`G-P4B-RELEASE-DYN`)** runs **only after `P4a` PASS**, builds `simple` Release CLI + release core `dynlib`s + Stage-5 essential tools + release backend `dynlib`s (`libbackend_<name>-<host_triple>-v1.<dll|dylib|so>`) with `--profile=prod --release --strip` and zero `--xray` sleds.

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

### 4.1 Common (`REQ-HOST-DYN-COMMON-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-COMMON-001` | Unified POSIX `build-phase3-phase4.shs` (`sh -n`, `--dry-run`, sealed wrappers in `bootstrap_protected_scripts.sdn`) executes `P3` (`one-binary` + `backends_host_only` + `--profile=dev --debug --no-strip --xray`) before `P4a`, and `P4a` before `P4b`. | `plan.p3_link_mode` `to_equal("one-binary")`, `plan.p3_has_xray` `to_be(true)`, `plan.p4_order` `to_equal("p4a_then_p4b")` |
| `REQ-HOST-DYN-COMMON-002` | `provider_entry_v1.c` forwards to `spl_provider_*_v1` and `spl_backend_plugin_descriptor_v1` returns `SBP1` wire decoded by `loader.spl` (zero synthetic descriptor projection). | `descriptor.bridge_projected` `to_be(false)`, `admit_status` `to_equal("OK")` |
| `REQ-HOST-DYN-COMMON-003` | `P4a` builds `libbackend_<name>-<triple>-v1-debug.<ext>` (`--emit-shared --profile=dev --debug --no-strip --xray`), compiles 3-fn fixture via `--backend-plugin`, and records non-empty `XraySpyV1` trace events; `P4a` failure blocks `P4b` (`p4b_invoked` is `false`). | `p4a.spy_event_count` `to_be_greater_than(0)`, `blocked.p4b_invoked` `to_be(false)` |
| `REQ-HOST-DYN-COMMON-004` | `P4b` builds `simple` + Stage-5 essentials + `libbackend_<name>-<triple>-v1.<ext>` (`--profile=prod --release --strip`, zero `--xray`), passes 3-fn output parity with `P4a`, and `native/mod.spl` excludes non-host ISAs under `@when(arch = ...)`. | `p4b.xray_symbol_count` `to_equal(0)`, `p4b.output_text` `to_equal(p4a.output_text)` |

### 4.2 Linux (`REQ-HOST-DYN-LINUX-001..004`: `gnu` vs `musl`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-LINUX-001` | `P3` host static + spy debug supports `{x86_64,aarch64,riscv64gc}-unknown-linux-gnu` and `{x86_64,aarch64,riscv64gc}-unknown-linux-musl` (`stage3-native-host-link-policy.shs` & `provider_host_triple` auto-detect musl vs glibc instead of hardcoding `gnu`) with `libsimple-primitive-linux-<cpu>.a`, `@when(arch = ...)` ISA gating, and writable ELF `.data.xray_fn_slots` fallback on musl/riscv64 where `libclang_rt.xray.a` is absent. | `p3.archive_name` `to_start_with("libsimple-primitive-linux-")`, `p3.spy_event_count` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-LINUX-002` | `P4a` links `simple-debug` and debug spy `.so` plugins dynamically against `libc` / `ld-musl-<arch>.so.1` (never `-static` on musl, where static `libc.a` stubs `dlopen`), allows `shared == true` (`driver_xray_llvm_link.spl`) with `-fPIC`, `--build-id=sha1`, `-z start-stop-gc`, and scans loaded `.so` DSOs via `xray_llvm_image_linux.c`. | `p4a.plugin_ext` `to_equal(".so")`, `p4a.dso_spy_events` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-LINUX-003` | `P4a` validates host-supported plugins (`c`, `wasm`, `vhdl`, cross CPU, and `cuda`/`rocm`/`vulkan` when SDK present) AND enforces cross-libc `gnu <-> musl` isolation (`SPL-PROVIDER-ABI-001` refusal) before `P4b`. | `p4a.admitted_plugins` `to_contain("backend_c")`, `cross_libc_err` `to_contain("SPL-PROVIDER-ABI-001")` |
| `REQ-HOST-DYN-LINUX-004` | `P4b` emits release dynamic `simple` + `libbackend_<name>-<triple>-v1.so` + `.provider.sdn` + `.lib.sdn` with zero `.xray_instr_map` / `.data.xray_fn_slots` sections. | `p4b.xray_section_count` `to_equal(0)` |

### 4.3 Windows (`REQ-HOST-DYN-WIN-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-WIN-001` | `P3` host static (`llvm` backend) + spy debug supports both `x86_64-pc-windows-{gnu,msvc}` and `aarch64-pc-windows-{gnu,msvc}` (`observer_build_route_v1.spl`), using ISA-neutral `rt_perf_cycle_counter` calibration. | `p3.route_kind` `to_equal("WindowsLlvmFlagGuardCandidate")`, `p3.tick_hz` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-WIN-002` | `P4a` enables `verify_stage3_dynlibs` on Windows, builds `libbackend_<name>-<triple>-v1-debug.dll`, and drains per-DLL `__simple_xray_ring_v2` across multiple `LoadLibraryW` handles via `XrayWinEdgeSourceV1`. | `p4a.plugin_ext` `to_equal(".dll")`, `p4a.dll_ring_events` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-WIN-003` | `.provider.sdn` and `provider_gate.spl` enforce `windows_abi: gnu\|msvc` CRT isolation: cross-CRT load is refused with `SPL-PROVIDER-ABI-001`. | `cross_crt_err` `to_contain("SPL-PROVIDER-ABI-001")` |
| `REQ-HOST-DYN-WIN-004` | `P4b` builds release `.dll`s (`mingw` UCRT default and optional `msvc`) via `build-phase3-phase4.bat` -> `build-phase3-phase4.shs` with zero `__simple_xray_*` exports. | `p4b.xray_export_count` `to_equal(0)` |

### 4.4 macOS (`REQ-HOST-DYN-MACOS-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-MACOS-001` | `observer_build_route_v1.spl` admits `aarch64-apple-darwin` / `x86_64-apple-darwin` as `DarwinLlvmFlagGuardCandidate`, wiring `xray_llvm_runtime_darwin.c` (`(__DATA,__xray_fn_slots)`) and `XrayBackendV1.darwin(...)` for `P3` host static spy debug. | `p3.route_kind` `to_equal("DarwinLlvmFlagGuardCandidate")`, `p3.spy_event_count` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-MACOS-002` | `P4a` lifts `driver_xray_llvm_link.spl:33` for Mach-O `.dylib`s, hooks `_dyld_register_func_for_add_image` for `dlopen`ed `libbackend_<name>-<triple>-v1-debug.dylib`, and runs `codesign -s - --force`. | `p4a.plugin_ext` `to_equal(".dylib")`, `p4a.dyld_slot_events` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-MACOS-003` | Unsigned or invalidly signed `.dylib` fails admission cleanly; valid ad-hoc signed `.dylib` passes `SBP1` and 3-fn fixture execution. | `unsigned_err` `to_start_with("BACKEND_PLUGIN_")`, `signed_ok` `to_be(true)` |
| `REQ-HOST-DYN-MACOS-004` | `P4b` builds signed release `.dylib`s (`libbackend_<name>-<triple>-v1.dylib`) with zero `(__DATA,__xray_fn_slots)` sections and zero `__TEXT` self-modification. | `p4b.xray_slot_section_bytes` `to_equal(0)` |

### 4.5 BSD (`REQ-HOST-DYN-BSD-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-BSD-001` | `stage3-native-host-link-policy.{sdn,shs}` and `dynamic*.spl` recognize `freebsd`, `openbsd`, and `netbsd` (`x86_64`, `aarch64`); `build-phase3-phase4.shs` detects `hw.ncpu` on all three BSDs. | `policy.platforms` `to_contain("openbsd")`, `policy.platforms` `to_contain("netbsd")` |
| `REQ-HOST-DYN-BSD-002` | `P3` spy debug uses `BsdLlvmFlagGuardCandidate` + `xray_llvm_runtime_bsd.c` writable ELF data slots (`.data.xray_fn_slots`) compliant with OpenBSD W^X (`wxallowed`), requiring zero `mprotect(PROT_WRITE|PROT_EXEC)`. | `p3.wx_violation_count` `to_equal(0)`, `p3.spy_event_count` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-BSD-003` | `P4a` links debug spy `.so` plugins through `libc` only (`xray_llvm_link_libraries_for_target_v1` emits zero `-ldl` and zero `-lrt`), capturing non-empty `XrayBackendV1.bsd(...)` events. | `p4a.has_libdl` `to_be(false)`, `p4a.spy_event_count` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-BSD-004` | `P4b` emits release `libbackend_<name>-<bsd_triple>-v1.so` + `.provider.sdn` passing `G-P4B-RELEASE-DYN` (FreeBSD validated via `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`). | `p4b.gate_status` `to_equal("PASS")` |

### 4.6 SimpleOS (`REQ-HOST-DYN-SIMPLEOS-001..004`)
| Req ID | Requirement | Primary Assertion / Built-in Matcher |
|---|---|---|
| `REQ-HOST-DYN-SIMPLEOS-001` | `observer_build_route_v1.spl` admits `*-unknown-simpleos` (`x86_64`, `aarch64`, `riscv64gc`) as `SimpleOsBmSpyCandidate`; `driver_xray_policy.spl` lowers `--xray` to `std.spy.bm_spy_emitter`. | `p3.route_kind` `to_equal("SimpleOsBmSpyCandidate")` |
| `REQ-HOST-DYN-SIMPLEOS-002` | `P3` spy debug drains `bm_spy_emitter` via `BmSpyDrainV1` -> `XraySpyV1.ingest()` during QEMU SimpleOS smoke execution, observing `Entry`/`Exit` records (and `Loss` control record on bounded overflow). | `p3.ingested_events` `to_be_greater_than(0)` |
| `REQ-HOST-DYN-SIMPLEOS-003` | `P4a` distinguishes cross-hosted plugins (`libbackend_<name>-<host_triple>-v1-debug.<ext>` targeting `*-unknown-simpleos`) from in-guest `.so` plugins (`libbackend_<name>-<arch>-unknown-simpleos-v1-debug.so`) loaded via `dynamic*.spl` `"simpleos"` -> `guest_dlopen.spl`. | `guest_handle.is_some` `to_be(true)`, `cross_plugin.targets_wire` `to_contain("simpleos")` |
| `REQ-HOST-DYN-SIMPLEOS-004` | `P4b` emits release SimpleOS cross/guest plugins with zero `bm_spy_emit` instrumentation calls and matches `P4a` 3-fn ELF output bytes. | `p4b.bm_spy_call_count` `to_equal(0)`, `p4b.elf_sha256` `to_equal(p4a.elf_sha256)` |

## 5. Negative & Fault-Injection Matrix

- `--p4-phase` given a failing `P4a` plugin (`SBP_STATUS_UNSUPPORTED`, missing `SBP1` magic, wrong `host_triple`, tampered sha256, or `0` spy trace events) -> `G-P4A-DYN-SPY-SANITY` returns `FAIL` and `P4b` never starts.
- `--profile=prod --release --xray` -> rejected with `TARGET-PROFILE-E-CONFLICT`.
- Windows `gnu` host loading `msvc` `.dll` -> rejected with `SPL-PROVIDER-ABI-001`.
- macOS unsigned `.dylib` or modified after `codesign` -> rejected by `DynLib.load_checked` / `dynamic_loader.spl`.
- OpenBSD/FreeBSD `P3`/`P4a` attempt with `-ldl` or `PROT_WRITE|PROT_EXEC` -> rejected by BSD link/W^X assertion.
- SimpleOS host triple passed to native `P3` host build on Linux (`native_host_match_required: true`) -> rejected with `STAGE3-E-NATIVE-HOST-MISMATCH`.

## 6. Stop Policy

Verify each platform gate at most once per implementation session (maximum 3 verify/fix cycles per lane). Never mark a platform green from dry-run policy checks alone: `G-P3-HOST-SPY`, `G-P4A-DYN-SPY-SANITY`, and `G-P4B-RELEASE-DYN` require real compiled binary/dynlib execution receipts and non-empty `XraySpyV1` / `BmSpyDrainV1` event logs on the target OS/QEMU host.
