# Pure Simple Startup Selection, Naked Twin & Channel Matrix — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [pure_simple_startup_and_crt_spec.spl](../../../../test/03_system/runtime/pure_simple_startup_and_crt_spec.spl))
**Source SHA-256:** `092c2420fdd1f3771e948b60e97f3afdcdc17aa8e500c95c663fa3400023ab2f`
**Requirements Covered:** `REQ-PRSB-006`, `REQ-PRSB-007`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying authoritative target-triple startup resolution across cross-compilation hosts for all 17 hosted and baremetal `@naked` `start.spl` twins, pure-Simple `crt_common.spl` and `crt_linux.spl` (plus `crt_linux.c` AArch64/RISC-V syscall support), native Linux AArch64 `-nostdlib` ELF startup/CRT execution evidence (`m1_pilot2_startup_aarch64_2026-12-11.sdn`), fail-closed `CMakeLists.txt` OS/arch validation, negative controls for trailing `ret`/prologue/wrong-target cached objects, and `release/support.sdn` channel matrix readiness.

## Audience

Compiler backend, linker, OS/HAL, and release engineers.

## Scope

Covers hosted (`linux`, `freebsd`, `windows`, `macos`) and `baremetal` (`arm32`, `arm64`, `riscv32`, `riscv64`, `x86`, `x86_64`) startup resolution across all 17 `start.spl` twins, module contract restrictions (`SharedLib`, `WasiModule`), object validation negative controls, native AArch64 ELF execution checks, and RC/stable target matrix gates.

## Assumptions and Preconditions

- All 17 `start.spl` twins under `src/runtime/startup/{linux,freebsd,windows,macos,baremetal}/*/start.spl`, [crt_common.spl](../../../../src/runtime/startup/common/crt_common.spl), [crt_linux.spl](../../../../src/runtime/startup/linux/crt_linux.spl), [crt_linux.c](../../../../src/runtime/startup/linux/crt_linux.c), [crt_baremetal.c](../../../../src/runtime/startup/baremetal/crt_baremetal.c), [CMakeLists.txt](../../../../src/runtime/startup/CMakeLists.txt), and [m1_pilot2_startup_aarch64_2026-12-11.sdn](../../../08_tracking/evidence/m1_pilot2_startup_aarch64_2026-12-11.sdn) are present in the checkout.

## Primary Workflow

1. Resolve Linux ARM64, Windows ARM64, and macOS ARM64 startup entries under cross-compilation with poisoned host defaults and verify `SharedLib`, `WasiModule`, unsupported macOS architectures, and unknown OSes fail closed.
2. Verify all 17 hosted and baremetal `start.spl` twins exist on disk and resolve to their expected CRT, entry symbol, handoff symbol, and object format, check `crt_linux.spl` / `crt_linux.c`, and validate native AArch64 ELF evidence in `m1_pilot2_startup_aarch64_2026-12-11.sdn`.
3. Validate clean `@naked` object checks against synthetic trailing `ret`, prologue leaks, and wrong-target cached objects, and check `release/support.sdn` channel requirements.

## Unsupported and Limitations

- Native execution of PE/COFF `mainCRTStartup` on a Windows x64/MSVC loader remains gated on a Windows runner.

## Scenarios

- **Cross-Target Selection & CMake Fail-Closed (`REQ-PRSB-006`, `REQ-PRSB-007`):** Resolves `linux/arm64/start.spl` from a Windows host, `mainCRTStartup` COFF for Windows ARM64 from a Linux host, and `macos/arm64/start.spl` (`__start`, `macho`) from a Linux host; rejects `SharedLib` and `WasiModule` `_start`, unsupported macOS `riscv64`, and unknown OS `plan9`; verifies `CMakeLists.txt` contains fatal errors instead of silent fallbacks.
- **All 17 Twins, Linux CRT & Native AArch64 ELF Evidence (`REQ-PRSB-006`, `REQ-PRSB-007`):** Confirms all 11 hosted twins and all 6 baremetal twins (`arm32`, `arm64`, `riscv32`, `riscv64`, `x86`, `x86_64` -> `crt_baremetal.c`, `_start`, `__spl_start_bare`) exist on disk and resolve via `select_startup_provider_v1`; confirms `crt_linux.spl` exists and `crt_linux.c` covers `__aarch64__` and `__riscv`; verifies `m1_pilot2_startup_aarch64_2026-12-11.sdn` records `status: "PASS"`, `stdout_observed: "init:main(argc=3,argv1=hello,argv2=arm64):fini"`, `exit_code_observed: 42`, and `negative_control_verdict: "REJECTED_TRAILING_RET"`.
- **Object Negative Controls & RC Matrix (`REQ-PRSB-006`, `REQ-PRSB-007`):** Clean object passes; trailing `ret` fails (`NAKED_EPILOGUE_LEAK`), prologue fails (`NAKED_PROLOGUE_LEAK`), wrong-target cache fails (`WRONG_TARGET_OBJECT`), and Linux-only RC fails (`CHANNEL_REQUIRED_TARGET_MISSING`) until `x86_64-pc-windows-msvc` is qualified.

## Evidence Captures

```text
exec captures:
- lin_entry=src/runtime/startup/linux/arm64/start.spl;win_sym=mainCRTStartup;win_fmt=coff;mac_entry=src/runtime/startup/macos/arm64/start.spl;mac_sym=__start;shlib_err=STARTUP_FORBIDDEN_FOR_MODULE;wasi_err=STARTUP_FORBIDDEN_FOR_MODULE;mac_bad_arch=MISSING_STARTUP_PROVIDER;unknown_os=UNKNOWN_STARTUP_TARGET;arm64_twin=true;crt_spl=true;cmake_fatal=true
- hosted_ok=11;bare_ok=6;total_twins=17;crt_linux_spl=true;crt_c_arches=true;aarch64_evidence=true
- clean_ok=STARTUP_OBJECT_VALID;ret_err=NAKED_EPILOGUE_LEAK;prol_err=NAKED_PROLOGUE_LEAK;wrong_tgt=WRONG_TARGET_OBJECT;rc_linux=CHANNEL_REQUIRED_TARGET_MISSING;rc_win=CHANNEL_MATRIX_READY
```

## Verification and Troubleshooting

- Run `sh scripts/check/check-aarch64-startup-native.shs`.
- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/runtime/pure_simple_startup_and_crt_spec.spl`.

## Generation History

- `2026-12-10`: Authored pure-Simple startup and CRT system manual (`AUTHORED`).
- `2026-12-11`: Updated manual mirror for all 17 hosted/baremetal `start.spl` twins, `crt_linux.spl`/`crt_linux.c`, and native AArch64 ELF evidence (`AUTHORED`).
