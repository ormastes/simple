# Pure Simple Startup Selection, Naked Twin & Channel Matrix — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [pure_simple_startup_and_crt_spec.spl](../../../../test/03_system/runtime/pure_simple_startup_and_crt_spec.spl))
**Source SHA-256:** `554d448a55da5bff628671440333a33ba02eb76e282b3e59eb7e53c6d9112469`
**Requirements Covered:** `REQ-PRSB-006`, `REQ-PRSB-007`
**Plan, Architecture & Design:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) · [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md) · [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

## Purpose

System manual verifying authoritative target-triple startup resolution across cross-compilation hosts, presence of the Linux ARM64 `@naked` `start.spl` twin and pure-Simple `crt_common.spl`, fail-closed `CMakeLists.txt` OS/arch validation, negative controls for trailing `ret`/prologue/wrong-target cached objects, and `release/support.sdn` channel matrix readiness.

## Audience

Compiler backend, linker, OS/HAL, and release engineers.

## Scope

Covers hosted vs cross-target startup resolution, module contract restrictions (`SharedLib`, `WasiModule`), object validation negative controls, and RC/stable target matrix gates.

## Assumptions and Preconditions

- [start.spl](../../../../src/runtime/startup/linux/arm64/start.spl), [crt_common.spl](../../../../src/runtime/startup/common/crt_common.spl), and [CMakeLists.txt](../../../../src/runtime/startup/CMakeLists.txt) are present in the checkout.

## Primary Workflow

1. Resolve Linux ARM64 and Windows ARM64 startup entries under cross-compilation with poisoned host defaults and verify `SharedLib` and missing macOS targets fail closed.
2. Validate clean `@naked` object checks against synthetic trailing `ret`, prologue leaks, and wrong-target cached objects, and check `release/support.sdn` channel requirements.

## Unsupported and Limitations

- Native execution of PE/COFF `mainCRTStartup` on a Windows x64/MSVC loader remains gated on a Windows runner.

## Scenarios

- **Cross-Target Selection & CMake Fail-Closed (`REQ-PRSB-006`, `REQ-PRSB-007`):** Resolves `linux/arm64/start.spl` from a Windows host and `mainCRTStartup` COFF for Windows ARM64 from a Linux host; rejects `SharedLib` `_start` and missing macOS twins; verifies `CMakeLists.txt` contains fatal errors instead of silent fallbacks.
- **Object Negative Controls & RC Matrix (`REQ-PRSB-006`, `REQ-PRSB-007`):** Clean object passes; trailing `ret` fails (`NAKED_EPILOGUE_LEAK`), prologue fails (`NAKED_PROLOGUE_LEAK`), wrong-target cache fails (`WRONG_TARGET_OBJECT`), and Linux-only RC fails (`CHANNEL_REQUIRED_TARGET_MISSING`) until `x86_64-pc-windows-msvc` is qualified.

## Evidence Captures

```text
exec captures:
- lin_entry=src/runtime/startup/linux/arm64/start.spl;win_sym=mainCRTStartup;win_fmt=coff;shlib_err=STARTUP_FORBIDDEN_FOR_MODULE;mac_err=MISSING_STARTUP_PROVIDER;arm64_twin=true;crt_spl=true;cmake_fatal=true
- clean_ok=STARTUP_OBJECT_VALID;ret_err=NAKED_EPILOGUE_LEAK;prol_err=NAKED_PROLOGUE_LEAK;wrong_tgt=WRONG_TARGET_OBJECT;rc_linux=CHANNEL_REQUIRED_TARGET_MISSING;rc_win=CHANNEL_MATRIX_READY
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/runtime/pure_simple_startup_and_crt_spec.spl`.

## Generation History

- `2026-12-10`: Authored pure-Simple startup and CRT system manual (`AUTHORED`).
