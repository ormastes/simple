# rt_process_run_with_limits has no C runtime owner

Status: closed (P2)

## Summary

`rt_process_run_with_limits(cmd, args, timeout_ms, memory_bytes, cpu_seconds,
max_fds, max_procs) -> (text, text, i32)` is implemented only in the Rust
runtime (`src/compiler_rust/runtime/src/value/sffi/env_process.rs`). No C
owner exists under `src/runtime/`, so a binary linked against the
`core-c-bootstrap` runtime bundle (the bootstrap Stage 2/Stage 3 lane) has
nothing to back the extern.

It also shares the tuple-result defect fixed for the other process owners on
`work/p3fix-spawn4` (b73279a29a7, 87361501e3a, 99146622f97): the Rust owner
returns a registered runtime tuple, while the pure-Simple Cranelift/LLVM lanes
destructure a tuple result by loading words 0/8/16 of the returned handle. No
`*_tuple` raw-block facade or backend remap exists for it. MIR already splits
its `cmd` to (ptr, len) (`text_extern_abi.spl`).

## Scope

Only caller: `src/lib/nogc_sync_mut/sffi/system_hosted_extras.spl:8,13`. Not in
the Stage 3 compiler/CLI closure (no symbol in the phase3-ref Stage 3 binary),
so it does not block the bootstrap.

## Fix direction (owner decision)

Either implement a C owner in `runtime_process.c` (setrlimit for
memory/cpu/fds/procs around the existing `posix_process_run_capture`) plus a
`rt_process_run_with_limits_tuple` facade with a Rust twin and both backend
remaps, or retire the extern if no native consumer needs it.

## 2026-12-08 ARM64 Linux verification (A2-V8)

- **Status:** `wait-verify`
- `test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl`: 7/7 PASS (`--mode=interpreter`).
- `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl`: timed out at 55s (`rc=124`).
- Still awaiting rebuilt core-C / Stage-4 runtime bundle end-to-end execution check.

## 2026-12-23 Wave 3 Lane 26 Closure (Linux `aarch64`)

- **Status:** `closed` (fixed; `allowed_common_global`)
- Core-C bootstrap runtime capsule built cleanly (`archive sha256: 7a0f073ea322214fadb0bfd672a8d92d734ddf3166a56469609f2f9c042465ec`, `manifest sha256: 06ead3a437bcc765ae65bee0907154f842e23ef45e884b9726869748c88c5493`, selfcheck `80/80 PASS`).
- Confirmed both `rt_process_run_with_limits` (`src/runtime/runtime_process.c:3151`) and `rt_process_run_with_limits_tuple` (`src/runtime/runtime_native.c:24000`) are exported `T` symbols in `libsimple_runtime.a`.
- Added `src/runtime/test/process_run_with_limits_selfcheck.c` and executed all 5 cases against the capsule (`echo`, `RLIMIT_NOFILE=64`, timeout kill, empty command rejection, and raw 3-word tuple facade with `RLIMIT_NOFILE=64`): `5/5 PASS`.
- `test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl`: `7/7 PASS` (`--mode=interpreter`).
- `test/01_unit/runtime/process_run_with_limits_c_owner_spec.spl`: `3/3 PASS` both with and without `SIMPLE_CORE_C_RUNTIME_ARCHIVE`.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane26_2026-12-23.md`.
- Note: `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl` remains a full-tree interpreter walk (timed out in prior runs; not claimed passed).
