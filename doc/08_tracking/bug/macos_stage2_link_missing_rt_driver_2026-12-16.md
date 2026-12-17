# macOS Stage 2 link: 25 undefined `rt_driver_*` symbols (2026-12-16)

- **Status:** fix proposed (PR to release/1.0.0 + main)
- **Found:** building Stage 2 on macOS arm64 from `origin/release/1.0.0` `35d9b1fd125`.
- **Symptom:** seed core-C link of Stage 2 fails with 25 undefined `rt_driver_*` symbols.

## Root cause
`core_c_platform_sources` in
`src/compiler_rust/compiler/src/pipeline/native_project/tools.rs` returned the
async driver owners (`platform/async_driver.c` + OS backend) only for Windows.
Its pure-Simple twin `runtime_core_c_platform_sources_v1`
(`src/compiler/70.backend/backend/runtime_compiler.spl`) already lists owners for
windows, linux, macos and freebsd, so seed and Simple had drifted. On macOS (and
FreeBSD, same kqueue dispatch in `async_driver.c`) nothing defined `rt_driver_*`.

## Fix
`core_c_platform_sources` now takes `TargetOS`: Windows -> async_driver + async_windows,
macOS -> async_driver + async_macos, FreeBSD -> async_driver + async_freebsd.
Linux unchanged (seed Linux Stage 2 links today). Simple twin needed no change.

## Verification
- scratch build with the same two files on macOS arm64 produced a working Stage 2 binary;
- `clang -fsyntax-only` of async_driver.c / async_macos.c clean (FreeBSD not
  syntax-checked: no FreeBSD sysroot on the host);
- `cargo check --release --bin simple` clean.
