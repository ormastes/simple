# Domain Research: Native Build Modes, Profiles, LTO, and Lightweight Instrumentation

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**Branch:** `release/1.0.0`

## 1. Cross-Ecosystem Comparison

| System | Default Profile | Debug / Optimized Profiles | Linker Routing | LTO Model | Built-in / Agent Tracing |
|---|---|---|---|---|---|
| **Cargo / Rust** | `dev` (`opt-level=0`, `debuginfo=2`, incremental) | `release` (`opt-level=3`, `strip` configurable), `bench`, `test` | Target-aware (`lld`/`mold` via `RUSTFLAGS` / `-C linker`), internal incremental | `off`, `thin`, `fat` (`rustc` runs LLVM ThinLTO/FatLTO) | No runtime-patchable sleds in `rustc`; relies on DWARF/PDB + external profilers |
| **Go (`gc`)** | Optimized + DWARF (`-s -w` opt-in strip) | `-gcflags="all=-N -l"` (unoptimized debug) | Internal `go tool link` by default; `-linkmode=external` opt-in | N/A (`gc` whole-package SSA) | Built-in `runtime/trace` flight recorder & `runtime/pprof`; `-race` compile-time TSAN |
| **Clang / LLVM** | `-O0` | `-O1`, `-O2`, `-O3`, `-g`, `-gsplit-dwarf`, `-gcodeview` | `-fuse-ld=lld\|mold\|bfd` | `-flto=thin\|full` (requires `lld` or `LLVMgold.so` for `mold`/`ld`) | `-fxray-instrument` (ELF/Mach-O; unsupported in upstream Clang for Windows COFF) |
| **Java 21 (HotSpot)** | Tiered C1+C2 JIT + line-number debug | `javac -g` full locals/vars | JVM classloading (`-cp`) | JIT profile-guided inlining at runtime | `-javaagent` (`premain` bytecode instrumentation) & built-in JFR (`-XX:StartFlightRecording`) |
| **Simple (Proposed)** | `dev` (fast edit-build-test, balanced dormant Spy, external debug) | `debug` (LLVM O0, full external debug, broad dormant Spy), `release` (LLVM O3, ThinLTO, strip/external crash symbols) | Internal for `dev`/`debug` once target-qualified; external (`mold` preferred, `lld`/`lld-link`/platform fallback) for `release` | `off`, `thin`, `full` (LLVM bitcode + `lld`/`lld-link`) | Simple Spy (`XraySpyV1`) + LLVM XRay / Windows COFF `.xray$m` flag-guard sleds + proposed Cranelift adapter |

## 2. Key Technical Constraints Identified

1. **LLVM ThinLTO Linker Coupling**: On LLVM 23.x toolchains without `LLVMgold.so`, `ld.lld` / `lld-link` executes ThinLTO/FullLTO natively from bitcode objects, whereas `mold` and GNU `ld.bfd` require `LLVMgold.so`. Therefore, release linker selection must probe actual LTO capability rather than blindly selecting `mold` when `lto != off` and `LLVMgold.so` is absent.
2. **Windows COFF vs ELF Debug & XRay**: Upstream Clang rejects `-fxray-instrument` on Windows GNU/MSVC targets, whereas Simple already implements Windows COFF `.xray$m` sled emission and flag-guard runtime (`src/runtime/xray/xray_llvm_runtime_windows.c`).
3. **Incremental Compilation Speed vs Go**: Go's `go tool compile` + internal `go tool link` achieves sub-second warm builds by keeping compilation single-process, caching stdlib package archives, and avoiding per-file shell-outs/subprocess spawns. Simple's `dev` profile must eliminate double IR passes, `sh -c "which ..."`, `nm` spawns, and serial 45-file C runtime recompilations/validations to beat Go on `dev` compile latency without sacrificing bounds, type, or borrow checks.
4. **Separate Axis Hygiene**: Packaging (`--mode=dynload|one-binary`), bootstrap phase (`phase3|phase4`), target profile (`dev|debug|release`), backend (`llvm|cranelift`), and target triple (`--target`) must remain orthogonal.

## 3. References

- `doc/05_design/simple_native_build_modes.md`
- `doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md`
- `doc/01_research/local/windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md`
- `doc/04_architecture/compiler/bootstrap_build_modes.md`
- `doc/04_architecture/compiler/xray/llvm_semantic_rows_v1.md`
