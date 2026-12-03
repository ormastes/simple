# Architecture: Simple Native Build Modes

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**Design Baseline:** `doc/05_design/simple_native_build_modes.md`
**Related Architecture:** `doc/04_architecture/compiler/bootstrap_build_modes.md`

## 1. Architectural Separation of Concerns

```
  CLI (positional / coordinator / focused / build runner)
          |
          v
  +----------------------------------------------------------+
  |  Unified Build Mode Resolver (00.common/build_mode_resolver.spl) |
  |  Precedence: preset -> project(simple.sdn) -> target -> env -> cli |
  |  Outputs: ResolvedNativeBuildModeV1 + field provenance + SDN explain |
  +----------------------------------------------------------+
          |                          |
          v                          v
  CompileOptions (00.common)    Cache & Receipt Keys (app.cli)
   - profile / release           - profile/phase namespace
   - opt_level / optimize        - lto / spy / debug / linker witness
   - lto / spy_mode              - build_mode_explain.sdn sidecar
   - debug_info_level / storage
   - linker
          |
          v
  +---------------------------+      +-------------------------------+
  | Driver & Backend (70/80)  |      | Linker Router (70.backend/linker) |
  | - driver_xray_policy.spl  |----->| - capability probe & cache    |
  | - llvm_backend_tools.spl  |      | - LTO bitcode & lld/lld-link  |
  | - mir/hir/cache keys      |      | - internal:elf / internal:coff|
  +---------------------------+      +-------------------------------+
```

## 2. Unified Resolver Contract

1. **Single Normalizer**: `build_mode_resolver.spl` replaces ad-hoc per-route option interpretation across:
   - `src/app/io/_CliCompile/compile_targets.spl` (`cli_native_build_option_error`, `CliNativeBuildParsedOptionsV1`)
   - `src/app/cli/bootstrap_main.spl` (`native_build_single_spl_positional`)
   - `src/app/cli/bootstrap_focused_native_build_args.spl` (`focused_native_build_target_profile_v1`)
   - `src/app/cli/native_build_warm_receipt.spl` (`_warm_frontend_identity`)
2. **Legacy Compatibility**:
   - `--profile=prod` and `--release` normalize to `release` preset.
   - `-g` and `--debug` request `debug_info=full` (`TargetDebugRequestV1.Enabled`) and conflict with explicit `--profile=release` / `--profile=prod` unless debug info is explicitly compatible with release policy.
   - `--xray` maps to `spy=full_functions` and enforces `release` conflict rules.
   - `--managed-build-phase=phase3` remains strictly `dev`-only; `phase4` defaults to `prod`/`release` when `--profile` is omitted.
3. **Provenance & `--explain-profile`**:
   - Every resolved field records `(value, source, note)` where `source in {preset, project, target, env, cli}`.
   - `--explain-profile` prints canonical SDN without running SCV inventory scans or spawning workers.

## 3. Linker & LTO Routing Architecture

- **LTO Gate**:
  - `lto=off`: allowed on all backends and linkers.
  - `lto=thin|full`: requires `backend == "llvm"` and an LTO-capable linker (`lld` / `lld-link` / `ld` with LLVM plugin). Explicitly fails closed on `cranelift` or `internal` linker with a concrete diagnostic naming the unsupported capability and working alternative (`--linker=lld` or `--lto=off`).
- **Release Linker Selection**:
  - `auto` / `native_prefer_mold`: prefers `mold` when qualified for the target ABI and LTO is `off` (or LTO plugin is verified present); falls back to `lld` / `lld-link` automatically when ThinLTO/FullLTO requires native LLVM bitcode linking (`LLVMgold.so` absent).
  - Explicit `--linker=mold` fails visibly if `mold` is missing or cannot satisfy requested LTO.
- **Dev/Debug Linker Selection**:
  - Preserves target-qualified defaults while repairing `internal:elf` / `internal:coff` diagnostics and allowing compatible `dev`/`debug` configurations (or actionable fallback guidance when external PDB/split-dwarf is requested).

## 4. `dev` Compile-Speed Fast Path Architecture (Zero Logic Compromise)

- All semantic passes (parse, name resolution, type checking, HIR/MIR lowering, borrow/ownership checks, bounds checks) remain 100% active.
- Speed improvements come strictly from eliminating redundant work and subprocess/IO overhead:
  1. Fast-path `--help` and `--explain-profile` before repository-wide SCV cold-init scan.
  2. Single-process in-process driver execution for small closures (`<= 4` files) in `dev` mode without coordinator double-SCV walk.
  3. Bounded `driver_warm_mir_logical_names_v1` work proportional to active/closure modules rather than scanning unrelated whole-tree dicts on tiny apps.
  4. Direct `PATH` executable lookup replacing `sh.exe -c "which ..."` on Windows + `(path, size, mtime)` toolchain fast-check.
  5. Sealed cached runtime archive (`simple_rt_*.a`/`.lib`) + cached Windows entry-point COFF object + single-pass LLVM object emission + in-process COFF/ELF symbol extraction (replacing `nm` subprocesses).
  6. Bounded ephemeral `dev` write durability (preserving triple `fsync` on managed bootstrap / CAS publication).
