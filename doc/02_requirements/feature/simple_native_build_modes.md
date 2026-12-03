# Feature Requirements: Simple Native Build Modes

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**Status:** Approved (from `doc/05_design/simple_native_build_modes.md`)
**Branch:** `release/1.0.0`

## Functional Requirements

| ID | Requirement | Design Section | Verification Target |
|---|---|---|---|
| **REQ-001** | Expose three canonical presets via `--profile=dev|debug|release`, keeping `--mode` strictly for packaging (`dynload|one-binary`), and preserving legacy `--profile=prod`, `--release`, and `-g`/`--debug` aliases. | §1, §3 | Unit (`build_mode_resolver_spec.spl`, `target_profile_spec.spl`) + SPipe |
| **REQ-002** | Implement one shared option resolver (`build_mode_resolver.spl`) used by common driver (`driver_compile_options.spl`), coordinator CLI (`compile_targets.spl`), positional CLI (`bootstrap_main.spl`), focused bootstrap (`bootstrap_focused_native_build_args.spl`), and warm receipt keys (`native_build_warm_receipt.spl`). | §3 | Unit + Integration (`cli_native_build_spec.spl`) + SPipe |
| **REQ-003** | Enforce deterministic precedence from low to high: `preset -> project profiles: (simple.sdn) -> target -> documented env (SIMPLE_LINKER) -> explicit CLI`, and reject unknown or contradictory flags identically across coordinator and positional `native-build` routes before expensive compilation. | §3 | Unit + Integration + SPipe |
| **REQ-004** | Parse `profiles:` (`dev`, `debug`, `release`, `prod`) in `simple.sdn` (`ProjectContext.load_from_sdn` in `src/compiler/80.driver/project.spl`) so project overrides inherit unspecified fields from the preset. | §3 | Unit (`build_mode_resolver_spec.spl`) + SPipe |
| **REQ-005** | Support `--explain-profile` printing each resolved setting, its provenance source (`preset`, `project`, `target`, `env`, `cli`), selected backend/linker tool, and fallback/rejection reason in canonical SDN without launching compilation. | §3 | Unit + SPipe |
| **REQ-006** | Expose `--lto=off|thin|full`, wire LLVM LTO emission + `lld`/`lld-link` linking where qualified, and fail closed with actionable errors on unsupported backends (`cranelift`, `c`) or linkers lacking LLVM bitcode/plugin support (such as `internal` or `mold` without `LLVMgold.so`). | §3, §4 | Unit + Integration + SPipe |
| **REQ-007** | Expose `--spy=off|balanced|full_functions` connected to `driver_xray_policy.spl` (`off` yields byte-identical uninstrumented MIR; `balanced` instruments eligible non-trivial sites; `full_functions` matches explicit `--xray`), preserving `--opt-level` alongside `--profile=debug` and `--spy`. | §3, §5 | Unit + SPipe |
| **REQ-008** | Expose `--debug-info=none|line-tables|minimal|full` and `--debug-storage=auto|embedded|external|split-dwarf|pdb`, propagating directly into LLVM codegen and linker flags without a post-link `strip` subprocess on default `dev`/`debug` builds, and rejecting incompatible target/storage combinations. | §3, §5 | Unit + SPipe |
| **REQ-009** | Expose `--linker=auto|internal|lld|mold|ld|lld-link|native_prefer_mold` with explicit CLI precedence over `SIMPLE_LINKER`, routing `dev`/`debug` cleanly and preserving capability-aware `release` fallback when LTO requires `lld`/`lld-link`. | §3, §4 | Unit + SPipe |
| **REQ-010** | Repair internal linker diagnostics and handling: stop unconditionally failing `internal_elf_unsupported_config_field` / `internal_coff_unsupported_config_field` on `dev`/`debug` when debug policy is compatible, surface actionable errors when external debug/import formats require native linkers, and fix any internal ELF bounds errors. | §2, §4, §6 | Unit + Integration + SPipe |
| **REQ-011** | Fold resolved profile, optimization, LTO, Spy, debug-info/storage, and linker fields into warm build receipts and cache namespaces (`dev`, `debug`, `release`, `phase3-dev`, `phase4-dev`, `phase4-debug`, `phase4-prod`), preserving all existing `phase3`/`phase4` bootstrap contracts. | §6 | Unit (`bootstrap_focused_native_build_spec.spl`, `target_profile_spec.spl`) + SPipe |
| **REQ-012** | Deliver semantics-preserving `dev` compile-speed optimizations (`--help`/`--explain-profile` fast path, single-process small-closure `dev`, avoiding unnecessary `mir_setup:warm_names` / `sh -c "which"` / `nm` / double `opt`+`clang`, Windows sealed runtime `.a`/`.lib` & entry-object caches, bounded ephemeral `dev` fsync) while preserving 100% language, bounds, type, borrow, and checksum semantics. | §6, §7 | Unit + SPipe + Rebuilt Stage 4 Benchmark |
