# JIT-compiled `native_build_main` (~4.15 GB) + `native_build_worker` (~6.08 GB) OOM-kill under 6 GB cap

**Severity:** P1 (resolved; verified under 6 GB direct build budget)
**Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513`)
**Updated:** 2026-12-16 (deployed `vulkan,cuda` seed `380c1296513` in `/home/yoon/dev/simple/bin/local/simple`; direct Site-J 6 GB and full `struct_param_mut_sibling_entry_copy_spec` verified)
**Found by:** seed JIT-demotion verification (`PR #17689`, 2026-12-16)
**Related:** `native_build_main_jit_demotion_keeps_coordinator_interpreted_2026-12-16`, `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`, `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16`

## Observed

After fixing `module_loader.rs` (`resolve_numbered_parts_from_root`) and 15+ `.spl` HIR/closure/visibility gaps (`PR #17689`, merge commit `3b2f68390a7f`), both `src/app/cli/native_build_main.spl --help` and `src/app/cli/native_build_worker.spl --help` run under `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1` with `0` `[jit-fallback]` demotions.

However, with JIT active on the rebuilt bootstrap seed (`/home/yoon/dev/simple-bug-seed-option-arg-guard-gaps-20261216/src/compiler_rust/target/bootstrap/simple`):

1. **Lightweight 1-module `native-build --entry-closure` (`SIMPLE_JIT_STRICT=1`):**
   - `MemoryMax=6G`: coordinator JIT-compiles ~5,400 functions + `70.backend` (`4,221,540 KiB` coordinator peak), spawns worker, and hits cgroup `oom-kill` (`1min 29.114s` CPU).
   - `MemoryMax=12G`: passes (`96.82 s`, `8,142,736 KiB` peak tree RSS; coordinator `4,153,752 KiB`, worker `[mir] 1/1 rss_mib=6077` / `[codegen] 1/1 rss_mib=6085`).
2. **`test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl`:**
   - Hits cgroup `oom-kill` under both `MemoryMax=6G` and `MemoryMax=12G` (`simple test` + interpreted test runner + JIT coordinator + JIT worker exceed `12 GiB` combined).

## Fix & Verification (2026-12-16, commit `8cc700c59cc`)

- `exec_core.rs`: release flattened AST, parser/module-loader/module-resolver caches + `release_thread_heap()` before MIR lowering, and release HIR/MIR thread arenas cleanly around codegen.
- `jit.rs` / `common_backend.rs` / `local_execution.rs` / `shared.rs` / `closure_boxed_entry.rs` / `fresh_closure_factory.rs`: consume `mir.functions` during outlining (`compile_module_consuming` / `expand_with_outlined_consuming`), drop `CodegenBackend` scratch tables via `release_compile_tables` after finalization, and call `release_thread_heap()` in parallel workers.
- Verified on the rebuilt `--profile bootstrap` seed (built from `src/compiler_rust/` with `vendor/cranelift-jit` 128 MiB arena):
  - `SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`: `native_build_main.spl --help` (`exit 0`) and `native_build_worker.spl --help` (`exit 1` internal entrypoint), `0` `[jit-fallback]` demotions.
  - 1-module `native-build --entry-closure` under `MemoryMax=6G`: **PASS** (`92.39 s`, `5,068,528 KiB` / `4.83 GiB`, output binary printed `ok`).
  - Direct Site-J `repro.spl` `native-build --entry-closure` (`SIMPLE_BOOTSTRAP=1`) under `MemoryMax=6G`: **PASS** (`93.28 s`, `5,442,044 KiB` / `5.19 GiB` <= `5.5 GiB` target; binary printed `MUTSIB 7 CONTROL 7 MEKEEP 7 MERECV 5 MUTPARAM 101 RET 7 SINK 7 MERET 7 MEITEM 7 DONE`).

## Next steps

1. Deployed canonical `vulkan,cuda` seed (`380c1296513`) verified:
   - Direct Site-J `native-build --entry-closure` (`SIMPLE_BOOTSTRAP=1 SIMPLE_JIT_STRICT=1`) under `MemoryMax=6G -p MemorySwapMax=0`: `RC=0`, `1:47.19`, peak RSS `5,452,548 KiB` (`5.20 GiB` <= `5.5 GiB`), `DONE`.
   - Direct Site-J `native-build --entry-closure` (`SIMPLE_BOOTSTRAP=1 SIMPLE_MCDC_MODE=on`) under `MemoryMax=6G -p MemorySwapMax=0`: `MCDC_BUILD_RC=0`, `1:56.31`, peak RSS `4,902,436 KiB` (`4.67 GiB` <= `5.5 GiB`), `MCDC_REPRO 7`.
   - Note on test-runner cgroup accounting: running `simple test test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl` inside a single shared `MemoryMax=6G` cgroup OOM-kills (`RC=143`) because the test-runner parent process runs concurrently with the `native-build` child (`MemoryMax=8G`: `1/1 pass`, `1:50.29`, max per-process RSS `4,780,496 KiB` / `4.56 GiB`).
