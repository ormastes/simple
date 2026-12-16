# JIT-compiled `native_build_main` (~4.15 GB) + `native_build_worker` (~6.08 GB) OOM-kill under 6 GB cap

**Severity:** P1 (blocks 6 GB site-J gate and seed redeploy)
**Status:** open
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

## Next steps

1. Capture phase-by-phase RSS (`parse`, `module_loader`, `hir`, `mir`, `cranelift-jit`, `finalize`, worker spawn) for 1-module `native-build --entry-closure` under `MemoryMax=12G`.
2. Determine why 1-module `native-build` spawns a separate `6.08 GB` worker instead of staying in-process, and why `native_build_main.spl` JIT compilation reaches `~4.15 GB`.
3. Cut peak RSS so both 1-module and site-J `native-build` pass under `MemoryMax=6G` (and `< 600 s` for site-J).
