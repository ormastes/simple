# Wave J Lane 1 — Live Stage-2 Verification & TODO #1455 Closure (2027-01-01)

- **Host:** `linux_x86_64`
- **Admitted Pure-Simple Stage-2 LLVM Binary:**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `6082bb045e6572be1eb6aca7aac008ec0be2198d`
  - `sha256`: `8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`
- **Branch base:** `release/1.0.0` (`525f48a2fe4ccab4e0ea39682ea82d4500ef8495`)

## 1. CLOSED — TODO #1455 (fn-self Stage-2 Verification of Migrated Compiler Sites)

All three acceptance criteria for TODO #1455 are now verified with passing receipts:

1. **`compiler_fn_self_census_clean`** (`rcpt_s4l1c_1455_seed_census_20261218`):
   - `fn_self_scan` on `src/compiler`: `store=0 mutator=0 class_store=0` (4 intentional `CoreLexer.char_slice` scratch mutations annotated `lint:allow(fn_self_mutator)`).
2. **`backend_options_builder_value_unit`** (`rcpt_wj_l1_1455_builder_unit_20270101`):
   - `SIMPLE_LIB=src simple test test/01_unit/compiler/backend/backend_options_builder_value_spec.spl --mode=interpreter`
   - Result: **6/6 PASS, 0 failed, 646ms** (resolves the historical 2026-12-18 `SPL-PAT-001` error in `optimization_passes.spl:74`).
   - Additional `ModuleLoader` v3 `me` wrapper unit verification: `test/01_unit/compiler/loader/aspect_final_unpin_v3_authority_spec.spl` (**9/9 PASS, 0 failed**, exercising `moduleloader_begin_bound_execution_v3` and `moduleloader_associate_final_unpin_v3`).
3. **`stage2_loader_resolver_writeback_verify`** (`rcpt_wj_l1_1455_s2_run_20270101`):
   - `$S2 check src/compiler/70.backend/backend/backend_selector.spl` -> **RC=0**, `165/165` modules (`2:46.59`, Max RSS `2.33 GB`).
   - `$S2 check src/compiler/99.loader/module_resolver/resolution.spl` -> **RC=0**, `172/172` modules (`2:53.97`, Max RSS `2.38 GB`).
   - Live Stage-2 execution probe (`$S2 run probe_1455.spl`):
     - Verified `BackendOptions.jit().with_profiling(true).with_coverage(true).with_pic(false).with_interpreter_mode("classic").with_optimization(OptimizationLevel.Speed)` preserves copy-and-return value isolation (`base.enable_profiling == false`, `o1` and `o2` updated independently).
     - Verified `moduleresolver_new(".", "src").resolve(ModulePath(segments: ["crate", "compiler", "common", "config"]), "src/main.spl")` writes back cache and hit counters across `me` mutations (`resolve_count: 1 -> 2`, `cache_hit_count: 0 -> 1`, `ok=true`).
     - Output: `PROBE_1455_DONE fails=0 c2=2 h2=1 ok=true` (**S2_RUN_RC=0**, `2:31.38`, Max RSS `3,461,972 kB`).

## 2. Honestly Held Open (Live Stage-2 Audit Findings)

- **TODO #968 (Linux Phase 2 Cycle 3 type inference reverification):**
  - Partial Stage-2 `check` results on the 6 cycle-3 files: 4/6 passed (`version_manifest.spl` `0:19.82` `1.26 GB`, `md_dispatch.spl` `1:11.64` `2.08 GB`, `segment_mapper.spl` `1:06.40` `2.07 GB`, `semver_old.spl` `0:05.99` `294 MB`), while `gui_shell.spl` (`done=54/761`, `10.27 GB`) and `module_loader_compat.spl` (`1404` surface files, `3.68 GB`) exceeded the 5-minute check budget; full Stage-2 `compiler_cli_build` producer rerun remains pending. Kept honestly `open`.
- **TODO #1256 (FlatPoolReader MIR lowering native CLI 3-case measurement):**
  - Live `$S2 run` probe importing `MirLowering` pulls in 651 compiler modules and exceeded 5 minutes (`done=92/651`, `7.51 GB` RSS); requires compiled native CLI / `simple_test_runner` measurement. Kept honestly `open`.
- **TODO #923 (Resource SFFI pilot):** Stage-2 `check` stops with `E-SSPEC-CHECK` and pilot methods remain deferred past 1.0.0. Kept honestly `open`.
- **TODO #1247 (Raw SFFI unsafe ratchet):** `check-raw-sffi-unsafe-ratchet.shs` still reports `FAIL current=10580 new=175 stale=0` (including frozen `src/os`). Kept honestly `open`.
