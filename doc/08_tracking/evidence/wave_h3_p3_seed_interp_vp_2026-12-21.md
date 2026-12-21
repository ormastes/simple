# Wave H3 Verification Evidence — P3 Seed-Rebuild Interp/Web/Perf VP Batch B (2026-12-21)

- **Lane:** Wave H3 (`work/rel100-carbon-wave-h3-p3-seed-interp-vp-20261221`)
- **Base commit (`H_BASE`):** `0c85b401ff89d60236981a5f0caab5b2d4fdec65`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`)
- **Cargo runs:** None (per Wave H rule; all live verification ran on `<tip-seed>` with `SIMPLE_LIB=<worktree>/src`).

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `macro_emit_enum_in_function_clobbers_module_statics_2026-12-04` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=interpreter` | **CLOSED (P3)** | `macro/expansion.rs:390` binds emitted enum statics locally in `caller_env`/`BLOCK_SCOPED_ENUMS`. New `macro_emit_enum_block_scope_spec.spl` 2/2 PASS (338ms, RC=0); existing `block_local_enum_statics_repro_spec.spl` 2/2 PASS (298ms, RC=0); `block_enum_lexical_static_scope_prevention_spec.spl` 2/2 PASS (293ms, RC=0). Live probe: `before=7000 r=77 after=7000 after_dunder=7000 nested=71 after_nested=7000`, module `mod_opt_dunder=7`. |
| `match_arm_rebound_pattern_binding_copies_back_2026-12-05` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=interpreter` | **CLOSED (P3)** | `control.rs:217,374` clears dirty names via `CowEnv::clear_dirty_name` before `copy_back_block_writes`. New `match_arm_pattern_rebind_no_copy_back_spec.spl` 2/2 PASS (337ms, RC=0); existing `match_expr_binding_scope_spec.spl` 2/2 PASS (RC=0); `match_binding_dirty_baseline_spec.spl` 1/1 PASS (RC=0). Live probe: `r1=6 v1=0 r2=7 v2=10 r3=6 out3=16 v3=10 r4=6 v4=10`. |
| `web_render_button_device_label_width_skips_measure_cap_2026-11-28` | P3 | `common/reviewed`, `app_lib.ui` | **CLOSED (P3)** | `simple_web_html_layout_renderer_layout_foundation.spl:1397` enforces `FORM_CONTROL_MEASURE_MAX_PX` in the `k > 1` branch. `button_input_device_width_chrome159_spec.spl` 6/6 PASS (1m4.729s, RC=0); companion `button_label_width_chrome159_spec.spl` 6/6 PASS, 1 skipped (Windows Arial C:/Windows/Fonts/arial.ttf absent on Linux host; DejaVu Sans Mono present and passed; 11.120s, RC=0). |
| `seed_per_call_env_rebuild_o_globals_regression_2026-08-21` | P3 | `configuration_specific/reviewed`, `stage=seed`, `execution=interpreter` | **HELD (`verification_pending`)** | **Live O(module globals) scaling still fires on module-top-level calls:** cross-module 20k calls to `helper.bump(i)` from module top-level scale `n=0` 0.243s (`SCANNED=100000`, 5/call) → `n=1024` 1.585s (`SCANNED=20580000`, 1029/call) → `n=4096` 6.103s (`SCANNED=82020000`, 4101/call, `PUBLISHED=0`, 25.1× wall growth; immutable `val g_i`: 0.250s → 6.091s). Calls from inside `fn main()` are flat (`0.242s` → `0.279s`). `check-lint-cost-budget.shs --fixture src/compiler/80.driver/driver_types.spl --budget 60` **FAIL** (RC=1, load=6.70, concurrent simple=1). `env_scope_bucket_hoist_contract_spec.spl` 2/2 PASS (313ms, RC=0). |

---

## 1. `macro_emit_enum_in_function_clobbers_module_statics_2026-12-04` — CLOSED (P3)

- **Source check:** `src/compiler_rust/compiler/src/macro/expansion.rs:390` `publish_emitted_enum_statics` accepts `caller_env: &mut Env` and checks `crate::interpreter::in_local_block_scope()` so function/block-local macro `emit enum` bindings stay local and do not overwrite module enum statics.
- **Direct live probes (`SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - Function-local and nested-`if` `mk!()` emitting `enum Opt` with `Opt.make() == 7` alongside module `Opt.make() == 7000`: `before=7000 r=77 after=7000 after_dunder=7000 nested=71 after_nested=7000` (`RC=0`).
  - Module-level `mk!()` emitting `enum Opt` called via `Opt__make()`: `mod_opt_dunder=7` (`RC=0`).
  - Note: module-level `Opt.make()` (non-dunder) reports `error: semantic: variable Opt not found` (`RC=1`), matching the Rust test `macro_emitted_enum_statics_stay_module_visible` which asserts `Opt__make() == 7`.
- **New CU-015 spec:** `test/01_unit/compiler/interpreter/macro_emit_enum_block_scope_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Result: `SPEC FILE VERDICT: ... outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `338ms`, `RC=0`).
- **Existing CU-015 spec:** `test/01_unit/compiler/interpreter/block_local_enum_statics_repro_spec.spl`
  - Result: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `298ms`, `RC=0`).
- **Additional existing spec run:** `test/01_unit/compiler/interpreter/block_enum_lexical_static_scope_prevention_spec.spl`
  - Result: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `293ms`, `RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/interpreter/macro_emit_enum_block_scope_spec.spl`
  - `prevention=test/01_unit/compiler/interpreter/block_local_enum_statics_repro_spec.spl`

## 2. `match_arm_rebound_pattern_binding_copies_back_2026-12-05` — CLOSED (P3)

- **Source check:** `src/compiler_rust/compiler/src/interpreter/expr/control.rs:217,374` clears dirty tracking via `clear_dirty_name(name)` on `scope_saved_names` (`if val`) and `arm_binding_names` (match expression arms) before `copy_back_block_writes`.
- **Direct live probe (`SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - `r1=6 v1=0` (match arm `val v1 = v1 + 1` leaves outer `v1=0`)
  - `r2=7 v2=10` (match arm `v2 = v2 + 2` leaves outer `v2=10`)
  - `r3=6 out3=16 v3=10` (unrelated outer `out3` still copies back while `v3` stays `10`)
  - `r4=6 v4=10` (`if val MyOpt.Some(v4) = MyOpt.Some(5): val v4 = v4 + 1` leaves outer `v4=10`)
  - `RC=0`.
- **New CU-015 spec:** `test/01_unit/compiler/interpreter/match_arm_pattern_rebind_no_copy_back_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, temp files under `get_temp_dir()`, cleaned up before `expect(...)`)
  - Result: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `337ms`, `RC=0`).
- **Existing CU-015 spec:** `test/01_unit/compiler/interpreter/match_expr_binding_scope_spec.spl`
  - Result: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `RC=0`).
- **Additional existing spec run:** `test/01_unit/compiler/interpreter/match_binding_dirty_baseline_spec.spl`
  - Result: `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 1 total, 1 passed, 0 failed`, `RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/interpreter/match_arm_pattern_rebind_no_copy_back_spec.spl`
  - `prevention=test/01_unit/compiler/interpreter/match_expr_binding_scope_spec.spl`

## 3. `web_render_button_device_label_width_skips_measure_cap_2026-11-28` — CLOSED (P3)

- **Source check:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl:1397` guards the `k > 1` device-scale shaping branch with `(num as i64) * (k as i64) <= (FORM_CONTROL_MEASURE_MAX_PX as i64) * (den as i64)` so huge authored control fonts fall back to oversampling.
- **Classification added:** `common`, `app_lib.ui`, `verification`, `reviewed` (matching sibling `web_render_abspos_containing_block_is_direct_parent_2026-11-29`).
- **Reproducer spec:** `SIMPLE_LIB=<worktree>/src SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150 <tip-seed> test test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl --mode=interpreter`
  - Result: `outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 6 total, 6 passed, 0 failed`, `1m4.729s`, `RC=0`).
- **Companion spec:** `SIMPLE_LIB=<worktree>/src SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150 <tip-seed> test test/01_unit/browser_engine/button_label_width_chrome159_spec.spl --mode=interpreter`
  - Result: `outcome=OK declared>=7 executed=7 passed=6 failed=0 skipped=1 blocked=0 dropped=0` (`Results: 6 total, 6 passed, 0 failed`, `11.120s`, `RC=0`). The 1 skip is host font availability (Windows Arial C:/Windows/Fonts/arial.ttf absent on Linux host; DejaVu Sans Mono present and passed).
- **Note:** Separate glyph-run paint cap defect remains tracked independently in `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl`
  - `prevention=test/01_unit/browser_engine/button_label_width_chrome159_spec.spl`

## 4. `seed_per_call_env_rebuild_o_globals_regression_2026-08-21` — HELD (`verification_pending`)

- **Source check:** `publish_candidate_entries` (`dirty_names ∪ refreshed_globals`) is wired in `src/compiler_rust/compiler/src/value.rs:2631` and `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs:373,406,423,463`.
- **Live scaling probes (`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_PERF_COUNTERS=1` on `<tip-seed>`, 20,000 cross-module calls to `helper.bump(i)`):**
  - **Module top-level `var g_0..g_{n-1}` (calling `bump(i)` from module top-level):**
    - `n=0`: `rc=0 wall=0.243s PUBLISH_GLOBALS_CALLS=20000 SCANNED=100000 NONLOCAL=100000 PUBLISHED=0` (5/call)
    - `n=1024`: `rc=0 wall=1.585s PUBLISH_GLOBALS_CALLS=20000 SCANNED=20580000 NONLOCAL=20580000 PUBLISHED=0` (1029/call)
    - `n=4096`: `rc=0 wall=6.103s PUBLISH_GLOBALS_CALLS=20000 SCANNED=82020000 NONLOCAL=82020000 PUBLISHED=0` (4101/call) — **25.1× wall growth**
  - **Module top-level `val g_0..g_{n-1}` (immutable, calling `bump(i)` from module top-level):**
    - `n=0`: `rc=0 wall=0.250s SCANNED=100000 PUBLISHED=0`
    - `n=1024`: `rc=0 wall=1.557s SCANNED=20580000 PUBLISHED=0`
    - `n=4096`: `rc=0 wall=6.091s SCANNED=82020000 PUBLISHED=0` — **24.4× wall growth**
  - **Inside `fn main()` (calling `bump(i)` from a local frame with `n` module globals):**
    - `n=0`: `rc=0 wall=0.242s PUBLISH_GLOBALS_CALLS=20001 SCANNED=40003 NONLOCAL=3 PUBLISHED=0` (2.0/call)
    - `n=1024`: `rc=0 wall=0.252s PUBLISH_GLOBALS_CALLS=20001 SCANNED=41027 NONLOCAL=1027 PUBLISHED=0` (2.05/call)
    - `n=4096`: `rc=0 wall=0.279s PUBLISH_GLOBALS_CALLS=20001 SCANNED=44099 NONLOCAL=4099 PUBLISHED=0` (2.2/call) — flat
  - **Same-file `fn noop(x) = x + 1` (no cross-module publish):** `PUBLISH_GLOBALS_CALLS=0` across `n=0/1024/4096` (`0.010s / 0.033s / 0.068s`).
- **Pinning gate:** `SIMPLE_LIB=<worktree>/src SIMPLE_BINARY=<tip-seed> sh scripts/check/check-lint-cost-budget.shs --fixture src/compiler/80.driver/driver_types.spl --budget 60 --simple-bin <tip-seed>`
  - Result: `selftest: 4 fixture(s) passed`, `FAIL — 1 fixture(s) checked, lint exceeded its 60s budget on src/compiler/80.driver/driver_types.spl (load=6.70, concurrent simple=1)` (`RC=1`).
- **Existing unit spec:** `test/01_unit/compiler/interpreter/env_scope_bucket_hoist_contract_spec.spl`
  - Result: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`, `313ms`, `RC=0`).
- **Why HELD:** While calls from inside `fn main()` no longer scan all `n` module globals per call, calls from a module-top-level frame still put every initialized `var`/`val` global into `dirty_names`, so `publish_candidate_entries` still scales O(module globals) per call (25.1× wall growth, 82M scanned / 0 published at `n=4096`). In addition, `check-lint-cost-budget.shs --budget 60` still fails, and the previously cited `close_evidence reproducer=build/p3cache/envrebuild/probe_1024.spl` is not an existing `_spec.spl` file. `cargo test -p simple-compiler value_tests` was not run (no Cargo in Wave H).
