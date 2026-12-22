# Wave Q2 Verification Evidence — Font Atlas Helper Visibility Fix (2026-12-22)

- **Lane:** Q2 (`wave-f-worker`)
- **Branch:** `work/rel100-carbon-wave-q2-font-atlas-visibility-fix-20261222`
- **Base SHA (`Q_BASE`):** `6cf648788ca05b658d01734fd5a251a34648fc90`
- **Host:** `linux_aarch64_gb10` (NVIDIA GB10 GPU, headless: `DISPLAY`/`WAYLAND_DISPLAY` unset)
- **Frozen seed (`<tip-seed>`):** `sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5` (zero Cargo builds/tests executed)

## Fix Summary

- **Approach used:** Added `export font_atlas_pixel_count, font_atlas_pixel_at` at the end of `src/lib/nogc_sync_mut/text_layout/font_types.spl`.
  - Preserves all 6 grandfathered functions listed in `scripts/check/private_import_baseline.txt` (`font_execution_plan`, `font_render_batch_atlas_cache_identity`, `font_render_batch_atlas_owner_identity`, `font_render_config_default_for_size`, `font_render_config_identity`, `font_render_config_valid`).
  - Avoids converting `font_atlas_pixel_count` / `font_atlas_pixel_at` to bare-primitive `pub fn`, so `check-primitive-api-added.shs` passes with `0 added` and no `@allow(primitive_api)` workaround was needed.
- **Regression spec added:** `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_pixel_visibility_spec.spl` (imports `FontAtlasPixels`, `font_atlas_pixel_count`, `font_atlas_pixel_at` from `std.gc_async_mut.text_layout.font_renderer`).

## Live Test & Probe Results (on `<tip-seed>`)

| Item | Command / Spec | Verdict | Counts | Duration | Notes |
|---|---|---|---|---:|---|
| Regression | `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_pixel_visibility_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `2/2` | — | Empty atlas count `0`, populated atlas count `3` and exact pixel values read back |
| Regression | `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_pixel_visibility_spec.spl` (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`) | `PASS` (`rc=0`) | `2/2` | — | Zero `font_atlas_pixel*` visibility errors or warnings |
| PR `#19422` check | `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_park_bump_heap_cap_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `2/2` | `588 ms` | Zero regression |
| TODO `#1572` | `test/03_system/app/game/feature/live_window_vulkan_present_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `5/5` | `7640 ms` | Example 4 fixed; `parity_vulkan_available=true`, `parity_backend_name=vulkan`, `parity_readback_source=device_readback`, `parity_mismatches=0`, `live_vk_window_backend=offscreen_compositor`, `0` `font_atlas_pixel*` errors |
| TODO `#1572` | `test/03_system/app/game/feature/web_window_shell_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `3/3` | `365 ms` | Software/shell contract green |
| TODO `#1572` | `test/03_system/app/game/feature/prefab_lifetime_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `3/3` | `2629 ms` | Companion Game SDK lifecycle check green |
| Bug `editor_jit_run_route_blockers_2026-05-28` | `test/01_unit/app/editor/editor_jit_import_resolution_spec.spl` (`--mode=interpreter`) | `PASS` (`rc=0`) | `4/4` | — | Import resolution green |
| Bug `editor_jit_run_route_blockers_2026-05-28` | `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 <tip-seed> run src/app/editor/main.spl --version` | `rc=0` | `1` | — | Printed `Simple Editor v0.1.0`; **0** `font_atlas_pixel_at`/`font_atlas_pixel_count` visibility errors (all 10 cleared); still logs `[engine-demotion] reason=hybrid-interp-splice` covering `103` `rt_*/spl_*` extern symbols |

## Tracking Updates & Honest Refusal Checks

### TODO `#1572` (`doc/08_tracking/todo/todo_db.sdn`)
- Status kept `verification_pending`.
- Marked prior fail receipt `rcpt_p3_1572_live_vk_fail_20261222` as `stale`.
- Appended passing receipts `rcpt_q2_1572_web_shell_20261222` (`3/3`) and `rcpt_q2_1572_live_vk_pass_20261222` (`5/5`).
- Removed resolved blocker `blk_p3_1572_font_atlas_visibility`; retained `blk_p3_1572_interactive_window_soaks` (interactive `DISPLAY`/`WAYLAND_DISPLAY` + `libspl_winit.so` + Stage-4 native binary + 60-min/30-min soaks G6-G8, Q05-Q07).
- Dry-run check (`src/app/tracking/main.spl close todo 1572 --db doc/08_tracking/todo/todo_db.sdn --dry-run`): **`rc=1`**, `verdict: refused_wrong_route`, `missing_criteria: crit_game_sdk_live_window_vulkan_soak:linux_vulkan, crit_p3_1572_interactive_window_soaks:linux_vulkan`.
- Resealed sidecar: `doc/08_tracking/todo/todo_db.xxh3_6849bb974d30cad5.csm` (replaced `xxh3_14f5dd2108afd70e.csm`).

### Bug `editor_jit_run_route_blockers_2026-05-28` (`doc/08_tracking/bug/db/editor_jit_run_route_blockers_2026-05-28.sdn`)
- Status kept `verification_pending`.
- Appended `bug_investigation_logs` line 6, `bug_fix_claims` row, `rcpt_q2_b4_editor_jit_imports_20261222` (`pass`, `4`), and `rcpt_q2_b4_strict_jit_demotion_fail_20261222` (`fail`, `1` — zero-demotion still unmet due to `103` `hybrid-interp-splice` extern symbols).
- Removed resolved blocker `blk_p2_b4_font_atlas_visibility`; retained `blk_p5a_w3_thor` (`src/compiler_rust/compiler/src/codegen/jit.rs`).
- Dry-run check (`src/app/tracking/main.spl close bug editor_jit_run_route_blockers_2026-05-28 --db doc/08_tracking/bug/db/editor_jit_run_route_blockers_2026-05-28.sdn --dry-run`): **`rc=1`**, `verdict: refused_contradictory_failure`, `missing_criteria: crit_p2_b4_strict_jit_zero_demotion`.
- Table shape check (`check-bug-db-table-shape.shs --baseline /dev/null`): `PASS — 25 row(s) checked across 11 table(s), 0 malformed (0 baselined)`.
- Resealed sidecar: `doc/08_tracking/bug/db/editor_jit_run_route_blockers_2026-05-28.xxh3_c59e7d00850eccca.csm` (replaced `xxh3_f05efc3686678a1a.csm`).
