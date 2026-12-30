# Wave N Lane N3 — Non-OS Verification-Pending TODO Drain Evidence (2026-12-21)

- **Session ID:** `wave-n3-vp-todo-drain`
- **Branch:** `work/rel100-carbon-wave-n3-vp-todo-drain-20261221`
- **Base Commit (`N_BASE`):** `04dc9bed529771fc80356190a9f4af5b0a2c8e00` (`release/1.0.0`)
- **Host / Environment ID:** `linux_aarch64_gb10` (Linux aarch64, NVIDIA GB10 GPU)
- **Frozen Seed Binary (`<frozen-seed>`):** `sha256:5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a` (`stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`)
- **Cargo Runs / Rust Edits / Bug Shard Edits:** **0** (strictly zero-cargo lane; only `doc/08_tracking/todo/todo_db.sdn` + its single `.csm` seal and this evidence file)
- **Shell Script Digests (SHA-256):**
  - `scripts/check/check-web-showcase-4k-receipt.shs`: `3cb0fa499d0b447427e1c8e8bcc672342e3e1e76dbdee296600a04a9a3ae9b5d`
  - `scripts/check/check-sdn-crc32-sealed.shs`: `8b0c0defc7e13f556f9199a14f574e9e927bc55ed15d3a528e28ff04f17118c0`
  - `scripts/check/check-sdn-row-shape.shs`: `6fc5881eb6add47157a704221c084b2d0248bdb78d9772a1f059904f66b85134`
  - `scripts/check/check-tracking-db-unique-ids.shs`: `520240ffaff2abe9bf4ec65a2fc6aa04284360500faef4c1e2d6382da1b47907`
  - `scripts/check/check-todo-seal-sidecar-count.shs`: `5a5d22ebc50c60989ae20aa0a46e76ff42b9b2798bbf4771bcb515b8cdf63c09`
- **Deployed Pure-Simple Binary Status:** `bin/simple`, `bin/release/`, and `build/bootstrap/` are absent in `<worktree>`.

## Summary Table (4 Assigned TODOs: 1 `CLOSED`, 3 `HELD` at `verification_pending`)

| TODO ID | Area | Prio | Applicability | Disposition | Live Evidence at `04dc9bed529` | Unsatisfied Criterion / Blocker |
|---|---|---|---|---|---|---|
| `#1423` | `web` | P3 | `common` | **CLOSED** (`completed`) | **9/9 layout specs PASS (`51/51`)** + **11/11 downstream consumer specs PASS (`150/150`)** + zero stale spacing field accesses across all consumers (2 unrelated pre-existing consumer failures documented below) | None — all acceptance criteria satisfied (`layoutbox_spacing_guard_unit`, `layoutbox_owner_unification`) |
| `#1436` | `web` | P3 | `common` | **HELD** (`verification_pending`) | Gate `--selftest` **6/6 PASS**, `web_showcase_4k_receipt_gate_spec` **3/3 PASS**, `overview_cpu_simd_order_reversal_spec` **1/1 PASS**, `overview_frame_time_sizes_spec` **2/2 PASS**, `overview_4k_render_spec` **1/1 PASS** (`px=8294400 ms=10527 digest=16900bcf nonblank=true vk_init=true cpu_fallback=false`) | `showcase_4k_budget_owner_gate` (`owner_budget_decision`); no owner pin of `WEB_SHOWCASE_4K_FRAME_BUDGET_MS` in repo + pure-Simple Vulkan 4K receipt pending (`blk_n3_1436_owner_4k_budget`) |
| `#1253` | `compiler` | P2 | `common` | **HELD** (`verification_pending`) | **5/5 C parser / `import_c` specs PASS (`97/97`, `rc=0`)** on `<frozen-seed>` (`--mode=interpreter`) | `crit_todo1253_deployed_cli_mcp_lsp` (`stage4_deployed`); `bin/simple` and `bin/release/` absent, `todo:1302` still `open` (`blk_todo1253_deployed_selfhosted_tools`) |
| `#1296` | `cli` | P2 | `common` | **HELD** (`verification_pending`) | `check_diagnostics_contract_spec.spl` **23/23 PASS** (`Duration: 486118ms`, `rc=0`) on `<frozen-seed>` (`--mode=interpreter --no-session-daemon`) | `crit_contract_stage3` (`stage3_cli`); `bin/simple` and `bin/release/` absent, `todo:1302` still `open` (`blk_n3_1296_stage3_full_cli`) |

## Detailed Live Verification Logs (`04dc9bed529771fc80356190a9f4af5b0a2c8e00`)

### `#1423` (`web`, P3) — Closed (`completed`)

- **Source ownership & `BoxModel` unification verified live:**
  1. `src/lib/common/layout/box_model.spl`: canonical `BoxModel` (including `BoxModel.all`) + `BlockLayoutBox`.
  2. `src/lib/common/render_scene/box_types.spl`: `RenderSceneBox` + `RenderSceneBoxGeometry.spacing: BoxModel` + `EdgeSizes` helpers.
  3. `src/lib/gc_async_mut/gpu/browser_engine/layout_box.spl`: `BeLayoutBox` with `box_model: BoxModel` + spacing accessors/mutators.
  4. `src/lib/blink/layout/block_flow.spl`: `BlockFlowBox` + `BoxGeometry.spacing: BoxModel`.
  - Owner design decision recorded in `doc/08_tracking/bug/three_layoutbox_variants_2026-08-10.md`; unification commit `c4fb22896b7` landed on `release/1.0.0`.
- **All 9 layout specs PASS (`51/51`, `rc=0`, `<frozen-seed> --mode=interpreter`):**
  - `test/01_unit/lib/common/render_scene/box_types_spec.spl`: `4 total, 4 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_spec.spl`: `4 total, 4 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_core_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/blink/layoutbox_spacing_guard_spec.spl`: `7 total, 7 passed, 0 failed` (`rc=0`)
  - `test/01_unit/browser_engine/layout_box_coverage_closure_spec.spl`: `5 total, 5 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_stored_geometry_spec.spl`: `6 total, 6 passed, 0 failed` (`rc=0`)
  - `test/03_system/browser_engine/layout_box_content_contract_spec.spl`: `7 total, 7 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/common/layout/box_model_spec.spl`: `9 total, 9 passed, 0 failed` (`rc=0`)
  - `test/01_unit/lib/blink/block_flow_spec.spl`: `7 total, 7 passed, 0 failed` (`rc=0`)
- **Downstream consumer sweep (zero stale `.margin_top`/`.padding_top`/`.border_top` field accesses in `src/app/ui.chromium/engine_merge.spl`, `src/lib/gc_async_mut/web/simple_browser_page.spl`, `src/os/compositor/browser_backend.spl`, `src/app/ui.browser/renderer.spl`, `src/app/ui.browser/backend.spl`, `src/app/ui.browser/event_bridge.spl`):**
  - `test/01_unit/lib/common/web/simple_browser_page_spec.spl`: `4/4 PASS` (`rc=0`)
  - `test/01_unit/lib/common/web/simple_browser_page_form_helpers_spec.spl`: `3/3 PASS` (`rc=0`)
  - `test/01_unit/app/ui/browser_backend_css_pixel_route_spec.spl`: `1/1 PASS` (`rc=0`)
  - `test/01_unit/app/ui/browser_backend_runtime_queue_spec.spl`: `1/1 PASS` (`rc=0`)
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/browser_renderer_hit_test_events_spec.spl`: `8/8 PASS` (`rc=0`)
  - `test/01_unit/browser_engine/layout_paint_contract_pin_spec.spl`: `6/6 PASS` (`rc=0`)
  - `test/01_unit/browser_engine/layout_core_block_flex_chrome159_spec.spl`: `15/15 PASS` (`rc=0`)
  - `test/01_unit/browser_engine/layout_block_node_chrome159_spec.spl`: `77/77 PASS` (`rc=0`)
  - `test/01_unit/app/ui.browser/input_translation_spec.spl`: `9/9 PASS` (`rc=0`)
  - `test/01_unit/app/ui/layout_title_960x640_parity_spec.spl`: `8/8 PASS` (`rc=0`)
  - `test/01_unit/app/ui/web_render_backend_api_spec.spl`: `18/18 PASS` (`rc=0`)
  - **Subtotal:** **150/150 PASS** across 11 passing consumer specs.
- **Unrelated pre-existing consumer failures recorded honestly (not caused by `c4fb22896b7`):**
  - `test/01_unit/app/ui.chromium/engine_merge_spec.spl`: `6/7 passed, 1 failed` (`rc=1`) — construction, layout, and `render_dom_to_scene` examples all passed; the 1 failure is `be_dom_set_style` arity mismatch (3 args passed vs 2 args declared; `engine_merge_spec.spl` predates 2026-12-18).
  - `test/01_unit/app/ui.browser/focus_scroll_input_spec.spl`: `2/3 passed, 1 failed` (`rc=1`) — key translation and `BrowserBackend` CSS layout hit-test cache examples both passed; the 1 failure is `BrowserApp` click-to-focus returning `row_0` instead of `tf_main` (`backend.spl`, `event_bridge.spl`, `app.spl` untouched by `c4fb22896b7`).
- **Closure:** Added explicit `todo_scope_selectors` (`seed_interpreter -> stage=seed`, `owner_design_decision -> stage=seed`), appended passing receipts `rcpt_n3_1423_layout_specs_20261221` (`executed_count=51`) and `rcpt_n3_1423_owner_unification_20261221` (`executed_count=150`), added `todo_disposition` (`completed`), and updated `todos.status` to `closed`. (Linked bug shard `doc/08_tracking/bug/db/three_layoutbox_variants_2026-08-10.sdn` was NOT edited — out of lane ownership.)

### `#1436` (`web`, P3) — Held `verification_pending`

- `sh scripts/check/check-web-showcase-4k-receipt.shs --selftest`: `PASS — selftest 6 4K web-showcase receipt fixtures` (`rc=0`).
- `test/01_unit/app/ui/web_showcase_4k_receipt_gate_spec.spl`: `3 total, 3 passed, 0 failed` (`rc=0`).
- `test/02_integration/ui/web_showcase/overview_cpu_simd_order_reversal_spec.spl`: `1 total, 1 passed, 0 failed` (`rc=0`) — captured `320x180` warm `403 / 406 ms` (`px=57600`, `nonblank=true`), `160x90` cold `1334 ms` / warm `318 / 316 ms` (`px=14400`, `nonblank=true`).
- `test/02_integration/ui/web_showcase/overview_frame_time_sizes_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`):
  - `160x90`: cold `3445 ms`, warm `281 / 259 ms` (`px=14400`, `nonblank=true`)
  - `320x180`: cold `2047 ms`, warm `286 / 287 ms` (`px=57600`, `nonblank=true`)
  - `3840x2160`: cold `8022 ms`, warm `1363 / 1352 ms` (`px=8294400`, `nonblank=true`)
- `test/02_integration/ui/web_showcase/overview_4k_render_spec.spl`: `1 total, 1 passed, 0 failed` (`rc=0`) — `4K px=8294400 ms=10527 digest=16900bcf nonblank=true`, `slot=vulkan@3840x2160 vk_init=true cpu_fallback=false dispatches_last_frame=49 submits=1 fences=1 midframe_flushes=4 readbacks=1 readback_pixels=8294400`.
- **Owner decision check:** `git grep -n "WEB_SHOWCASE_4K_FRAME_BUDGET_MS\|frame_time_budget_ms" doc/ scripts/ test/` confirms NO owner decision pinning a 4K frame-time budget exists anywhere in the repo (gate defaults to `unpinned`).
- **Held honestly:** Added `todo_acceptance` criterion `showcase_frame_time_seed_specs` (`route_ref=seed_interp`, `policy=one_eligible`), `todo_scope_selectors` (`seed_interp -> stage=seed`, `owner_budget_decision -> stage=stage4`), passing receipt `rcpt_n3_1436_seed_measurements_20261221` (`executed_count=7`), `not_run` receipt `rcpt_n3_1436_budget_not_run_20261221` (empty `artifact_digest`), and blocker `blk_n3_1436_owner_4k_budget`.

### `#1253` (`compiler`, P2) — Held `verification_pending`

- All 5 C parser / `import_c` specs PASS **`97/97` (`rc=0`)** on `<frozen-seed> --mode=interpreter`:
  - `test/03_system/compiler/c_parser_spec.spl`: `35 total, 35 passed, 0 failed` (`rc=0`)
  - `test/03_system/compiler/import_c_defines_spec.spl`: `19 total, 19 passed, 0 failed` (`rc=0`)
  - `test/03_system/compiler/import_c_match_spec.spl`: `14 total, 14 passed, 0 failed` (`rc=0`)
  - `test/03_system/compiler/import_c_spec.spl`: `23 total, 23 passed, 0 failed` (`rc=0`)
  - `test/02_integration/compiler/c_header_import_spec.spl`: `6 total, 6 passed, 0 failed` (`rc=0`)
- Appended fresh passing receipt `rcpt_n3_1253_cparser_20261221` (`executed_count=97`).
- Unmet: `crit_todo1253_deployed_cli_mcp_lsp` (`route_ref=stage4_deployed`, `stage=stage4`, `policy=specific_env`); `bin/simple` and `bin/release/` absent, `todo:1302` still `open`, existing blocker `blk_todo1253_deployed_selfhosted_tools` preserved.

### `#1296` (`cli`, P2) — Held `verification_pending`

- `SIMPLE_LIB=src SIMPLE_BINARY=<frozen-seed> <frozen-seed> test test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl --mode=interpreter --no-session-daemon`: **`23 total, 23 passed, 0 failed`** (`Duration: 486118ms`, `rc=0`).
- Appended fresh passing receipt `rcpt_n3_1296_contract_20261221` (`executed_count=23`).
- Selector hygiene & blocker fix: added explicit `todo_scope_selectors` (`seed_interp -> stage=seed`, `stage3_cli -> stage=stage3`) so every non-empty `route_ref` matches a selector, plus blocker `blk_n3_1296_stage3_full_cli`.
- Unmet: `crit_contract_stage3` (`route_ref=stage3_cli`); `bin/simple` and `bin/release/` absent, `todo:1302` still `open`.

## Post-Edit Policy Dry-Runs (`<frozen-seed> src/app/tracking/main.spl close todo <id> --db doc/08_tracking/todo/todo_db.sdn --dry-run`)

- **`#1423`**: `verdict: allowed_common_global`, `covered_by_common: covered_by_common_receipt:layoutbox_spacing_guard_unit:linux_aarch64_gb10, covered_by_common_receipt:layoutbox_owner_unification:linux_aarch64_gb10` (`rc=0`)
- **`#1436`**: `verdict: verification_pending`, `summary: missing passing receipt(s): showcase_4k_budget_owner_gate`, `missing_criteria: showcase_4k_budget_owner_gate` (`rc=1`)
- **`#1253`**: `verdict: refused_wrong_route`, `summary: wrong_route: expected stage 'stage4', got 'seed'`, `missing_criteria: crit_todo1253_c_parser_specs, crit_todo1253_deployed_cli_mcp_lsp` (`rc=1`)
- **`#1296`**: `verdict: verification_pending`, `summary: missing passing receipt(s): crit_contract_stage3`, `missing_criteria: crit_contract_stage3` (`rc=1`)

## Seal Sidecar Update

- Resealed via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`: `todo_db.xxh3_afcaee5b209162d8.csm` -> `todo_db.xxh3_73921970716e6ac5.csm` (single sidecar, `R100` rename).
