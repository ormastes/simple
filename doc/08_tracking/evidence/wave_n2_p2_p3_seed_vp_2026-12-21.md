# Wave N2 — P2/P3 Seed VP Bug Verification Report (2026-12-21)

- **Lane:** N2 (`wave-f-worker`)
- **Branch:** `work/rel100-carbon-wave-n2-p2-p3-seed-vp-20261221`
- **Base SHA (`N_BASE`):** `04dc9bed529771fc80356190a9f4af5b0a2c8e00`
- **Host / OS:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Frozen seed:** `<wave-n-base-seed>` (`sha256: 5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a`)
- **Cargo runs:** 0 (seed-only verification lane)

## Dispositions

| Bug ID | Severity | Applicability | Component | Disposition | Dry-run verdict (rc) |
|---|---|---|---|---|---|
| `three_layoutbox_variants_2026-08-10` | P3 | `common` | `app_lib.ui` | **CLOSED (`fixed`)** | `allowed_common_global` (0) |
| `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09` | P2 | `configuration_specific` | `toolchain.bootstrap_seed` | **HELD (`verification_pending`)** | `verification_pending` (1) |
| `tldr_fallback_note_prints_to_stdout_2026-12-09` | P2 | `common` | `compiler.driver` | **HELD (`verification_pending`)** | `refused_contradictory_failure` (1) |
| `driver_test_path_filter_drops_explicit_entry_2026-12-12` | P3 | `common` | `compiler.driver` | **CLOSED (`fixed`)** | `allowed_common_global` (0) |

## 1. `three_layoutbox_variants_2026-08-10` — CLOSED (`fixed`)

### Source unification verification
- `src/lib/common/layout/box_model.spl`: canonical `BoxModel` with `BoxModel.all(margin, padding, border)`.
- `src/lib/common/render_scene/box_types.spl`: imports and re-exports `BoxKind, BoxModel`; `RenderSceneBoxGeometry.spacing: BoxModel`; renamed `RenderSceneBox`; retains `EdgeSizes` view/conversion helpers.
- `src/lib/gc_async_mut/gpu/browser_engine/layout_box.spl`: `BeLayoutBox` embeds `box_model: BoxModel` with backward-compatible spacing accessors/mutators.
- `src/lib/blink/layout/block_flow.spl`: `BlockFlowBox` / `BoxGeometry.spacing: BoxModel`.

### Layout specs (`<wave-n-base-seed> test <spec> --mode=interpreter`)
All 9 layout specs passed (51/51 examples, 0 failures, rc=0):
- `test/01_unit/lib/common/render_scene/box_types_spec.spl`: 4/4 PASS (rc=0)
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_spec.spl`: 4/4 PASS (rc=0)
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_core_spec.spl`: 2/2 PASS (rc=0)
- `test/01_unit/lib/blink/layoutbox_spacing_guard_spec.spl`: 7/7 PASS (rc=0)
- `test/01_unit/browser_engine/layout_box_coverage_closure_spec.spl`: 5/5 PASS (rc=0)
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_box_stored_geometry_spec.spl`: 6/6 PASS (rc=0)
- `test/03_system/browser_engine/layout_box_content_contract_spec.spl`: 7/7 PASS (rc=0)
- `test/01_unit/lib/common/layout/box_model_spec.spl`: 9/9 PASS (rc=0)
- `test/01_unit/lib/blink/block_flow_spec.spl`: 7/7 PASS (rc=0)

### Downstream consumer sweep & specs
- Legacy paths `src/app/simple_browser_page` and `src/lib/gc_async_mut/browser_engine` do not exist; actual files are `src/lib/gc_async_mut/web/simple_browser_page.spl` and `src/lib/gc_async_mut/gpu/browser_engine/`.
- Grepped `src/app/ui.chromium`, `src/app/ui.browser`, `src/os/compositor`, `src/lib/blink`, `src/lib/common/render_scene`, `src/lib/gc_async_mut/gpu/browser_engine`, and `src/lib/gc_async_mut/web/simple_browser_page.spl` for stale `LayoutBox` / `RenderSceneBox` / `BeLayoutBox` references and removed flat spacing field accesses. Zero stale consumer breakages found (`layout_m14_types.spl` / `layout_table.spl` retain the M14 public `LayoutBox` class; `dom.spl` / `layout.spl` read `StyleProps`, not removed `BeLayoutBox` fields).
- Passing downstream specs (12/12 examples, rc=0):
  - `test/01_unit/app/browser/browser_page_loader_spec.spl`: 3/3 PASS (rc=0)
  - `test/01_unit/app/ui/browser_backend_css_pixel_route_spec.spl`: 1/1 PASS (rc=0)
  - `test/01_unit/app/ui/browser_backend_runtime_queue_spec.spl`: 1/1 PASS (rc=0)
  - `test/01_unit/lib/common/web/simple_browser_page_form_helpers_spec.spl`: 3/3 PASS (rc=0)
  - `test/01_unit/lib/common/web/simple_browser_page_spec.spl`: 4/4 PASS (rc=0)
- Unrelated pre-existing issues observed (not caused by `BoxModel` unification):
  - `test/01_unit/app/ui.chromium/text_metrics_spec.spl`: 7/14 PASS, 7 FAIL (host serif font selection `LiberationSerif-Regular.ttf` vs `NotoSerif-Regular.ttf`, Chrome-compatible text pixel path assertions; zero `BoxModel`/spacing failures).
  - `test/01_unit/app/ui/browser_backend_pixel_paths_spec.spl`: timed out at 60s (`rc=124`) running full `simple_web_engine2d_render_html_pixels` under interpreter.
  - `test/02_integration/app/ui_browser_log_modes_spec.spl` and `test/02_integration/app/ui_chromium_log_modes_spec.spl`: exit 127 (shell out to missing `bin/simple` in worktree).
- Linked TODO `#1423` is owned by Lane N3; `todo_db.sdn` was not modified.

## 2. `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09` — HELD (`verification_pending`)

- **Specs (`--mode=interpreter`):**
  - `test/01_unit/bugs/raw_int_force_unwrap_tag_shift_spec.spl`: 3/3 PASS (rc=0)
  - `test/01_unit/lib/scv/compile_snapshot_retention_spec.spl`: 9/9 PASS (rc=0)
- **Live probes (`"20672".to_i64()!`, `if-else None`, `-> i64?` fn return, `??`):**
  - Interpreter: `d=20672 o=20672 p=20672 q=20672 d_eq=true o_eq=true p_eq=true q_eq=true` (rc=0)
  - Strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): `d=20672 o=20672 p=20672 q=20672 d_eq=true o_eq=true p_eq=true q_eq=true` (rc=0)
- **Why held:** Prior shard description (`line 3: Pending native verification.`) and investigation log (`line 0: Still gated on Stage-2/3 native verification in src/compiler/.`) explicitly require Stage-2/3 native verification in `src/compiler/`. No Stage-2/3 native binary is available in this zero-Cargo seed lane; recorded `stage2_3_native` criterion with `not_run`, `executed_count=0`, `artifact_digest=""`, and blocker `stage2_3_native_verification_pending`.

## 3. `tldr_fallback_note_prints_to_stdout_2026-12-09` — HELD (`verification_pending`)

- **Source verification:** All three `[tldr-fallback]` diagnostic sites use `eprint`:
  - `src/compiler/80.driver/cache/tldr_summary_v1.spl:83`
  - `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl:445`
  - `src/compiler/80.driver/driver_tldr_import_route_v1.spl:539`
- **Live checks (`<wave-n-base-seed>`):**
  - `test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl` (interpreter): 11/11 PASS (rc=0)
  - Direct run of `test/fixtures/tldr_fallback_stderr/probe.spl` (interpreter): rc=0; stdout=`USER-FIRST row=true counted=1` (no `[tldr-fallback]` tag); stderr=`[tldr-fallback] module=probe.fallback_mod reason=unsupported:print("x")`.
  - `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl` (interpreter): 0/3 FAIL (rc=1) — `semantic: ambiguous call to 'env_get': 4 co-compiled definitions (...) and '<entry file>' neither defines nor imports it` (spec-harness import ambiguity under seed, not stdout fallback regression).
- **Why held:**
  1. Bug doc and prior log (`2026-12-15`) explicitly require a rebuilt Stage 2/3/4 interpret CLI run (`test/04_smoke/selfhosted_interp_seek_argv_probe.spl`). Recorded `stage2_cli` criterion as `not_run` (`executed_count=0`, `artifact_digest=""`).
  2. `test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl` fails 0/3 under the seed due to `env_get` import ambiguity (recorded honestly as `fail` receipt, producing `refused_contradictory_failure` on dry-run).

## 4. `driver_test_path_filter_drops_explicit_entry_2026-12-12` — CLOSED (`fixed`)

- **Fix present at base:** PR #16496 (`9ad0f273150`, commit `9a52dc9887b`) removed the `/test/`, `/tests/`, `/testdata/`, `/doc/`, `/verification/` filter for explicitly supplied entry files in `src/compiler/80.driver/driver_entry_closure_core.spl` (`_driver_collect_sources`) while keeping bulk directory-walk filters intact (`_driver_bulk_source_candidate_allowed`). `driver_source_pipeline_loading.spl:261` (`parse_bootstrap_default_file`) is called only from `parse_bootstrap_default_root` on 5 hardcoded bootstrap roots (`./src/compiler`, `./src/lib/nogc_sync_mut`, `./src/lib/common`, `./src/app/io`, `./src/app/cli/main.spl`). The header of `smf_generate_and_record_real_compile_spec.spl` already cites `driver_test_path_filter_drops_explicit_entry_2026-12-12`.
- **Passing specs (`<wave-n-base-seed> test <spec> --mode=interpreter`):**
  - `test/01_unit/compiler/80.driver/smf_generate_and_record_real_compile_spec.spl`: 3/3 PASS (rc=0, 23s) — real compiles of explicit entries under `build/test/sgrrc_<pid>/` and `build/doc/sgrrc_<pid>/`, plus `build/smf` admit.
  - `test/01_unit/compiler/80.driver/smf_interpret_cache_default_writer_admit_spec.spl`: 11/11 PASS (rc=0, 20s) — CU-015 companion passing spec.
