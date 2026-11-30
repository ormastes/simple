# TODO: GPU web/GUI offload — Wave 3 follow-ups (filed 2026-11-30, Wave 2 Lane C)

Owner goal: Simple 2D/web/GUI GPU offload on Vulkan and CUDA/Vulkan, never
lower quality, faster than the CPU lane, compared against Chrome with the
chrome/simple-web compare app including event handling and animation.

Context: Wave 1 (2D) landed in #12978. Wave 2 (web) started from the
unverified patch `a43a4621483`. The compare app now gates every GPU lane frame
on device provenance and exits non-zero on any failure
(`src/app/html_layout_compare/parity_gate.spl`, spec
`test/03_system/app/simple_web/feature/gpu_offload_web_vulkan_cuda_spec.spl`).

Each item below names its acceptance evidence. "Exercised" means
`source=device_readback`, `backend_handle>0`, `device_identity>0`, a full-length
frame, and no degraded render. A lane that is not exercised is never a pass.

## 1. W3: GUI content offload

Files: `src/lib/gc_async_mut/ui/gui_content_renderer.spl`,
`src/lib/gc_async_mut/ui/web_render_engine2d_surface.spl`.

- Route GUI content frames through the engine2d Vulkan and cuda_vulkan lanes,
  with the same readback-provenance record that the web path carries.
- Acceptance:
  - A system spec renders at least three GUI scenes (widgets, text, scroll)
    on vulkan and cuda_vulkan.
  - It asserts exercised provenance and 0 pixel mismatches against the
    software lane.
  - p50 frame time is at or below the CPU lane at 1280x720 on this host
    (record the binary identity with the timing).
  - An unavailable lane prints `not exercised`.

## 2. Metal offload prep: seam audit

Files: `src/lib/gc_async_mut/gpu/engine2d/backend_metal*.spl`
(`backend_metal.spl`, `_font`, `_helpers`, `_msl`, `_runtime_ops`).

- Audit every seam that the Vulkan/CUDA web path now relies on:
  - readback `source`, `backend_handle` and `device_identity`;
  - the parked-engine device token in `_web_fast_engine_cached_device_token` and
    `_web_fast_engine_validated_device_token`;
  - health checks in `_web_fast_engine_healthy`;
  - font batch provenance.
- List each seam as present, missing or divergent.
- Acceptance:
  - An audit table in `doc/01_research/ui/gpu_offload/` with file:line for
    each seam.
  - A Metal row added to the compare-app lane list.
  - On a non-Mac host the Metal row prints `not exercised` and the run exits 1
    when Metal is requested. This is the board-runnable rule applied: no
    claimed Metal parity without a macOS transcript.

## 3. Chrome event/animation goldens

File: `tools/electron-shell/html_layout_compare_app.js`.

- The script captures only static layout screenshots: it has no click
  dispatch and no animation time stepping.
- As a result, `chrome_present` is always false for the `events` and
  `animation` suites (`ev01_before`, `ev01_after`, `ev01_scroll120`,
  `anim01_t{0,150,300,500}`).
- Acceptance:
  - The script writes those 7 PNGs into the chrome dir. For animation it uses
    the Web Animations API `currentTime` pause, not wall-clock sleeps.
  - `html_layout_compare --suite all` reports `chrome_present=true` for all 7
    rows, with a recorded near12 percentage per lane.
  - Absent goldens stay "reported, not failed" until a threshold is agreed
    with the owner.

## 4. M3: cuda_vulkan ownership ping-pong batching

- In W1, the cuda_vulkan lane measured p50 11.3 ms against 4.7 ms for vulkan.
  The per-primitive Vulkan<->CUDA ownership handoffs dominate.
- Batch the handoffs per frame (one acquire/release pair per frame), not per
  draw.
- Acceptance:
  - The engine exports a handoff counter that the web harness can read.
    Today `build/gpu-offload-w2/verify_web_offload.spl` reports
    `handoffs_per_frame=-1` because none is exported.
  - At most 2 handoffs per frame on the W1 2D scene and on the web v01 page.
  - cuda_vulkan p50 is at or below 1.2x vulkan p50 at 1280x720, 15 or more
    frames.
  - 0 pixel mismatches against the software lane.

## 5. M6: presenter engine-park drain + RSS budget

- The web fast path parks engines per backend (`_web_fast_engine_slots`).
  Nothing in the presenter
  (`simple_web_html_engine2d_presenter.spl`) drains them at session end.
- RSS has no budget.
- Acceptance:
  - The presenter teardown calls `web_draw_ir_engine_cache_drain()`, and
    `web_draw_ir_engine_cache_live_count()` is 0 afterwards (asserted in a
    spec).
  - The harness bench reports `rss_kb_before`/`rss_kb_after` per lane.
  - A stated RSS budget per lane (proposal: GPU lane at most CPU lane +
    256 MiB at 1280x720) fails the bench when it is exceeded.

## 6. Perf SSpecs runnable from the Simple IDE

- The perf evidence lives in native harnesses under `build/` (gitignored), so
  it is not runnable from the IDE test explorer.
- Acceptance:
  - A `test/05_perf/` SSpec per lane (2D and web) that the IDE test runner
    can start.
  - Each spec prints p50/p95 and the not-exercised lanes.
  - Each spec fails on a not-exercised requested lane or a regression beyond
    the recorded baseline.
  - The IDE launch is documented in the feature wiki.

## 7. Carbon research

- Scope to confirm with the owner: either the Apple Carbon/macOS legacy
  windowing path (relevant to the Metal presenter in item 2) or the Carbon
  language's GUI/interop approach.
- Acceptance:
  - A research note in `doc/01_research/ui/gpu_offload/` comparing it with the
    engine2d presenter model.
  - It ends with a keep/drop recommendation and the decision recorded by the
    owner.

## 8. Compare app cannot run end to end (pre-existing lib bug)

- `bin/simple run src/app/html_layout_compare/main.spl` exits 1 before any
  render, with `error[SPL-PAT-001] ... pattern Some(_) expects Option<T>, found i64`.
- The real site is
  `src/lib/gc_async_mut/gpu/browser_engine/web_multi_script_engine.spl:521`:
  `if val Some(a) = li` with `li = lhs.trim().to_i64()`, which is an `i64`.
  The diagnostic misattributes it to the app's `main.spl`.
- Reproduced identically with the base `a43a4621483` main.spl, so it is not
  caused by the provenance gate.
- Acceptance: `--suite all --compare-backends software,vulkan,cuda_vulkan`
  reaches its `VERDICT:` line.

## Contract gaps the compare app reports as `not exercised` today

These are needed from the engine2d/browser_engine owners (Wave 2 Lanes A/B):

- A readback-result entry for page scroll:
  `simple_web_layout_render_html_readback_engine2d_result_at_scroll(html, w, h, scroll_y, backend) -> SimpleWebLayoutEngine2DReadbackResult`.
- An at-time entry with images:
  `simple_web_layout_render_html_readback_engine2d_result_at_time_with_images(html, w, h, backend, t_ms, images)`.
- The `.ui.sdn` path: `BrowserBackend` must expose its last `Engine2DReadback`,
  with `source`, `backend_handle` and `device_identity`, alongside
  `pixels_argb_u32()`.
- A plain readback-result entry with images and the degraded retry:
  `simple_web_layout_render_html_readback_engine2d_result_with_images(html, w, h, backend, images)`.
  It must use `retry_degraded=true` and carry `render_degraded` and
  `resolved_backend`. The `_engine2d_result_with_images` entry that the app
  uses now runs with `retry_degraded=false`, where the old bare-pixel entry
  used `true`.
- Export `simple_web_layout_render_html_engine2d_result_with_images` and
  `simple_web_layout_render_html_readback_engine2d_result_at_time` from
  `simple_web_layout_engine2d_fast.spl`. They are `pub fn` and importable
  today, but absent from its `export` lines.
