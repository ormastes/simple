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

### 1a. GUI content wired into the hosted compositor — DONE 2026-11-30 (work/gpu-w4-guiwire-20261130)

- `HostCompositor._taskbar_render_input` now renders GUI-session windows through
  `gui_session_content_frame_selected(.., web_backend_name)`: the same backend the
  owning `Engine2dCompositorBackend` selected (`SIMPLE_GUI_BACKEND`, unset ⇒
  `software`) and already hands to Web caches. No new knob. Default unchanged:
  `software`/`cpu`, and the direct compatibility path's `auto`, stay on CPU.
- A GPU backend that cannot be created or cannot prove `device_readback` is
  re-rendered on CPU; the pixel-free receipt (`gui_content_receipts`) carries
  `gpu_fallback_reason`, and the compositor logs
  `[hosted-wm] gui-content-gpu-fallback ...` once per distinct reason.
- Evidence: `test/03_system/gui/gui_content_consumer_backend_spec.spl` (3/3);
  vulkan consumer frame `device_readback`, 0 px vs software. One 152x84 window,
  vulkan,cuda seed, nvidia ICD: software 1636 ms, vulkan 198 ms (both include
  engine creation); full 240x180 compositor frame on vulkan 1398 ms.
- DONE 2026-11-30 (work/gpu-w5-guiperf-20261130): per-window engine reuse.
  `GuiContentEngineCache` (`gui_content_renderer.spl`, field
  `HostCompositor.gui_content_engines`) keeps one Engine2D per GPU-rendered GUI
  window keyed by (window, size, backend), released on close/detach, resize,
  backend change, a failed frame and `close_gpu_surface`. It shares
  `_gui_render_content_on_engine` with the one-shot producer (same ordered
  executor), rather than `GuiRetainedRenderSession`. That session creates its
  engine with the non-strict `create_with_backend` and hardcodes `[]`
  images. CPU
  lanes never enter the cache. Spec: `test/03_system/gui/gui_content_retained_engine_spec.spl`
  (red: created=4, handles 4/36/48/60; green: created=1, handle constant).
  Seed sha256 8bbad247f3b46666 (63259176 B), nvidia ICD, 152x84 window:
  - Window, vulkan, frames 2..50 (`simple run` probe):
    - Median 36 -> 2 ms, p95 530 -> 3 ms, mean 144.8 -> 2.6 ms. Before,
      device creation spiked frames to 597 ms.
    - RSS over 50 frames: +3262 MB -> +27 MB.
    - The device handle changed every frame before (19/80/135/...). It is
      constant after.
  - Full 240x180 compositor frame, vulkan: steady mean 776 -> 689 ms
    (30 frames each). The after run at 50 frames has median 692 ms, and RSS
    goes 1,599,832 -> 1,580,068 kB, so it is flat. The before run was also
    flat over 30 frames. The absolute RSS offset between runs is within
    run-to-run noise (about 85 MB between identical runs), so it is not
    attributed. Software is unchanged: 4894 -> 4841 ms.
  - A software-window probe also grows about 26 MB per frame, both before
    and after. That growth is not on the GPU path and is not yet triaged.
- Open (review of the retained cache, 2026-11-30; not fixed in this lane):
  - A minimised GUI window keeps its retained engine; no frames are drawn
    while it is minimised, and the engine is freed only on close, resize,
    backend change or failure.
  - `prepare_gpu_surface_replacement` does not release GUI content engines.
    A surface/provider replacement keeps the per-window devices from before.
  - `close_gpu_surface` returns `false` before `release_gui_content_engines()`
    when `frame_ack_pending` is set, so a teardown attempted mid-ack keeps
    the engines until a later successful close.
- Open:
  - The SimpleOS compositor (`src/os/compositor/compositor.spl`) and desktop
    shell (`shell_runtime_methods.spl runtime_content_frames`) still use the
    CPU `gui_session_content_frame`. In-guest Engine2D has no GPU selection:
    GPU backends are refused in-guest (`engine2d_baremetal_hardware_refusal`)
    and the host-GPU lane renders the parent composition on the host. Offloading
    guest GUI content needs the host-GPU protocol to carry child GUI content.
    That is not done, and it is not verified on a real board.
  - A `SIMPLE_GUI_BACKEND=vulkan` process logs one
    `unproven-readback:cpu_mirror` CPU fallback on its first GUI frame (the
    cold-frame item below).
  - The timings above are single samples on the Rust seed (64143176 bytes,
    2026-11-30 17:21). Re-measure p50 on a self-hosted build after session reuse
    lands.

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

## 3. Chrome event/animation goldens — DONE (2026-12-01, work/gpu-w5-chrome-20261130)

File: `tools/electron-shell/html_layout_compare_app.js`.

- DONE: `--capture-chrome <out> --suites events,animation --device-scale K`
  writes all 7 goldens and `ev_anim_capture.json`.
  - ev01 is clicked with a real `sendInputEvent` mouse click at the button
    centre; the handler's banner text is checked. The scrolled golden is
    checked at `scrollY == 120`.
  - anim01 is captured at t = 0, 150, 300 and 500 ms by a Web Animations
    pause plus `currentTime` seek; the paused state is checked. No
    wall-clock sleeps are used.
  - Frames that must differ are asserted to differ.
  - Chrome runs with `--force-device-scale-factor=K --hide-scrollbars`.
- DONE: the compare app scores event and animation frames at device scale K
  (`--device-scale 4` gives 384 dpi), through one new readback entry,
  `simple_web_layout_render_html_readback_engine2d_result_at_device_scale`.
  - That entry covers time and scroll, and it gives the CPU oracle the same
    engine2d-software pipeline.
  - `--require-chrome` fails a frame that has no golden.
    `--chrome-baseline <file>` ratchets near12 per `frame@lane`, failing
    a drop of more than 0.05 points.
- DONE: the "page-scroll readback-result entry" gap below is closed by the same
  entry. A JIT probe shows vulkan and cuda scroll frames are
  `device_readback` with 0 px vs software at k=1 and k=4, scroll 0 and 120.
- Animation, measured at dpr4 with a JIT run (no fallback):
  - Lanes: software, vulkan and cuda.
  - Per frame: `chrome_near12 = 99.76%` for every frame and lane.
  - GPU vs oracle: 0 px mismatch on every frame.
  - Baseline:
    `examples/browser/html_layout_compare/chrome_event_animation_near12_baseline.Linux-aarch64.dpr4.txt`.
- DONE: the events suite runs under JIT.
  - The abort was a JsLogger/LogLevel module split.
  - The empty document was a seed JIT nested-pattern miss, worked around.
  - See `doc/08_tracking/bug/compare_app_events_jit_loglevel_abort_2026-11-30.md`
    and `doc/08_tracking/bug/seed_jit_nested_enum_pattern_miss_2026-12-01.md`.
  - Committed-path ev01 near12 on all three lanes: 99.87 before, 99.85 after
    the click, 99.92 scrolled. Every lane is 0 px from the oracle.
- OPEN, unexplained: GPU engine creation is refused intermittently inside the
  spec.
  - Engine2D now prints `[engine2d] backend <b> unavailable, using cpu:
    <reason>`.
  - The spec reports such a lane as `not exercised in this run (<reason>)`.
    It never passes it as compared.
  - Final 10 runs on 05c8d6904ae: the spec passed 10/10.
    - cuda: `CUDA context creation failed before 2D render kernel load` in
      6/10 runs.
    - vulkan: `vkCreateDevice ... 5 attempt(s): VK_ERROR_INITIALIZATION_FAILED`
      once (first frame only).
    - vulkan probe child: failed once.
  - Refusal rate: cuda was refused in 1/10 spec runs before the rebase onto
    05c8d6904ae and in 6/10 in the first post-rebase loop.
  - The final-HEAD loop (b2f52a3a8f5 plus docs) ran an hour later: 10/10
    passed, every lane was exercised, with 0 refusals and 0 px mismatches.
  - The refusals cluster in time windows, not in code. The trigger is open.
  - Not reproduced in about 50 direct runs, all 0 refusals, with the same
    binary and dpr4. What was varied:
    - three-lane loops under 12G and 24G cgroups;
    - probe -> measured sequences;
    - the test runner's SIMPLE_* vars set;
    - after Electron;
    - children of a JIT `process_run_bounded` parent;
    - `DISPLAY=:99` vs unset, A/B 6+6.
  - A child spawned by the spec has the same `/proc/self/limits`, signal
    masks, caps and cgroup as a shell child, and its parent holds no nvidia
    fds.
  - So far the refusals happen only for children of the interpreted spec
    process under `test`.
  - The spec excuses ANY `[engine2d] backend <b> unavailable` reason (in the
    measured run; a probe refusal must also be the lane's only FAIL), so a run
    can pass with a GPU lane not compared. It always prints `not exercised in
    this run (<reason>)` when that happens.
  - There is no Simple-side CUDA retry pattern to mirror; the vkCreateDevice
    retry lives in the Rust seed. Some failures persist for the whole
    process, so no retry was added.
- DONE 2026-12-01 (work/gpu-w6-chromefix-20261201 + Batch-13 #13162 follow-up), review holes of #13149/#13162:
  - Probe lanes: `compare_probe_lane_verdict` drops a GPU lane only on a clean
    `rc == 1` refusal (`VERDICT: FAIL`, `n == 0`, no timeout, `[engine2d] backend <b> unavailable`
    printed, at least one `FAIL lane <b> ... requested but not exercised: demoted_to=` row,
    and every FAIL is that lane's own refusal row). A probe crash, timeout, `rc == 0` with
    `VERDICT: FAIL`, invalid `frames <= 0`, GPU-vs-oracle mismatch, or silent cpu fallback
    FAILs closed instead of dropping the lane or falsely passing.
  - `--chrome-baseline` with 0 Chrome frames compared now FAILs unless the
    run passes `--chrome-optional` (no caller passes it today). The spec
    prints `[chrome-ev-anim] VERDICT <suite> chrome: <n> frame(s) compared`
    or `... not exercised (<reason>)` for every suite.
  - The near12 baseline reader fails on a duplicate key (was last-wins).
  - Engine2D prints the refusal line once per (backend, reason) per process
    (bounded at 64 keys), not every frame on a demoted lane. The web fast
    path still recreates a demoted engine every frame on purpose, so a
    recovered device is picked up.
  - Still open: Electron is not installed on this aarch64 host, so the Chrome
    half was verified only as `not exercised`.
- OPEN: the first Vulkan dpr4 frame once differed from the oracle by 96 px.
  See `doc/08_tracking/bug/vulkan_first_frame_96px_parity_flake_2026-12-01.md`.
- Spec:
  `test/03_system/app/simple_web/feature/chrome_event_animation_gpu_compare_spec.spl`.
  - It runs the app as a JIT child process, one child per suite.
  - It prints `not exercised` when Electron or an X display is missing.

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
- PARTIAL 2026-11-30 (work/gpu-w5-guiperf-20261130). The specs are
  `test/05_perf/{gui/gpu_offload_gui_perf_spec,graphics_2d/gpu_offload_2d_perf_spec,browser/gpu_offload_web_perf_spec}.spl`,
  with the helper `test/helpers/gpu_offload_perf_ratchet.spl` and the budgets
  in `test/05_perf/gui/gpu_offload_perf_budgets.sdn`.
  - Met: each lane has its own spec. Each spec is started by
    `bin/simple test <file>` or by the VS Code "Simple Tests" explorer, which
    runs `simple test <file>` from the workspace folder. Each spec checks
    0 px parity and `device_readback` on every steady-state frame. A
    regression beyond the permille ratchet fails the spec, and a missing
    budget row fails closed. The IDE launch is documented in
    `doc/00_llm_process/feature_expert/ui_gui/skill.md`.
  - Unmet, p50/p95: the specs print the steady-state median (p50) only. With
    3-5 frames, a p95 would not be meaningful.
  - Unmet, not-exercised lanes: these print `not exercised` and do not fail.
    No way to declare a requested lane exists yet (a lane is selected by
    probe).
  - Met after the rebase onto `a6264450956`: web runs the `vulkan`, `cuda`
    and `cuda_vulkan` lanes, all with `device_readback` and 0 px. An earlier
    draft hardcoded web cuda as `not exercised` without running it; that was
    wrong.
  - Engine-keyed budgets: rows are `<lane>_permille` (interpreter,
    `simple test`) and `<lane>_jit_permille` (JIT,
    `SIMPLE_JIT_SPEC_ENTRY=1 simple run <spec>`). Under the JIT, the small
    2D and web scenes are at or above software (2D vulkan 1470, cuda 3084,
    cuda_vulkan 1223; web vulkan 978, cuda 1860, cuda_vulkan 899 per mille).
    Only GUI vulkan wins, at 278. `cuda_vulkan` has JIT rows only, because
    the interpreter cannot initialise it.
  - Unmet, CUDA GUI: the `cuda` and `cuda_vulkan` GUI lanes are not
    ratcheted because of a parity defect; see
    `doc/08_tracking/bug/cuda_gui_content_parity_7764px_2026-11-30.md`
    and `test/05_perf/gui/gpu_offload_gui_cuda_parity_spec.spl`
    (`@tag:in-development`, RED).
  - Unmet, in-development skip: the deployed seed runner recognises the tag.
    It prints `IN-DEVELOPMENT EXPLICIT ...`, but it treats every file under a
    directory target as explicit, so `simple test test/05_perf/gui/` still
    reports that file as failed. `in_development_explicitly_targeted` says a
    directory target must get the neutralised (skip) semantics. Neutralisation
    has not been observed outside a whole-suite run.
  - Unmet, Simple IDE: no test-run action was found in the Simple IDE
    (`src/app/editor`, `src/app/ide`). Only the VS Code extension runs specs.

## 7. Carbon research

- Scope to confirm with the owner: either the Apple Carbon/macOS legacy
  windowing path (relevant to the Metal presenter in item 2) or the Carbon
  language's GUI/interop approach.
- Acceptance:
  - A research note in `doc/01_research/ui/gpu_offload/` comparing it with the
    engine2d presenter model.
  - It ends with a keep/drop recommendation and the decision recorded by the
    owner.

## 8. Compare app run blocker — RESOLVED

- `web_multi_script_engine.spl:521` applied `if val Some(a) = li` to an `i64`,
  which stopped `bin/simple run src/app/html_layout_compare/main.spl` before
  any render. Fixed in `8d9137f6e68`, which uses the Option-returning
  `parse_i64`.
- Kept as acceptance: `--suite all --compare-backends software,vulkan,cuda_vulkan`
  reaches its `VERDICT:` line.

## Gate decision (Fable review, 2026-11-30)

- A GPU lane counts as exercised only with `source=device_readback`.
- `engine.spl`'s viability probe also accepts `host_cache_after_device_present`
  and `host_cache_after_device_copy`. Those sources are deliberately NOT
  accepted by the compare-app gate.

## Contract gaps the compare app still reports as `not exercised`

Closed in `bb8d918f8e0`: `simple_web_layout_render_html_readback_engine2d_result_with_images`
(with the degraded retry) and `..._readback_engine2d_result_at_time_with_images`.
Both are exported, and the app now uses them.

Still open:

- DONE 2026-11-30 (work/gpu-w5-chrome-20261130): page scroll has a
  readback-result entry. It is
  `simple_web_layout_render_html_readback_engine2d_result_at_device_scale(.., scroll_y, ..)`,
  and the CPU scroll oracle is engine2d-software, not the standalone renderer.
- DONE 2026-11-30 (work/gpu-w3-v14-20261130): the `.ui.sdn` path no longer
  renders through `BrowserBackend`. The compare app builds one full-CSS document
  (`browser_full_css_document_html`) and renders every lane, CPU oracle
  included, through `_compare_render_html_lane`, so `v14` vulkan is
  `device_readback` with 0 mismatches. Open: the v14 software oracle takes
  ~595 s and vulkan ~201 s (other pages ~2 s), and `main.spl` drops to the
  interpreter on the existing `cuda_available` ambiguity; needs a perf todo.
- A cuda_vulkan handoff counter on the parked web engine, for the harness's
  `handoffs_per_frame` (item 4).

## Standalone software renderer vs engine2d-software divergence (found 2026-11-30)

**Evidence:** on `v01` (520x340, no images), `simple_web_layout_render_html_software_pixels_with_images`
differs from `simple_web_layout_render_html_readback_engine2d_result_with_images(.., "software", ..)`
by 13094 px (max channel delta 125), while engine2d `vulkan` == engine2d `software` bit-exactly
(0 px). Seed: vulkan,cuda Rust seed built from this branch; `VK_ICD_FILENAMES` = nvidia ICD.
The compare app now uses engine2d-software as its CPU oracle, so GPU parity is judged against
the pipeline the GPU lanes actually offload.

**Todo:** decide which CPU pipeline is the Chrome-parity reference and converge the other
onto it (or delete it). **Acceptance:** both CPU entries produce identical pixels on all 25
compare pages, or one entry is removed and its callers
(`chrome_vs_simple_web_layout_compare_spec.spl`, `img_opacity_chrome159_spec.spl`,
`simple_ide_gui_liquid_working_spec.spl`) are migrated.

## First Vulkan web frame of a process is not offloaded (found 2026-11-30)

**Evidence:** `html_layout_compare --compare-backends software,vulkan --filter v13,v01` reports
`v01 backend=vulkan exercised=false source=cpu_mirror` (0 px mismatch), but `--filter v02,v01`
reports `v01 ... source=device_readback` and `VERDICT: PASS`. The first Vulkan frame of a
process is served from the CPU mirror; pixels are correct, offload is not. **Todo:** make the
cold first frame take the device path (or prewarm the shared Vulkan session before the first
web frame). **Acceptance:** the first page of a fresh process reports `device_readback`.

## CUDA web lane always falls back to CPU (found 2026-11-30)

**Evidence:** layout suite with `--compare-backends software,vulkan,cuda` on the vulkan,cuda
seed: every cuda row `exercised=false source=cpu_fallback` (~13-24 s/page), while the 2D spec
exercises cuda with `device_readback`. Its fallback pixels also differ from the engine2d
software oracle (6595-29123 px), so the CUDA web fallback is not the engine2d CPU path.
**Acceptance:** cuda web rows report `device_readback` with 0 mismatches.
**Update 2026-11-30 (after #13132/#13114/#13136, tree `a6264450956`):** on the 320x200
perf page, `cuda` and `cuda_vulkan` render `device_readback` with 0 px on both
`simple_web_render_html_to_readback_with_engine2d_backend` and the compare app's
`simple_web_layout_render_html_readback_engine2d_result_with_images`. They are ratcheted
in `test/05_perf/browser/gpu_offload_web_perf_spec.spl`. The compare-suite rows above have
not been re-run in this lane.

## CUDA GUI content is 7764 px off the oracle while reporting success (found 2026-11-30)

**Evidence:** the 152x84 settings-form GUI scene renders on `cuda` with `device_readback` and
no fallback reason, but 7764 of 12768 px differ from software. This happens on the one-shot
producer and on the retained engine; Vulkan is 0 px. A `SIMPLE_GUI_BACKEND=cuda` compositor
therefore shows wrong pixels and reports a clean frame. **Bug:**
`doc/08_tracking/bug/cuda_gui_content_parity_7764px_2026-11-30.md`. **Acceptance:**
`test/05_perf/gui/gpu_offload_gui_cuda_parity_spec.spl` (in-development) is green. Then cuda
joins the GUI perf ratchet.

## 2026-12-01 — interpreter cuda_vulkan (done)

- Interpreter Vulkan rows now share the runtime device (seed change in
  `interpreter_extern/gpu_vulkan_runtime_device.rs`); `simple test` exercises
  cuda_vulkan: 2D 13-17 permille of software, web 917-937, 0 px every frame.
- Follow-ups from review (not blockers): cap the `download` readback allocation
  by buffer size; update the stale ring-ownership comment in
  `interpreter_extern/mod.rs`; the Rust routing test calls `rt_vulkan_shutdown`
  on process-global state (may flake under parallel Vulkan tests).

## 2026-12-01 — CUDA GUI glass parity (done) + finding

- Fixed: theme producer gave cuda / cuda_vulkan no glass capability, so the GUI
  window surface painted a flat fill 7764 px off while reporting device_readback.
- Finding: the plain `cuda` lane has no device glass kernel; the glass is a CPU
  twin over a full-frame `read_pixels`. Interpreter: about software speed
  (915 permille). JIT: still 2.6x faster than software (379 permille) but slower
  than vulkan (about 200) and cuda_vulkan (266, uses the Vulkan device glass).
  Follow-up: a CUDA glass kernel (blur + saturate + rounded composite), with
  the CPU twin `engine2d_draw_ir_glass_material_pixels` as the oracle.

## 2026-12-09 Apple M4 Wave 3 Verification (TODOs 409, 610)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`), `libspl_metal.dylib` (`07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), `tmp/w3_metal_native_verify` (`4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **TODO 409 (ordered font spans):** Verified natively in `[3a] ordered_font c1=true c3=true sub=true src=device_readback len=6144 nonbg=544 mismatches=0` (`backend_metal.spl` comment updated).
- **TODO 610 (`MetalBackend3D` `MTLArgumentEncoder` + `MTLBuffer` bind groups):** Fixed `create_storage_buffer`/`create_texture`/`create_texture_ex`/`create_sampler` in `src/lib/gc_async_mut/gpu/engine3d/backend_metal.spl` to allocate positive resource IDs when `metal_dev_handle > 0` instead of short-circuiting on `emu_* == -1`. Verified natively in `[4] engine3d b3_ok=true lid=4 bg_id=5 ab_h=65599 ab_len=24 gpu_val=3405643781 after_destroy=0` (`0xCAFE0005` compute shader readback through encoded argument buffer) and `backend_metal3d_bind_group_spec.spl` (`2/2 PASS` under `simple_test_runner --mode=interpreter`).

## 2026-12-18 Owner Lifecycle Triage (`TODO#988`, Wave 2 Lane B)

Triage of the marker-only `TODO#988` umbrella note against the current tree (`work/rel100-w2-b-20261218`):

| Section / Item | Verified Code Status (2026-12-18) | Owner Lifecycle Decision |
|---|---|---|
| **1 / 1a. GUI content offload & cache teardown** | **Partially resolved:** `HostCompositor.close_gpu_surface` (`src/os/compositor/host_compositor_core.spl:2318-2322`) and `prepare_gpu_surface_replacement` (`host_compositor_core.spl:2341-2347`) now call `self.release_gui_content_engines()`; `start_deferred_gui_devices()` (`host_compositor_core.spl:2324-2335`) and `GuiContentEngineCache.start_deferred_devices()` (`src/lib/gc_async_mut/ui/gui_content_renderer.spl:878`) landed deferred device startup. Minimized-window engine retention remains in `GuiContentEngineCache`. | Close resolved teardown/deferred-init items; route SimpleOS in-guest compositor offload (`src/os/compositor/compositor.spl`, `phase1_frozen`) to `https://github.com/ormastes/simple-os` (`config/check/frozen_migrated_sources.sdn`). Self-hosted 1280x720 p50 re-measurement remains open on Vulkan/CUDA GPU hosts. |
| **2 & 7. Metal offload prep & Carbon research** | **Implementation landed, research notes open:** Unified Metal 2D/Web/GUI offload landed (`src/lib/common/gpu/metal_2d_web_gui_offload_contract.spl`, `src/lib/gc_async_mut/gpu/engine2d/{metal_resident_2d,gui_metal_scene_offload}.spl`, `simple_web_layout_engine2d_fast.spl:232-339,1967`, `doc/04_architecture/ui/metal_2d_web_gui_gpu_offload_architecture.md`, `doc/05_design/ui/metal_2d_web_gui_gpu_offload_design.md`, `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl`) and was M4-verified 2026-12-09. However, `doc/01_research/ui/gpu_offload/` lacks `metal_seam_audit.md` and a Carbon keep/drop note, and `src/app/html_layout_compare/main.spl:884-885` still omits a `metal` CLI backend option. | Keep Metal compare-lane wiring + research note cleanups as focused follow-ups in the GPU/UI lane; close the broad prep marker. |
| **3. Chrome event/animation goldens & flakes** | **Bug resolved; env gap remains:** `doc/08_tracking/bug/vulkan_first_frame_96px_parity_flake_2026-12-01.md` is **FIXED (P2)** (2026-12-08). Intermittent child-process GPU refusals under interpreted `test` and Electron absence on headless CI remain environment-specific. | Handled by existing spec fail-closed / `not exercised` contract (`chrome_event_animation_gpu_compare_spec.spl`). |
| **4. M3 `cuda_vulkan` handoff batching** | **Partial:** `backend_cuda_vulkan.spl:103-107,427-434,532-539` and `engine.spl:1936-1946` track and expose `cuda_vulkan_frame_handoffs()` / `cuda_vulkan_last_frame_handoffs()`, but `simple_web_layout_engine2d_fast.spl` and `src/app/html_layout_compare/` do not yet export `handoffs_per_frame`. | Keep open as a concrete web-harness export + 1280x720 p50 <= 1.2x vulkan ratchet item in the GPU/web lane. |
| **5. M6 presenter engine-park drain + RSS budget** | **Open:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_engine2d_presenter.spl:608-615` retains `# TODO(P2,ui): no production caller invokes this drain (nor the fast route's web_draw_ir_engine_cache_drain)`. Only test/bench suites call `web_presenter_engine_cache_drain` / `web_draw_ir_engine_cache_drain`. | Tracked directly by the `TODO(P2,ui)` at `simple_web_html_engine2d_presenter.spl:608` (session/surface teardown wiring + RSS budget). |
| **6 & CUDA GUI parity** | **Parity fixed; IDE action migrated:** `doc/08_tracking/bug/cuda_gui_content_parity_7764px_2026-11-30.md` is **FIXED (2026-12-01)** via CPU glass twin (`theme_draw_ir_material.spl`); a native CUDA glass kernel remains an optimization follow-up. `test/05_perf/{gui,graphics_2d,browser}/gpu_offload_*_perf_spec.spl` exist for `simple test` / VS Code; `src/app/ide` is `phase1_frozen` (`https://github.com/ormastes/simple-ide`). | Route Simple IDE test-runner UI to `https://github.com/ormastes/simple-ide`; keep CUDA glass kernel as a low-priority optimization item. |

**Disposition for `TODO#988`:** `completed` — marker-only triage finished; each remaining item now maps to an explicit code site, existing bug/TODO owner, or migrated external repository (`simple-os`, `simple-ide`).

