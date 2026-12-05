# GPU Offload Check Feature Expert

## Role

Own process knowledge for the **gpu-runnable compile-time check**: verifying at
scan/lint time — not runtime — that web/2D renderer functions are
GPU-offloadable, and maintaining the inventory of what is not. The model is
CUDA `__device__` / SYCL reachability: register root functions as
"must be GPU-runnable" and require the whole transitive call closure to avoid a
ban list of host-only constructs. Staged policy (research doc D4):
**scanner now (Option C, zero compiler changes) → semantic pass later (Option A,
`35.semantics` + `@gpu_runnable` annotation)**. AOP/weave enforcement was
evaluated and rejected as infeasible today (research D2).

## Pipeline Links

- [research](../../skill_command/skills/pipe/research/skill.md)
- [design](../../skill_command/skills/pipe/design/skill.md)
- [impl](../../skill_command/skills/pipe/impl/skill.md)
- [verify](../../skill_command/skills/pipe/verify/skill.md)
- [release](../../skill_command/skills/pipe/release/skill.md)

## Feature Links

- Research (authoritative design): [doc/01_research/ui/rendering/gpu_runnable_compile_time_verification.md](../../../01_research/ui/rendering/gpu_runnable_compile_time_verification.md)
- Plan hook: [doc/03_plan/platform/structural_compute/webrender_gpu_offload_plan.md](../../../03_plan/platform/structural_compute/webrender_gpu_offload_plan.md) § Compile-time offloadability check (W1 lane owns the eventual `@gpu_event` compiler)
- Scanner (landed prototype): [src/app/gpu_lint/gpu_runnable_scan.spl](../../../../src/app/gpu_lint/gpu_runnable_scan.spl)
- Dormant pieces the Option-A pass composes: `src/compiler/35.semantics/gpu_checker.spl`
  (ban list, never wired), `src/compiler/10.frontend/core/alloc_inference.spl:174-194`
  (transitive fixpoint), `src/compiler/35.semantics/noalloc_checker.spl` (manifest template)
- Layer expert: [browser_engine](../../layer_expert/browser_engine/skill.md)
  (owns `src/lib/gc_async_mut/gpu/browser_engine`; the engine2d half has no layer expert yet)

## The tool: how to run

```bash
bin/simple run src/app/gpu_lint/gpu_runnable_scan.spl -- --report=PATH  # full ranked report (default /tmp path)
sh scripts/check/check-gpu-runnable.shs   # warn-only gate; report at build/gpu_runnable_report.txt
```

Productionized 2026-08-02 (`2e3e249e1e3`): scans **top-level `.spl` files** of
`src/lib/gc_async_mut/gpu/engine2d` + `src/lib/gc_async_mut/gpu/browser_engine`,
builds an **owner-aware, import-filtered** call graph (see next section), and
propagates blockage transitively from roots (`is_root_name`: draw primitives,
tile/pixel/glyph checksums, draw_ir exec/apply/dispatch, cull).
Prints a ≤30-line summary to stdout; `--report=PATH` writes the full ranked
report (no session-scratchpad hardcode anymore). The pre-commit-shaped gate
`scripts/check/check-gpu-runnable.shs` runs the same scan and reports BLOCKED
names but is **warn-only** (`gpu_runnable_gate=warn_only_pass`) per the staged
plan `doc/03_plan/ui/rendering/gpu_runnable_check_impl_plan.md` — inventory and
ratchet first, hard-fail only after whitelist calibration settles. Known
caveats (in the report header): dotted calls with unresolvable receivers still
weak-edge to all reachable same-name defs (over-connects taint); the import
filter is a line-based substring match on file basenames (short names like
`mod` over-match; re-exports not followed transitively); trait signature decls
count as empty runnable bodies.

## Ban list / whitelist (scanner `line_violations`)

- **Banned:** text interpolation; `.push(` (list alloc); Dict use
  (`Dict<`/`contains_key`/`keys`/`values`); string ops
  (`split/replace/trim/join/starts_with/ends_with/index_of/to_text/to_upper/
  to_lower/chars/substring`); `print`; io calls (`file_*`, `dir_*`, `http_`,
  `socket`, `shell_run`, `process_run`, `getenv/env_get`, `read_line`);
  closures (`=>`, `\`); higher-order calls (`.map/.filter/.flat_map/.each/.sort`);
  recursion or any call cycle; **non-GPU FFI** — any `*sffi*`, `ffi_*`, `rt_*`,
  `extern_*` not on the whitelist.
- **Whitelisted GPU intrinsics** (`is_gpu_intrinsic`): `vulkan_*`, `cuda_*`,
  `vk_*`, `sffi_vulkan*`, `sffi_cuda*`, anything containing `vulkan_sffi` /
  `cuda_sffi`, and — since `2e3e249e1e3` — `webgpu_sffi_*` and `metal_sffi_*`
  (the earlier banned-FFI classification of metal hits was a calibration gap,
  now resolved deliberately in the whitelist).
- This mirrors `gpu_checker.spl`'s set (heap alloc, literals, closures, string
  machinery, recursion, dyn dispatch, async, throw, yield, print, FFI,
  non-scalar params), which matches the W1 plan's accept/reject table and
  SPIR-V reality.

## Owner-aware graph + overload-taint rule (2026-08-02, `7f9fe07e9be`)

Graph nodes are **per-def `(file, name)`**, with receiver-kind-prefixed
callees:

- **Strong (resolved) edges:** plain/`self` calls resolve same-file first,
  then import-reachable. Cycle detection runs on strong edges ONLY — real
  recursion is always a resolved call. This killed the merged-name self-loop
  false positives: recursion-cycle blocked names **249 → 40**; all five paint
  roots (`clear`, `draw_rect_filled`, `draw_line`, `emu_draw_line`,
  `emu_draw_ellipse`) lost their phantom recursion verdicts and now report
  owner-tagged chains ending in real FFI violations. True-recursion control
  (`be_dom_find_by_id`, self-call `dom_accessors.spl:310`) stays BLOCKED.
- **Weak edges:** dotted calls with unresolvable receivers edge to every
  reachable same-name def EXCEPT the caller — so delegation like
  `engine.clear -> backend.clear` is a **cross edge, never a self-loop**.
  Weak edges skip cycle detection but still propagate the **any-def-blocked
  overload taint**: if any def of N is blocked, every caller of N is tainted.
- **Documented residual:** ambiguous dotted MUTUAL recursion is not
  cycle-checked (weak edges don't feed cycle detection) — the conservative
  trade for −209 false positives.

Option A must still key by name+arity and report per-signature (the
name-keyed `gpu_function_targets` table is a known overload-blind trap,
`hir_types.spl:233-244`).

## Current inventory (scan of 2026-08-02, post owner-aware graph)

4155 defs (3159 unique names, 4155 graph nodes); **1398/3159 names blocked**;
**113 tainted overloaded names**; roots: 28 total → **14 BLOCKED,
14 OFFLOADABLE**. Dominant blockers remain string ops, list-push, and
text-interpolation; recursion-cycle is down to 40 names (was 422 under the
name-merged graph, 249 immediately before the owner-aware fix). Healthy roots
include the vector/bitmap font checksum lanes and draw_ir dispatch-only entry
points; the vulkan clear/draw_line dispatch chain
(`_enqueue_framebuffer_compute`/`_dispatch_framebuffer_checked`/
`_flush_pending_compute`) was cleared by the `b0ef8e6aee5` pending-compute
preallocation (`.push()` growth → 16-slot arrays + live-count cursor).

## Phase-audit reality (2026-08-02 — which phases have real GPU impls)

From the vulkan-lane probe audit (headless RTX A6000 host):

- **Naming-only, no GPU code:** phase 1 HTML tokenize/parse, phase 2 CSS
  "GPU tables", phase 4 style/decl apply (plus silent wall-clock budget drops
  styling, `renderer_core.spl:2556`).
- **Real GPU code but ORPHANED (zero production callers):** the whole
  `gpu_web` lane — phase 3 DOM arena build (CPU oracle + capacity plan only)
  and phase 5 CUDA layout port (`gpu_web/layout/cuda_execution_port.spl:389-433`
  does real PTX load/alloc/dispatch with provenance; CUDA-only, no Vulkan port;
  nothing outside `gpu_web` imports it).
- **Real but gated OFF by default:** phase 6 paint — tile GPU lane
  (`SIMPLE_WEB_TILE_GPU=1`) and presenter GPU-paint (`SIMPLE_WEB_GPU_PAINT` +
  economics gate that declines typical text frames); default html→pixels path
  is CPU software raster even when the caller says "vulkan".
- **Genuine end-to-end GPU:** phases 7-8 — engine2d `backend_vulkan.spl` real
  `vulkan_sffi_*` dispatch, present + `read_pixels_with_source()` provenance
  (probe: `source=device_readback`, positive checksum).

Consequence for this feature: mark/scan effort pays off first on the engine2d
primitive/paint closure (the code that actually reaches a device), and the
inventory doubles as the burn-down list for making phases 1-5 honest.

## Verification commands

### UI performance evidence rules

For Engine2D/web optimization, separately report: retained GPU allocation
bytes/count, upload bytes, readback bytes, submits, fence polls/waits, frames in
flight, damage area, and fallback reason. A backend name or completed host queue
packet is not device execution. Require a device identity plus a backend fence
or timeline receipt. Keep steady device-present measurements readback-free and
run exact pixel capture as a separate correctness sample.

Chrome comparison is admitted only when both Chrome and Simple artifacts are
measured and share interval/sample/viewport/device metadata. Cold Chrome
process-plus-PNG time cannot be divided by warm in-process Simple paint time.
The current `perf_chrome_runner.spl` synthetic ratio is never publishable.

### Renderer comparison admission traps (2026-09-08)

- The selected Vulkan budget is latency-directional:
  `Simple p95 / C p95 <= 2.0`. A threshold expressed as Simple FPS being at
  least 10% of C is a different requirement and must not be used.
- `measured` is not `admitted`. A ratio requires identical fixture/event hashes,
  viewport, RGBA format, timing boundary, warmups/samples, and physical device;
  source/binary identity; real fence completion; a 2–3-slot ring; no fallback;
  and the full allocation/residency/upload/readback/damage receipt. Unknown
  counters are `-1` and reject the row; never coerce them to zero.
- Timed display admits zero framebuffer readback, zero buffer allocation, zero
  full-frame host upload, and no unconditional submit-and-wait. Correctness may
  perform one exact RGBA8 capture after timing. Its byte count is exactly
  `width * height * 4`.
- A blocking `vkWaitForFences` after each timed submit is not asynchronous even
  when three command buffers exist. Observe completion with nonblocking fence
  or timeline polling and report poll and blocking-wait counts separately.
- Never run renderer performance through a Rust seed. `bin/simple` resolving
  under `src/compiler_rust` is an explicit unavailable reason, not permission
  to use a Vulkan-feature seed.

### Chromium oracle SFFI rules (2026-09-08)

The owned reference bridge has exactly five C symbols and remains test-only.
Hash the explicit library before and after load, resolve every symbol once,
validate ABI identity before create, bound request/response storage, and destroy
then close exactly once. Ordinary Simple `[u8]` literals may be boxed and have
no stable native data pointer in the interpreter. Use the canonical one-call
`spl_wffi_call_i64_with_bytes` pin for immutable input and
`rt_byte_array_new_len` for mutable output/length slots. A passing fixture with
`oracle_identity=fixture-not-chromium` proves transport only—never Chrome or GPU.

### Residency and event-driven scheduling checklist

For every claimed GPU-resident renderer path, identify the owner and lifetime
of the device-local target, persistent mapped staging ring, and any readback
buffer. A mapped staging allocation is not a resident render target. The
steady path must not allocate, map/unmap, upload a full framebuffer, or copy a
frame to the CPU. Record allocation count, retained/staging bytes, upload
bytes, and teardown bytes; unknown values are `-1` and fail admission.

When transfer and graphics queues differ, the receipt must identify both queue
owners and the release/acquire barrier (or an explicit single-queue policy),
plus the fence/timeline value that makes the handoff visible. A host queue
packet, backend name, or `submit` return is not a device receipt.

The event path is host-owned: normalize and coalesce events, clip bounded
damage, tag the scene generation, freeze it into one frame slot, and schedule
the next available ring slot. Completion is a nonblocking fence/timeline poll;
only the matching monotonic token retires the slot. Do not drain or wait from
each event, and do not let stale input mutate an in-flight frame.

Parity has two independent lanes. C Vulkan and Simple Vulkan need identical
fixture/event hashes, viewport, format, queue/device identity, warmups, samples,
timing boundary, ring depth, and capture policy. Simple Web and Chrome need an
identical semantic primitive/event trace plus a device-origin receipt. Missing
canonical Chrome library or runner is an explicit **non-admission**; a fixture,
Electron DOM/paint result, or bootstrap diagnostic dylib cannot become a Chrome
GPU ratio.

- Re-run the scanner (above) after any refactor in the two scanned dirs; the
  diff of blocked-name count and per-root verdicts is the ratchet.
- Inventory-mode-first policy: warnings, not errors, until the list is burned
  down (research Part C(5)); the W1 acceptance bar ("exact unsupported
  construct" per rejection) applies to Option A, not this scanner.
- SPipe skill for agents: `.claude/skills/gpu-offload-check.md`.

## Campaign evidence map — seven green GPU-offload lanes (2026-08-02)

Authoritative record (counts transcribed from it, do not re-derive):
[doc/03_plan/platform/structural_compute/webrender_gpu_offload_plan.md](../../../03_plan/platform/structural_compute/webrender_gpu_offload_plan.md)
§ evidence table (lines ~93-102). All spec paths below were confirmed to exist.

| Lane | Spec | Result |
|------|------|--------|
| HTML parser GPU (flat projection, CPU-oracle parity) | `test/01_unit/lib/gc_async_mut/gpu/browser_engine/html_parser_gpu_flat_spec.spl` | 24/24 |
| CSS parser GPU tables (style_block_parse + selector) | `.../css_parser_gpu_tables_spec.spl` | 47/47 |
| DOM build GPU offload | `.../dom_build_gpu_offload_spec.spl` | 38/38 |
| CSS apply + transform (decl_apply lane) | `.../css_decl_apply_transform_spec.spl` | 69/69 |
| GPU script load + animation ticks | `.../browser_script_animation_gpu_spec.spl` | 22/22 |
| 2D rendering GPU offload parity (device provenance) | `test/02_integration/rendering/web_engine2d_gpu_offload_parity_spec.spl` | 17/17 |
| Full-GPU-offload web showcase + capture verification | `test/03_system/gui/web_showcase_full_gpu_offload_spec.spl` | 13/13 |

Supporting gates: engine2d renderer unit spec 23/23, backend resolver spec 6/6
(viable-probe auto-resolution, `b0ef8e6aee5`), plus
`test/01_unit/lib/gc_async_mut/gpu/browser_engine/tile_gpu_lane_spec.spl`
(tile grid + paint).

Read this table together with the **phase-audit reality** section above: a green
lane proves the *parity oracle* holds, NOT that the phase reaches a device.
Phases 1-2 and 4 are still naming-only per that audit.

## Auto-resolution names a lane that must actually serve the frame (2026-08-05)

`Engine2D.detect_best_backend_viable()` promises to commit "only to a PROVABLY
working backend", but its deep probe used to exercise a solid fill and nothing
else — so it was FAIL-OPEN against the render lane's real op set. Measured on
the dual-GPU dev host (TITAN RTX + RTX A6000, Vulkan 1.4):

- `auto` selected **cuda** (its 8x8 fill round-tripped `device_readback`).
- Every real web frame on that lane came back **`source=cpu_fallback handle=0
  identity=0`**. Bisecting the op sequence — clear / fill / sub-blit /
  full-blit / blend-blit all stayed `device_readback`, the **clipped fill**
  flipped it — showed `CudaBackend.set_clip` only mutates the CPU mirror, so
  the next paint takes `_begin_cpu_path`/`_finish_cpu_path` and latches
  `cpu_fallback_used` for the whole surface. Every page with text paints under
  a clip, so on cuda every page was CPU-served.
- `vulkan`/`qualcomm`, the next candidates, served the identical frame
  on-device — and were never reached.

The probe now requires a fill, a **CLIPPED** fill and a `draw_image` blit, all
device-proven, with four disjoint pixel witnesses. Auto now resolves to a lane
whose showcase frame reads back `host_cache_after_device_present` with real
credentials, **bit-identical to the CPU ground truth** (checksum `413538218`,
unique=18, nonbg=5565).

Reading rule for any lane that reports a GPU backend: a resolved lane NAME is
not evidence. Only the readback source is. `resolved=cuda` with
`source=cpu_fallback` is a routing defect, not a host condition.

## Two measurement traps in these lanes (READ BEFORE running or editing)

Both are silent — they produce a plausible wrong answer, not an error. They are
the single most expensive things to rediscover in this campaign.

### 0. A "full GPU offload" suite that silently retargets itself to the CPU

`web_showcase_full_gpu_offload_spec.spl` carried a private
`_executed_render_backend()` that **silently retargeted all 13 examples to the
`"software"` lane** whenever its probe was not `device_readback`. The suite then
printed `13 examples, 0 failures` under a "full GPU offload" title with nothing
in the output disclosing that no pixel had been near a device — and its one
diagnostic field (`probe_source=`) printed EMPTY, because a module-level `var`
written inside an example is not visible when read back (the same trap the
parity gate records; the spec's `_base_px_cache`/`_mutated_px_cache` memos never
worked either). Fixed 2026-08-05: the retarget is gone, the suite runs on the
lane the resolver names, and every example emits exactly one greppable receipt:

```
grep -c '^.showcase-lane. '                -> receipts emitted (expect 13)
grep -c '^.showcase-lane. .*GPU-PROVEN'    -> strict device_readback proofs
grep -c '^.showcase-lane. .*DEVICE-SERVED' -> device-presented frames
grep -c '^.showcase-lane. .*CPU LANE'      -> examples that prove NOTHING
```

**Anchor these.** The closing `[showcase-verdict]` lines name the tokens on
purpose (different prefix, never counted); an unanchored `grep -c 'GPU-PROVEN'`
reads 2 on a run whose true count is 0.

Fail-vs-inconclusive split, deliberately NOT the parity gate's uniform
"inconclusive": a resolver-named **CPU** lane is inconclusive-but-green (genuine
host condition, keeps the suite runnable device-free), while a resolver-named
**GPU** lane that serves a CPU frame is a **hard fail** (`LANE INTEGRITY
FAILURE`) — the resolver broke its own contract.

### 1. `# @exec_limit <N>` — the ONLY way to raise a spec's op cap

`rt_fault_set_execution_limit` called from inside a spec is **INERT**: the
driver reads `SIMPLE_EXECUTION_LIMIT` once at startup
(`src/compiler_rust/driver/src/cli/init.rs:163`), so a spec cannot raise its own
cap in-process. The sanctioned mechanism is the spec-header directive, parsed by
`spec_exec_limit_directive` (`src/app/test_runner_new/test_runner_single.spl:190`)
and forwarded into the child env by the env setup in `main()` (same file,
~line 599):

```
# @exec_limit 2000000000
```

- Plain comment line, anywhere in the file; parser does a raw `find_raw` for the
  literal `"# @exec_limit "` then reads consecutive ASCII digits.
- Non-numeric / absent ⇒ 0 ⇒ no directive.
- **Raise-only**: an already-higher `SIMPLE_EXECUTION_LIMIT` in the environment
  wins; the directive never lowers the cap.
- Live example (and the doc-comment explaining why): `tile_gpu_lane_spec.spl`,
  whose two 600x400 readback + per-tile checksum passes exceed the default
  10M-operation cap.

### 2. Render-budget floor — a tripped budget silently publishes truncated styles

`WEB_RENDER_BUDGET_MS = 10000`
(`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation.spl:81`)
trips under interpreter load and then **silently publishes truncated styles** —
the spec sees a plausible, wrong render, exit 0.

- Sanctioned opt-in: the spec calls
  `simple_web_layout_set_render_budget_floor_ms(900000)`
  (exported at `..._foundation.spl:176`). The setter is **raise-only** (`ms > 0`).
  Scoped-restore counterpart for bounded degraded-retry callers:
  `simple_web_layout_restore_render_budget_floor_ms(ms)` (accepts `>= 0`, so it
  can lower back to "no floor"); read the current floor with
  `simple_web_layout_render_budget_floor_ms()`.
- This is a **calibration knob, not a budget bypass** — the budget still expires
  past the floored deadline.
- **Raising the in-tree default `WEB_RENDER_BUDGET_MS` is forbidden.** Arm the
  floor from the spec instead.
- Live example: `web_showcase_full_gpu_offload_spec.spl` (arms it, 2 call sites).
  In-tree production precedent for the scoped raise/restore pattern:
  `simple_web_layout_engine2d_fast.spl:306`.
- There is also a `SIMPLE_WEB_RENDER_BUDGET_MS` env override read at
  `..._foundation.spl:127`; unset or non-numeric falls back to the default.

## Coverage tooling status

Working `SIMPLE_COVERAGE=1` statement coverage landed as `1a6c1e362a5`
(pure-`.spl` wiring), with the instance-method attribution fix in `d905ebdb7aa`.
Details and the attribution model:
[statement_coverage feature expert](../statement_coverage/skill.md).
Caveat carried by the plan doc: `dom.spl` still measures 1% despite the 38/38
DOM lane exercising it heavily — treat low coverage on a green lane as an
attribution question first.

## Adjacent tooling landed with this campaign

- `src/app/clean/main.spl` — `simple clean`, manual + auto temp/cache cleanup.
  Auto mode is **opt-in via `SIMPLE_AUTO_CLEAN=1`** (runs at `simple build`
  start; `SIMPLE_CACHE_MAX_GB` default 20).

## Vulkan rect batch + pinned-shader workflow (2026-09-11)

- Batch API: `Engine2D.draw_rect_list_filled(rects: [i32], colors: [u32])` —
  frozen host layout `rects[4k..4k+4]`, `colors[k]`. At `n >= 2` it becomes ONE
  compute dispatch reading a GPU storage buffer; below that, and on any decline,
  the F4 per-rect host loop runs with identical pixels.
  Observables: `vulkan_last_frame_dispatch_count()` (rect/framebuffer lanes only,
  read AFTER finalize) and `vulkan_rect_batch_fallback_reason()` (`""` = installed).
- Pinned shader: edit `shaders/rect_batch.comp`, then ALWAYS
  `sh scripts/tool/gen-rect-batch-spirv.shs`, then
  `sh scripts/check/check-rect-batch-spirv-pinned.shs` (fail-closed; no
  glslangValidator = ERROR). The `.spv` is never committed. The pin catches a
  stale blob, NOT a semantic change — the painter-order example in
  `backend_vulkan_rect_batch_edges_spec.spl` is what catches that.
- Open, wall clock is FLAT at 900x760/64 (6.663 -> 6.686 ms): `copy_to_buffer`
  is its OWN blocking queue submit (`vulkan/buffer.rs:338`), so the lane is not
  one submit per frame; host `[u8]` packing has no typed-upload alternative; the
  per-pixel walk is O(bbox x N). All three in
  `doc/08_tracking/bug/vulkan_draw_rect_interpreter_overhead_2026-09-11.md`.

## CPU<->GPU boundary fix campaign (F1/F2, same day)

Plan: `doc/03_plan/ui/gpu_offload/web_vulkan_cpu_gpu_boundary_fix_plan_2026-09-11.md`;
census: `doc/01_research/ui/gpu_offload/cpu_gpu_boundary_census_2026-09-11.md`.

- **Device verification pattern**: `SIMPLE_EXECUTION_MODE=interpreter
  SIMPLE_TIMEOUT_SECONDS=0 bin/release/aarch64-apple-darwin-macho/simple run
  <spec>` (resolved triple for the host), reading
  `observed_device_submit_count` / `observed_device_fence_count` after
  `finalize_compute_frame_no_readback()` — never a static/no-op count.
- **Zero-length-readback vs pixel-mismatch lesson**: `vk2d_bench.spl` used to
  print a hardcoded `status=blocked reason=unconditional-submit-wait` string
  regardless of backend behaviour (fixed:
  `doc/08_tracking/bug/vk2d_bench_hardcoded_block_reason_2026-09-11.md`; now
  `vk2d_verdict()` computes the verdict from real fence-completion counts). A
  run with 0 frames or a fence/frame mismatch is `status=blocked
  reason=zero-frames`/`multi-submit-per-frame:N` — never silently reported as
  a passing pixel comparison. That is distinct from a genuine pixel MISMATCH
  (comparator ran, values disagree): a zero-length readback is an evidence
  gap, not a correctness verdict, and must never be laundered into `passed`.
- **F1** (route-key re-arm): `_web_draw_ir_key` was keyed on a per-mutation
  counter so the sampler route re-armed on every composition generation even
  when geometry didn't change — fixed, see
  `doc/08_tracking/bug/web_draw_ir_sampler_rearms_on_generation_2026-09-11.md`.
- **F2** (mid-frame fences): `draw_text_bg` used to fence-wait before every
  background band on a mistaken pipeline-barrier premise (21 submits/21
  fences for 300 rects + 20 bands); `rt_vulkan_dispatch` already inserts a
  `VkMemoryBarrier` on every dispatch, so the extra fence was redundant and is
  now deleted (1 submit/1 fence) — see
  `doc/08_tracking/bug/vulkan_backend_midframe_fence_and_clip_text_fallback_2026-09-11.md`.
- **Runtime-owned blockers still open** (not fixable in pure Simple without a
  runtime/SFFI change) — read these two bug docs directly rather than trusting
  a paraphrase here: `doc/08_tracking/bug/engine2d_vulkan_pixels_upload_slower_than_cpu_2026-09-11.md`
  and `doc/08_tracking/bug/indexed_field_assignment_unsupported_2026-09-11.md`.

## R1 round 2 — root cause, opt-in typed upload, wall clock (2026-09-11)

- **R1 root cause found**: a pooled `Engine2D` resumed the next frame with
  `pending_compute_command` still naming the PREVIOUS frame's already-freed
  command buffer, so `rt_vulkan_bind_pipeline` refused it and the backend
  latched `cpu_fallback`. Fix: `slot.engine.vulkan_discard_stale_pending_compute()`
  at the pool acquire site. Same family as
  `doc/08_tracking/bug/class_instances_copy_on_bind_and_for_loop_drops_mutation_2026-08-04.md`
  (class-field write-back dropped on bind) — the fix only clears the
  pending-compute fields it knows about, so any OTHER `VulkanBackend` field can
  rewind the same way and would not be caught.
- Route authorization is now proven correct by `probe_authorize.spl`, but the
  real page-render path still reports `timing-unavailable` — proof and use
  diverge, do not conflate them.
- New typed-upload lane is opt-in: `SIMPLE_VK_RECT_UPLOAD=u32`. WHY opt-in, not
  default: an unknown extern is an uncatchable interpreter abort, so the fast
  path must not run unless explicitly requested.
- A fresh seed for this lane needs `--features vulkan,vulkan-graphics`.
- Honest wall clock: 900x760 steady-state 7.2s GPU vs 7.9s CPU; 4K cold start
  87.7s. The bottleneck is interpreter-bound Draw IR/layout, not raster —
  do not read the GPU win as proof the raster path is fast end-to-end.

- **CPU<->GPU boundary audit gate (2026-09-12):**
  `scripts/check/check-web-vulkan-gpu-boundary-audit.shs` + aggregator
  `src/app/ui/chrome_showcase/gpu_boundary_audit.spl` + spec
  `test/01_unit/app/ui/gpu_boundary_audit_spec.spl`; bootstrap row
  `web-vulkan-gpu-boundary-audit-selftest`. Emits `submits_per_frame`,
  `readbacks_per_frame`, `host_pixel_iterations`, `uploads_per_frame`,
  `atlas_full_repacks`, `fence_waits` and a PASS/FAIL/ERROR verdict.
  **Read the counters from the `sffi_*` vk-timing buckets, never the pooled-slot
  census fields** — `submits=`/`fences=` there read 0 against 17 real submits.
  Two fail-closed rules a future change must not soften: a disarmed
  `SIMPLE_VK_TIMING` and a `backend_reported` that is not `vulkan` both ERROR,
  because every boundary counter would otherwise be a structural zero and PASS.
  Measured result:
  `doc/10_metrics/ui/web_4k_showcase_gpu_boundary_audit_macos_2026-09-12.md` —
  the boundary is already node-scaled (identical counts at 900x760 and 4K); only
  `readback_bytes` scales with pixels.

## CPU<->GPU boundary audit gate — invariants, env, pinned kernels (2026-09-12)

`scripts/check/check-web-vulkan-gpu-boundary-audit.shs` PASS requires, per
frame: `submits_per_frame=1`, `readbacks_per_frame=1`,
`host_pixel_iterations=0`, no `atlas_full_repacks` outside the first frame, and
a `backend_reported=vulkan` with `SIMPLE_VK_TIMING` armed (a disarmed timing
env or a non-vulkan backend both ERROR, never PASS — see the fail-closed rules
above). All read from the `sffi_*` vk-timing buckets, never pooled-slot fields.
Opt-in env (each an uncatchable interpreter abort if the extern is unknown, so
none is default): `SIMPLE_VK_READBACK=native`, `SIMPLE_VK_IMAGE_UPLOAD=u32`,
`SIMPLE_VK_RECT_UPLOAD=u32`, `SIMPLE_VK_FONT_UPLOAD=u32`.

Pinned GLSL->SPIR-V kernels, one gate each (fail-closed; no
`glslangValidator` = ERROR, `.spv` never committed): `rect_batch`
(`check-rect-batch-spirv-pinned.shs`), `blit` (`check-blit-spirv-pinned.shs`),
`blur_rect` (`check-blur-rect-spirv-pinned.shs`), `shadow_rect`
(`check-shadow-rect-spirv-pinned.shs`), `glass_material`
(`check-glass-material-spirv-pinned.shs`), packed font batch
(`shaders/font_atlas_batch.comp` -> `backend_vulkan_font_spirv.spl`,
`check-font-atlas-batch-spirv-pinned.shs`; compiled with plain `glslangValidator -V`
and also pins the `# Source SHA-256` and the runtime-trusted sha). After editing a `.comp` shader,
regen via `scripts/tool/gen-rect-batch-spirv.shs` (or the kernel's equivalent)
before re-running its pin gate.

`scripts/setup/build-gpu-seed.shs --verify` builds/verifies the Vulkan-feature
seed these lanes need (plain `bin/simple` under `src/compiler_rust` lacks
Vulkan features — not permission to substitute a Rust-seed run for a real
renderer-perf measurement, see the admission traps above).

4K numbers (2026-09-12, `doc/10_metrics/ui/web_4k_showcase_after_gpu_boundary_fixes_macos_2026-09-12.md`):
overview lane PASSes at all three sizes (steady 902/933/979ms,
`submits_per_frame=1`); the css-layout lane FAILs at all three sizes
(`submits_per_frame=3`) — the boundary fix is not uniform across pages.

Per-codepoint advance contract (`doc/08_tracking/bug/web_drawir_advances_staged_per_byte_kills_render_2026-09-12.md`):
`Engine2D.draw_text_with_advances_*` staged one text quad per UTF-8 BYTE
against a per-CODEPOINT advance array, so a single multi-byte char (e.g. an em
dash) desynced staging and blacked out the whole page. FIXED in text staging
2026-09-12; a producer-side (browser-engine) fail-safe guard accepting both
arities is still in place as containment and is a follow-up removal, not a bug.

Lessons from today's bug records (measure before believing the brief):
`gpu_seed_feature_set_drift_2026-09-12.md` — a seed built without the exact
feature flags a lane expects silently degrades rather than erroring; verify
`--features` at build time, not from memory of a prior build.
`macos_deployed_test_runner_load_only_greenwash_2026-09-12.md` — a "PASS" from
a load-only deployed test runner is not evidence of a real run; check which
binary actually executed. `vk2d_bench_hardcoded_block_reason_2026-09-11.md`
lineage: a hardcoded status string looked like a real verdict until someone
read the computation behind it — the same trap this section's boundary-audit
gate is designed to avoid by reading real vk-timing buckets, never a name.

## In-process showcase specs (2026-09-13)

`test/02_integration/ui/web_showcase/` holds six sspec scenarios that check
the showcase catalog's renderer without the shell gates' build artifacts:
CPU determinism across all 8 tabs, the Vulkan twin (no silent
`cpu_fallback`), the GPU boundary counters per page, tab A->B->A reuse, a
single 4K frame, and the Chrome dynlib loader. They read the same counters
the boundary audit does, via `audit_field` over
`web_vulkan_lane_census_line()` and `web_route_stage_drain()`.

**Runner trap measured while authoring these (2026-09-13):
`SIMPLE_TIMEOUT_SECONDS=0` does NOT mean "no timeout".**
`parse_env_timeout_secs` returns 0 for it and `client_default_timeout_secs`
(`src/app/test_runner_new/timeout_budget.spl:58-64`) then falls back to
`CLIENT_DEFAULT_TIMEOUT_SECS = 900`. A showcase spec that needs more than 900 s
— which these do whenever two run concurrently, since one 320x180 Vulkan frame
costs ~9-30 s and a CPU frame ~23-60 s — is killed at 900 s and relaunched,
so it never reaches a verdict and merely looks slow. Pass an explicit
`--timeout <secs>` instead, and run them one at a time. All six carry
`@tag: ... slow` for the same reason.

Three limits worth knowing before extending them:

- **`host_pixel_iterations` is unavailable in-process, and the census's own
  `submits=` is not a substitute.** The audit emits `host_pixel_iterations`
  only when `timing_armed` (`log.contains("vk-timing bucket")`), armed by
  `SIMPLE_VK_TIMING=1` before process start; a spec cannot arm itself. And
  `gpu_boundary_audit.spl:154-156` records that the census `submits=` /
  `fences=` fields read **0 against 112 real dispatches**, because the pooled
  slot a probe reaches is not always the instance that drew — so asserting
  them passes whatever happened. What IS usable in-process is
  `web_route_stage_drain()`'s `host_paint_pixels`, incremented at
  `simple_web_html_engine2d_presenter.spl:652` on the upload-bound
  host-painted fallback: the pass-through term the Vulkan counters cannot
  see. The boundary spec asserts that, not `submits`.
- **No budget exists for two things the brief for this work assumed did.**
  There is no CPU-to-Vulkan pixel budget (`pixel_diff.spl`'s `TOLERANCE=8` is
  a per-channel delta, and `DiffResult.ok` is well-formedness only), and no
  4K frame-time budget (the receipt gate pins geometry/schema only). Both are
  filed: `web_cpu_vulkan_twin_pixel_divergence_unbudgeted_2026-09-13.md`
  (measured 29.33% mismatch, max_delta 37) and
  `web_showcase_4k_frame_time_unbudgeted_2026-09-13.md` (4K vulkan 177 s, and
  cost is NOT monotonic in pixel count — 160x90 measured slower than
  320x180, so no per-pixel budget transfers between sizes).

## Update Rule

When the project process creates or changes research, requirements,
architecture, design, tests, implementation, verification, or release artifacts
for this feature, update this skill with the new links, current inventory
numbers, and handoff notes BEFORE committing.

Template: `.spipe/spipe/doc/00_llm_process/template/feature_skill.md`

## 2026-09-13 — Chrome-vs-Simple GPU command counts

- Gate: `scripts/check/check-renderdoc-chrome-vs-simple.shs` (selftest 4 fixtures,
  fatal, runs on macOS; exits 2 `renderdoccmd not found` off the Linux lane).
- Counter: `src/app/ui/renderdoc_metrics/main.spl` — draws/dispatches/submits/
  readbacks/clears/pipeline switches per page + 4 invariants. `presents` is the
  submit proxy, `copies` the readback proxy, upload bytes are `n/a` (not in
  `renderdoc-events/v1`).
- Fixtures: `test/fixtures/renderdoc/` (conforming PASS, violating FAIL, empty and
  missing both ERROR).
- Evidence + open findings: `doc/10_metrics/ui/renderdoc_chrome_vs_simple_2026-09-13.md`.
  Still true: **no `.rdc` has ever been captured on any host**, Chrome has no measured
  command counts, and `css-layout` shows 3 submits against a limit of 1.
- Trap: the macOS seed aborts rc 138 (SIGBUS) on a cross-module call, which is why the
  counter is one module and why `check-renderdoc-web-diff.shs --selftest` is ERROR
  here — `doc/08_tracking/bug/renderdoc_seed_sigbus_cross_module_call_2026-09-13.md`.

## 2026-09-13 (later) — that "3 submits" was WRONG; counting rules

- **Retracted:** the `css-layout` 3-submit/3-readback row above. Re-measured live on
  the Vulkan device at `origin/main`: `overview` and `css-layout` both read
  **1 submit / 1 readback / 0 host pixel loops per frame at 900x760 AND 3840x2160**.
  The bad row was hand-copied from 2026-09-12 lane docs that quote WHOLE-RUN totals
  across different configuration states, and predates `65634ae996a` (device
  blur/glass batching) by five hours.
- **Counting rule:** a submits/readbacks figure is meaningless without the frame
  count it covers. Split an order trace on `[audit-frame N]`; never sum a run.
  Quote per-frame numbers from the audit's own `classify`, never by hand.
- **One parser, two tools:** `check-renderdoc-chrome-vs-simple.shs --trace-derived`
  delegates every count to `check-web-vulkan-gpu-boundary-audit.shs --classify-only`.
  Do not grow a second counter in it — that is exactly how the two disagreed.
  Fixtures `test/fixtures/renderdoc/trace/*.trace.txt` (3 frames x 1 each must report
  1 and PASS; a genuinely triple final frame must FAIL). Note `.log` is gitignored,
  hence `.trace.txt`.
- **Coverage:** `check-web-vulkan-gpu-boundary-audit.shs --matrix` = both pages x both
  sizes. Only `overview` at 900x760 was ever gated before, which is why nothing
  contradicted the bad row.
- **Submit counter was 1-of-7 wired.** `VK_T_SFFI_SUBMIT` was folded at only
  `backend_vulkan_helpers._flush_pending_compute_impl`; font-atlas, packed-font,
  resident-2d and immediate-dispatch submitted uncounted. All now go through
  `vulkan_counted_submit_and_wait_fence` (`backend_vulkan.spl`).
  `VulkanSession.submit_and_wait` stays raw (module cycle) and has zero callers.
- **The gate is not vacuous** — proven by live sabotage, not fixture: a second real
  queue submit in the flush path yields
  `FAIL — 2 frame(s) audited, violated: submits_per_frame=2 (>1)`.
- The pooled census `submits=`/`fences=` still read 0 against real submits. That is
  documented at `gpu_boundary_audit.spl:154-156` as unusable; the gate reads the
  `sffi_submit_and_wait` timing bucket. Do not re-report this as a new finding.

## cuda_vulkan hybrid lane provenance and the two-device split (2026-11-30)

- **present() then read reported `host_cache_after_device_copy handle=0`.**
  `CudaVulkanBackend.present()` drains both APIs and calls `vk.present()`,
  which downloads the shared `vk_ext_fb` into the Vulkan host cache and clears
  `dirty`; the next read took Vulkan's clean arm and `_contract_readback`
  zeroed handle/identity, so `probe_backend_viable("cuda_vulkan")` failed
  `readback_unproven handle=0`. Fix: `present_device_copy` latch (set only when
  that present completed the download; cleared by every acquire and every
  poison) keeps the `host_cache_after_device_copy` label but carries
  `vk_ext_fb` and the Vulkan device, exactly as plain `vulkan` carries
  `d_framebuffer`. Never relabel it `device_readback`: that source is a
  distinct contract (`backend.spl`, parity gate). An unlatched clean mirror is
  re-downloaded from the device. Contract cases:
  `gpu_offload_cuda_vulkan_poison_router_spec.spl`.
- **JIT web numbers need the compare app to stay JIT.** Two lowering errors
  dropped `html_layout_compare` to the interpreter (where cuda_vulkan cannot
  init, below): `Some(JsValue...)` arms on a `Dict<text, JsValue>` index
  (`interpreter_object.spl` collect_garbage) and an `Err(e)` payload of the
  defaulted alias `JsBrowserResult<T, E = JsError>` read as struct `ANY`
  (`web_multi_script_engine.spl`; bind `val js_err: JsError = e`). Check every
  compare log for `[jit-fallback]` before quoting `render_ms`.
- **`simple test` exercises cuda_vulkan (fixed 2026-12-01).** The interpreter
  used to serve part of `rt_vulkan_*` from its own `vulkan_dlopen` bridge device
  (`interpreter_extern/gpu.rs`, `VK_STATE`) and the FD-interop family from the
  runtime's device (`interpreter_extern/vulkan.rs`), so the probe read "FD
  interop unavailable" and handles crossed two VkDevices. Under the `vulkan`
  feature `gpu_vulkan_runtime_device.rs::install()` (last in
  `init_dispatch_table`) re-registers every handle-bound row onto the runtime
  device; default builds keep the bridge. Pinned by the Rust test
  `vulkan_registered_rows_share_the_runtime_device`. Left on the bridge:
  `is_available`, the dependency quarantine lock/unlock, and
  `get_renderdoc_device_pointer` (now returns 0). Interpreter budget rows:
  `engine2d_cuda_vulkan_permille`, `web_cuda_vulkan_permille`.
- **CUDA context refusals on this shared host are intermittent** ("CUDA context
  creation failed before 2D render kernel load"): measured 1 of 2 web-perf runs
  on BOTH the old and the new seed. A single `not exercised` cuda row is not a
  regression signal; alternate old/new seeds in one window before calling one.

## Follow-up todos and small fixes (2026-12-01)

- Open follow-ups live in `todo_db.sdn` rows 511-526 with one curated doc,
  `doc/08_tracking/todo/gpu_offload_followups_2026-12-01.md` (owner lane per row).
- `CudaBackend.read_pixels()` no longer computes the Simple checksum it
  dropped (JIT 1280x720 cuda `Engine2D.read_pixels()`: median 25.4 ms ->
  8.0 ms, 8 runs each); `read_pixels_with_source()` keeps it.
  `cuda_readback_checksum_count()` pins it.
- Trap: `Engine2D.create_with_backend(w, h, "cuda")` can come back with
  `selected_backend_name == "cpu"` on the shared GB10 (intermittent, cause
  not isolated; see todo 512). Print
  `selected_backend_name` in any cuda timing probe, or the A/B compares CPU
  against CPU.
- Trap: `CudaBackend.create()` + `mirror.init()` alone leaves `w`/`h` at 0,
  so `read_pixels()` is empty (todo 526); a device-free spec must also set
  `w`, `h`, `mirror_initialized`, `mirror_current`.
- Vulkan window surface creation now returns `Err` when the instance lacks
  the window-system extension (seed change, needs a redeploy); before it
  aborted rc 134.
- `build-seed.shs --check` matches the recorded feature set: run it as
  `SEED_FEATURES=vulkan,cuda sh scripts/setup/build-seed.shs --check`.

## Trap: "CUDA context creation failed" on GB10 is the driver, not the probe (2026-12-01)

`cuCtxCreate` returns `CUDA_ERROR_OUT_OF_MEMORY` (-2) when the NVIDIA kernel driver
cannot allocate a graphics-context buffer (`NVRM ... kgrctxAllocMainCtxBuffer
NV_ERR_NO_MEMORY` in `journalctl -k`). It tracks host memory fragmentation:
check for 0 free order-9 and order-10 blocks in `/proc/buddyinfo` (columns 14 and 15 of zone Normal). A plain C program fails
the same way, so it is not a seed or lib bug. `CudaSession.init` retries -2
every 50, 100, then 200 ms up to a 10 s wall ceiling (each attempt is an independent draw, so the ceiling goes to attempts, not sleep; 2026-12-03), and the probe reason names the
CUresult, attempt count and backoff. Before calling a lane red, read the reason
and `buddyinfo`. Do not switch to `cuDevicePrimaryCtxRetain`: it fails as
often. Record: `doc/08_tracking/bug/cuda_context_create_transient_oom_2026-12-01.md`.

## Trap: 4K software GUI cost is the window glass, not engine creation (2026-12-01)

`GuiContentEngineCache.render_selected` keeps one CPU engine per window
(`engines_created == 1` over N 4K frames); every production caller goes
through it, so "a fresh 4K engine per frame" is not the cause. Profile the
Draw IR commands one at a time before guessing: at 3840x2160 the single
full-surface glass rect took ~1,060 of ~1,090 ms, almost all in
`engine2d_draw_ir_glass_material_pixels` (box-blur average/pack ~670 ms).
A plain 8.3 M-pixel read loop is 14 ms in the seed JIT, so per-pixel helper
calls were the cost. Fixed by exact reuse (equal inputs reuse the result); the
oracle is the old filter, kept verbatim in
`test/05_perf/gui/gui_cpu_glass_material_4k_perf_spec.spl`. 4K software GUI
1.1-1.7 s -> 0.31-0.62 s. `auto` 2D band now ends at 3840x2160; web stays at
1920x1080 (4K pages split); compositor GUI `auto` stays CPU by contract (owner
decision to change). Record:
`doc/10_metrics/ui/gpu_offload/gui_4k_software_glass_2026-12-01.md`.

## Releasing a frame a host is done with (2026-12-03)

Measured on the seed JIT (`a02ac5ab` and `35d215c0`), 1M-element `[u32]`:

- a struct literal, a struct copy, a list push and a list index **alias** the
  array (0 KB);
- `val p = frame.pixels` (field read into a local), `self.f = arr` and
  `s.f = arr` **copy** it (+7,812 KB), and the old field value is not freed;
- passing `frame.pixels` or `list[i].pixels` straight to a call does not copy.

So release with `heap_release_sole_u32_array(frame.pixels)`, never through a
local: the local is a copy and the frame stays allocated.

Rules that came out of R5 (PR #13865):

- A readback is the caller's only on backends listed by
  `engine2d_readback_pixels_are_callers` (`engine2d/backend.spl`): software,
  cpu, vulkan. DirectX hands out its cached field. Gate every release on it
  and add a backend only after a `SIMPLE_ARRAY_FREE_QUARANTINE=1` run.
- A pure state function (`ide_native_type(state, ..)`) must not release
  `state.last_frame`: specs apply it to one state twice. Release where the
  single holder replaces its state (`*_native_host_adopt`).
- A frame pushed into a per-frame input is released when the NEXT input is
  built (`HostCompositor._release_gui_content_frames`), which covers every
  early return of the render path.
- Measure capacity around the product call only; a spec's own pixel-buffer
  read is a frame-sized copy.
- What is left after the frames are released is in
  `doc/08_tracking/bug/host_compositor_draw_ir_frame_residue_2026-12-03.md`.

## Decision: unpinned web pages stay on software at every size (2026-12-04)

Owner decision for todo 860: after the software text and readback cuts the
1280x720..1920x1080 web band had no clear vulkan win (sparse page loses at
1920x1080, text page ties, list page ties or loses), so `engine2d_auto_lane`
has no web branch any more and `ENGINE2D_AUTO_WEB_MIN/MAX_PIXELS` are gone.
`simple_web_resolved_engine2d_backend_name*(w, h, "" | "auto")` returns
`("software", "")` at every size and probes no GPU on Linux. A pinned page
(`"vulkan"` request, or `SIMPLE_2D_BACKEND=vulkan`) still gets vulkan. The 2D
band (512x512..3840x2160) and the GUI window band are unchanged. Pinned by
`test/01_unit/lib/gc_async_mut/gpu/engine2d/auto_lane_spec.spl` and
`test/02_integration/gpu/engine2d_auto_lane_spec.spl`. Re-opening a web band
needs new evidence on every page and an owner decision.

## Trap: a host cut moves the software denominator, re-take every GPU verdict (2026-12-03)

R6 (`doc/10_metrics/ui/gpu_offload/web_4k_small_page_2026-12-03.md`). Before
two host cuts vulkan won all three web pages at 3840x2160 (23 of 24 alternated
rounds); with them the software frame is 20-30 % faster, the vulkan frame is
not, and only the text page still wins. The web `auto` band was therefore NOT
raised, although the cap raise was measured green an hour earlier on the same
seed. Rules that follow:

- Any change to shared host code (text, readback, checksum) invalidates the
  lane comparison taken before it. Re-run the band evidence on the final
  tree before touching `auto_lane.spl`.
- The in-process software oracle moves with the tree, so "0 px" inside one
  process does not prove "0 px against before". The sweep probe prints a
  position-sensitive `frame_hash`; compare it across two worktrees pinned to
  the two shas.
- Profile before believing an older split. The recorded "text commands
  3.1-5.3 ms, checksum 28 ms" were both stale; the real cost was one line, an
  interpolated text used as a dict key (2.9 us per glyph under the seed JIT
  against 0.15 us for an integer key). Seed-JIT string interpolation in a
  per-glyph or per-pixel path is always a suspect.
- The seed JIT pays per loop iteration: eight array reads per iteration
  summed 921,600 pixels in 725 us against 1,340 us one per iteration.
  `for p in pixels` was slower still (2,587 us).
- Vulkan splits a font batch whose quads overlap into overlap-free
  dispatches, so a probe of "one batch above the 4096-glyph cap" needs glyphs
  that do not overlap (advance larger than the glyph box), or it never
  reaches the cap.
- Under device contention `vkCreateDevice` fails after 5 attempts (todo 801)
  and a spec with `SIMPLE_GPU_REQUIRED=1` then fails closed on its probe: a
  rerun is the remedy, not a code change.

## On-device present hop for GUI content (2026-12-03)

With a Vulkan `Engine2dCompositorBackend` (offscreen, CPU presenter),
`HostCompositor.render_frame_engine2d` leaves each GUI window on its retained
engine and the Draw IR executor composites the device layer: one readback per
frame (the desktop) instead of one more per window (R8;
`doc/03_plan/ui/gpu_offload/ondevice_present_path_2026-12-01.md`). Traps met
while wiring it:

- **Vulkan `present()` is a readback** (host-cache refresh) that
  `vulkan_readback_count()` does not count. Assert a device-only hop with both
  `vulkan_readback_count()` and `vulkan_host_mirror_refresh_count()`, against
  a control host with `gui_content_device_hop_off` set.
- The public composition owner entry always presents and reads back; the
  producer uses
  `engine2d_draw_ir_adv_composition_owner_device_resident_with_images`.
- A device-resident `WmContentFrame` has no pixels and its `checksum` is a
  frame token. Only `wm_content_frame_device_resident_valid` admits it; do not
  relax `shared_wm_content_frame_for_window`, which also feeds pixel blits.
- WM content batches are embeddings, so the image command runs on a pooled
  offscreen engine, not the desktop engine. A device image is declared opaque
  by its producer; a translucent producer must not use it (SRC_OVER would
  differ from the pixel path's replace).
- `read_pixels_with_source()` hands the host mirror to the caller, so the next
  frame allocates a new one. Measure array capacity on a readback-free churn.
- This compositor lane grows about 2.3 MB of array capacity and about 8.5 MB of
  RSS per frame over its render calls, on the pixel hop and on the device hop
  alike (capacity is recorded in
  `doc/08_tracking/bug/host_compositor_draw_ir_frame_residue_2026-12-03.md`);
  re-creating a content engine grows about 59 MB
  (`doc/08_tracking/bug/gui_content_engine_recreate_array_capacity_growth_2026-12-03.md`).
- The window swapchain executor is not switched over (todo row 518).

## Metal on a non-Apple host keeps its reason (2026-12-04)

Linux-side Metal prep: `MetalBackend` already reports Unavailable
"Metal requires macOS or iOS" (`probe_metal`), but Engine2D dropped it —
`create_requested_backend("metal")` said only `backend unavailable: metal` and
`probe_backend_viable("metal")` said Failed `init_failed: fell back to cpu`.
Both now carry Metal's own result (`backend unavailable: metal: <reason>`;
the viability probe returns `probe_metal()` off Apple hosts), so a
GUI `backend-unavailable:` frame and a perf spec's "not exercised" note name
the OS. Spec: `test/01_unit/lib/gc_async_mut/gpu/engine2d/metal_unavailable_reason_spec.spl`.
Prep already on release before this: 16 MSL kernels whose param structs
match every dispatch's `metal_host_alloc` size (census 2026-12-04), metal
first in the probe order, the Carbon MTL-W0..L4 lanes, and WM alpha (#9850).
Mac-only follow-up (device run of the Ok branch, a measured metal perf lane):
todo 871.

## Decision: the GUI window band ships on (2026-12-04, todo 863)

With the readback fixes of `64946615c81` in the deployed seed (sha256
`1d9d1ae141b9cf55`), the D1 bar is met at 3840x2160: retained IDE frame
vulkan 7.7-8.2 ms vs software 22.5-25.0 ms (~0.34x), both GUI forms
0.17-0.18x, 5 alternated rounds, 0 px. `engine2d_gui_window_auto_gpu_min_pixels("")`
now returns the 4K output gate (`SIMPLE_GUI_AUTO_GPU=off` turns it off); the
window floor stays at a maximized window (7,372,800 px). Traps:

- Check the seed, not its rev file: `strings bin/local/simple | grep -c
  download_staging_buffer` must be 1, or the IDE frame is 0.8-0.9x again.
- "First frame" on the band is the CPU frame (unchanged by the band); the
  device start (316-334 ms) runs on the compositor loop after present and
  recurs after every settled resize, which is why the floor was not lowered
  to the 2560x1440 0.5x crossover.
- `engine2d_auto_lane`'s GUI workload and the web workload stay software.

## Decision: the native IDE window renders on Vulkan (2026-12-05)

Owner decision 2026-12-01. `run_ide_native_gui` presents an unpinned window's
first frame on software, then `ide_native_upgrade_backend` moves it to
`ide_native_auto_gpu_lane` (vulkan while the D1 band setting is on, hosted
Linux only; a pinned backend passes through). The 4K output floor is not
applied: the IDE window is fixed at 960x600 and starts its device once.
At 960x600 steady vulkan is 2.3-2.6 ms vs software 2.9-5.6 ms (5 alternated
rounds, 0 px); device start 336-476 ms after present. Fail-closed: a frame
that did not render on the lane (no ICD -> `cpu` demotion, or a CPU fallback)
puts the window back on a software engine (`ide_native_gpu_default_spec`).
`--gui-frame-once` stays software (a fresh engine per call would pay the
device start every time).

## Trap: a one-shot vulkan frame re-uploads keyed images (2026-12-05, todo 800)

`ide_render_gui_frame` builds a fresh engine per frame. The cost the ratio spec
saw at 1120x720 was not fixed GPU overhead: engine create and shutdown are
about 30 us, because the shared `VulkanSession` survives. The cost was 57
keyed text-image uploads a frame, about 53 us each, which the previous engine
had already uploaded. The per-surface image-source pool died at `shutdown()`.

The keyed sources now park on the shared session after the frame fence, and
the next backend on the same shared session instance adopts them
(`vulkan_shared_session_park_image_source` / `_adopt_image_sources` in
`vulkan_session.spl`). Measured: ide_vulkan_jit went from 1101-1653 to
353-389 permille, at 0 px.

- To profile, run `SIMPLE_VK_TIMING=1` with `vulkan_timing_count` /
  `vulkan_timing_total_us`. Bucket 21 (`upload`) now also times the typed u32
  image upload.
- `vulkan_image_source_upload_total()` is the process-wide upload count. The
  per-backend counters die with the backend.
- An image key must stay process-wide: same key, same pixels. Never key on
  per-backend state.

## Trap: interpreter GUI lanes pay host loops, not the device (2026-12-05, todo 800)

`gui_vulkan` / `gui_cuda_vulkan` in interpreter ratio mode (152x84 settings
form) were over budget because of host work redone every steady frame, not
device time. `sffi_submit_and_wait` was about 0.5 ms a frame. To find the cost, use
`SIMPLE_INTERP_SAMPLE=1 SIMPLE_INTERP_SAMPLE_OUT=<file>`. Profile N=1 and N=16
steady frames and subtract: the difference is per-frame cost without startup.
The four costs, per frame, before the fix:

- font evidence walk, 70-150 ms: `vulkan_font_promote_flushed_batch_for`
  folds a checksum over every readback pixel. The GUI frame never returns font
  evidence, so `_gui_render_content_on_engine` now calls
  `set_vulkan_font_frame_evidence(false)`, as the web lane already did. Counter:
  `vulkan_font_evidence_pixels_walked`.
- `wm_content_frame_checksum`, 50 ms (shared with software): the index term
  is now a running u64 sum, 27 ms, same value.
- device-shadow profiles, about 33 ms: `engine2d_blur_step_profile` box blurs
  per shadow. Memoised per backend (`_shadow_profile_words`, 16 entries).
  Counter: `vulkan_shadow_profile_builds`.
- atlas identity digest, about 17 ms: an interpreted SHA-256 per text run on a
  reused atlas slot. Last-input memo. Counter:
  `vulkan_font_identity_digests_computed`.

Pinned by `test/05_perf/gui/gui_vulkan_steady_host_work_spec.spl`. Under the
interpreter, a u64 loop costs about 2-4 us per element. Look for per-pixel
evidence or checksum loops before you suspect the device.

## Trap: an opaque circle outline was 80 dispatches (2026-12-05, todo 800)

`engine2d_vulkan_jit` was over budget because the 2D scene recorded 90
compute dispatches for 11 framebuffer draws. `draw_circle` (outline) painted
the midpoint spans one `draw_rect_filled` each: 80 dispatches for r = 32.
Rounded rects, filled circles and triangles already had one kernel each.

- An opaque outline now goes through `draw_rect_list_filled` as one
  rect-batch dispatch. The spans come from `emu_circle_outline_spans`
  (`backend_emu.spl`), which `emu_draw_circle` paints too, so there is one
  geometry source. A translucent outline keeps the per-span path: its
  overlapping spans blend twice and the list lane is opaque-only.
- Unkeyed images above `VK_IMAGE_INLINE_KEY_MAX_PIXELS` (64) were uploaded
  on every draw. Up to `VK_IMAGE_REUSE_MAX_PIXELS` (16384) they are now
  matched against owned copies of the last 4 uploads (`_image_reuse_key`).
  A native `==` on `[u32]` is about 6.5 us for 1024 px; the typed upload it
  saves was about 43 us. The copy is owned (`clone`), so an in-place change
  to the caller's array uploads again. Reuse keys come from a process-wide
  serial and are never parked.
- Counters: `Engine2D.vulkan_last_frame_dispatch_count()` (framebuffer and
  rect-batch dispatches; image composites are not counted) and
  `vulkan_image_source_upload_total()`. Spec:
  `test/05_perf/graphics_2d/engine2d_vulkan_frame_batch_spec.spl`.
- The JIT perf lane needs `SIMPLE_JIT_SPEC_ENTRY=1 simple run <spec>`; plain
  `simple run` on a spec reports `engine=interp`.
- Known divergences that are not this lane: r = 0 (software draws nothing,
  emu stamps the centre) and a translucent outline (508 px at r = 90) differ
  from software on base too.

`engine2d_cuda_vulkan_jit` was re-baselined on 2026-12-05 from 456 to 1158
permille (todo 800, owner decision).

- The rect batching above does not reach the 2D scene. With no mask set,
  `CudaVulkanBackend` sends clear, filled and rounded rects, circles and the
  triangle to CUDA kernels.
- Some draws always go to Vulkan: outline `draw_rect`, text, blend-mode
  rects and `draw_rect_list_filled`. Lines and gradients also go to Vulkan
  while a clip is set.
- A clear-only frame costs 0.40-0.43 ms and the full scene 0.47-0.56 ms.
  - The base cost is the one CUDA->Vulkan hand-off: semaphore, waiting
    submit, fence and CUDA sync. It adds about 150 us over the vulkan lane's
    clear. The readback drain forces it, because clear runs on CUDA.
  - The device readback adds 135-203 us.
- Before calling a hybrid lane fixed overhead, time clear-only against the
  full scene on one retained engine.
- Count hand-offs with the delta of `cuda_vulkan_frame_handoffs()`. The
  counter is per-frame and resets when `present()` or
  `finalize_compute_frame_no_readback()` latches it into
  `cuda_vulkan_last_frame_handoffs()`.
- Derivation: the row comment in
  `test/05_perf/gui/gpu_offload_perf_budgets.sdn`.
