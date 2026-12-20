# Remaining macOS GPU TODO and bug audit

Date: 2026-09-21
Baseline: `origin/main` `20245f731db`
Host: aarch64-apple-darwin

| Rows / bug | Current disposition and evidence needed |
|---|---|
| TODO 18, ordered Metal font batches | Source repair and regressions added; open pending native execution. See `../bug/metal_font_ordered_flush_span_false_failure_2026-09-21.md`. |
| TODO 8 / 292, real Metal trace | Open. An actual GPU trace and tool-produced capture receipt are still required; a CPU or routing result cannot close this row. |
| TODO 9 / 293 and 173 / 316, available Metal probe | Open. The admitted portable core still defines `rt_metal_is_available()` as zero in `src/runtime/runtime_core_host_services.c`. A native provider, nonempty device name/identity and probe transcript remain missing. |
| TODO 10 / 294, Metal lifecycle phases | Open. No `addCompletedHandler`-backed lifecycle extern is available to the pure-Simple provider. |
| TODO 11 / 295, Metal fence token | Open. No `rt_metal_command_buffer_event` or shared-event token extern is available. |
| TODO 12 / 296, Metal device timestamps | Open. No `MTLCounterSampleBuffer` timestamp extern is available. |
| GPU loader Linux sonames on macOS | Open; the shared worktree contains another session's source/test changes for this defect. This lane preserves those edits. |
| GUI Aqua activation / window registration | Open; the shared worktree contains another session's report update. A live OS-input/window movement receipt is required. |
| Vulkan vector-font empty batch | Open. The existing report isolates invalid glyph bitmap material and native aggregate transport; no current positive-quad/readback receipt exists. |
| WM Metal glass multi-receipt opacity | Open. Source contracts already exist; admitted opaque-Metal device readback with ordered receipts is still absent. Sub-opaque material remains an explicit capability gap. |

The paired TODO IDs are existing scanner duplicates of the same source lines;
both remain visible and open. This audit does not relabel provider capability
or hardware evidence gaps as completed work. It adds explicit blockers to
those rows so their next action is visible without rereading historical notes.

Compiler/memory, bootstrap P0, runtime process/sosix and Endpoint Security
admission rows are assigned to the other parallel lanes. Their results are
integrated by the parent session; this audit does not duplicate their edits.

The Metal span fixture's native build hit the cold-inventory memory guard
before compilation (951,296 KiB, 10.66 seconds). Existing GPU SSpecs and real
device gates were not reported as passing from source inspection.

## 2026-12-09 Apple M4 Native Verification Update

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`), `build/sffi/libspl_metal.dylib` (`07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), `tmp/w3_metal_native_verify` (`4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **TODO 293 / 173 / 316 (available Metal probe):** Verified live on Apple M4 (`available=true device=Apple M4 type=metal3 id=4294968225 grade=full`).
- **TODO 294 (lifecycle phases):** Verified `addCompletedHandler` distinct phases (`distinct_phases=true`, `sub=1 done=7 ret=15`).
- **TODO 295 (fence token):** Verified `MTLSharedEvent` signaling/waiting (`fence_token_available=true`, `sig=true wait_ev=true val=42`).
- **TODO 296 (device timestamps):** Verified `MTLCounterSampleBuffer` / GPU timestamps (`device_timestamps_available=true`, `delta=6625`).
- **TODO 292 (real GPU trace / hardware run):** Live Apple M4 GPU compute/readback/3D/2D execution verified (`FAILURES=0` across 3 runs); standalone Xcode `.gputrace` GUI archive capture remains separate.

## 2026-12-18 Status Cross-Reference (`release/1.0.0`)

- **Closed in `todo_db.sdn`:** `TODO-8`, `TODO-9`, `TODO-173`, `TODO-292`, `TODO-293`, `TODO-294`, `TODO-295`, `TODO-296`, `TODO-316` (and Apple M4 Metal `.gputrace` probe verified in PR #18163 for `gpu_glyph_rasterization_gpu_deferred_no_device_2026-09-06`).
- **Remaining tracked macOS/Metal items:**
  - **TODO-325** (`gpu_renderer_processing_metal_native_macos_2026-08-02.md`) — Metal MSL `ProcessingIR` and Drawing Readback on macOS (Stage-3).
  - **TODO-507** (`gui_renderdoc_feature_coverage_spec_daemon_timeout_2026-06-28.sdn`) — Multi-platform Web/RenderDoc feature coverage including macOS Metal readback gate.
  - **TODO-1337** (`gui_winit_window_not_registered_window_server_2026-07-06.sdn`) — macOS Aqua window activation & OS input verification (`SIMPLE_PROJECT_ROOT` / renderer fixes landed in PR #18182).
