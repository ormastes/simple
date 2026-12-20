# Bug: GUI widget RenderDoc goal blockers remain

## Triage note 2026-09-13 — not verifiable on this host; left OPEN, not stale
- **measured**: every product path this entry references still exists in the tree, so there is no removed-code / dead-reference basis for closing it stale.
- **inferred**: reproduction needs a Linux host with a GPU, RenderDoc, and/or Electron/Chrome Vulkan backing. This triage host is Windows with no such lane, and `bin/simple` here is the Rust seed (v1.0.0-rc.1), not the self-hosted binary these evidence gates are written against.
- **inferred**: "does not run on Windows" is not evidence of a fix, so no closure is claimed. The gate remains blocked until re-run on the Linux evidence lane.

Status: VERIFICATION_PENDING (P3) — 2026-12-20 wave-c4b: Electron 42.5.0 implicit-layer Vulkan .rdc + nonblank ARGB proof verified live on linux_aarch64_gb10; awaiting deployed self-hosted Simple Vulkan widget .rdc + integrated strict gate run
Date: 2026-06-23
Area: GUI widget RenderDoc evidence

## Symptom

The GUI widget RenderDoc goal remains incomplete when:

- `gui_widget_renderdoc_goal_status` is not `pass`
- `gui_widget_renderdoc_goal_blocked_gate_count` is nonzero
- `gui_widget_renderdoc_goal_blocked_gates` lists missing Simple or Electron
  widget RenderDoc proof

Widget fixture coverage alone is not enough. Completion requires live RenderDoc
proof for the generated widget HTML fixture.

## Required Evidence

Completion requires:

- `gui_widget_renderdoc_goal_widget_feature_covered_count` matching the emitted
  `gui_widget_renderdoc_goal_widget_count`
- `gui_widget_renderdoc_goal_missing_widget_features` empty after comparing
  against `gui_widget_renderdoc_goal_expected_widget_features`
- `gui_widget_renderdoc_goal_simple_gate_status=pass`
- `gui_widget_renderdoc_goal_electron_gate_status=pass`
- `gui_widget_renderdoc_goal_blocked_gate_count=0`
- Simple GUI widget `.rdc` evidence on Vulkan Engine2D with `RDOC` magic
- Electron Chromium-on-Vulkan widget `.rdc` evidence with nonblank ARGB proof

Use `scripts/check/check-gui-widget-renderdoc-goal-status.shs --strict` only on
hosts with real Simple Vulkan Engine2D and Electron Chromium/Vulkan `.rdc`
evidence.

## Current Linux Evidence

Resolved on 2026-06-26:

- Simple GUI widget RenderDoc evidence now passes with `RDOC` magic using
  `src/app/test/renderdoc_vulkan_widget_capture.spl`.
- The capture renders
  `test/fixtures/html_css/generated_gui_vulkan_renderdoc_fixture.html` through
  the Simple Web layout pipeline and presents the resulting frame on Vulkan
  Engine2D inside an in-application RenderDoc capture.
- Evidence:
  `build/renderdoc/widget-probe-small/simple/evidence.env`
- Capture:
  `build/renderdoc/widget-probe-small/simple/simple_gui_app_capture.rdc`
- Gate report:
  `doc/09_report/gui_widget_renderdoc_goal_status_2026-06-26.md`

Still blocked:

- Electron Chromium-on-Vulkan widget `.rdc` capture. The ARGB proof is now
  present, so the remaining widget gate is the missing RenderDoc capture file.
- 2026-06-26 Electron display-helper rerun uses the current Chromium Vulkan
  launch flags and records a nonblank 1280x720 ARGB proof with 405674 nonblank
  pixels, but still fails with `missing-rdc`; the Chromium GPU process exits
  `139` under RenderDoc and no `.rdc` is produced:
  `build/renderdoc/electron-display-helper/electron-html/evidence.env`.
- 2026-06-26 no-child-hook RenderDoc diagnostics now record
  `rdoc_renderdoc_hook_children=0`. They avoid the direct child-hook crash path
  but still do not produce a browser GPU-process `.rdc`, so they are diagnostic
  only:
  `build/renderdoc/electron-no-child-hook-renderdoc-display/electron-html/evidence.env`.
- 2026-06-26 visible Electron GPU-process autocapture diagnostics added
  `RDOC_ELECTRON_SHOW_WINDOW=1` / `ELECTRON_CAPTURE_SHOW_WINDOW=1`. Visible
  data-url runs reach load/settle/capture stages, but no valid widget/browser
  `.rdc` is produced; RenderDoc preload crashes the GPU process and lazy
  `dlopen` stalls:
  `build/renderdoc/electron-visible-dataurl-dlopen-dlsym-trigger/electron-html/gpu-launcher.log`.
- 2026-06-26 display-only and ANGLE scheduling-hook diagnostics still fail the
  Electron widget/browser `.rdc` gate. The shim can reach
  `rdoc_autocapture_api=ready`, but RenderDoc ends with `ok=0` and zero
  submit/present/swap counters; a tiny animated HTML page also fails to produce
  `.rdc` under the GPU launcher:
  `build/renderdoc/electron-display-only-small-trigger/electron-html/gpu-launcher.log`.
- The aggregate GUI RenderDoc status now reports
  `gui_renderdoc_feature_coverage_reason=missing-electron-widget-renderdoc`
  rather than `missing-simple-widget-renderdoc`.
- The shared generated HTML fixture now includes a tiny CSS/rAF/WebGL pulse so
  Chrome/Electron RenderDoc probes have continuous browser-side frame activity.
  This does not close the Electron gate; it only removes a static-page trigger
  ambiguity from future browser capture diagnostics.
- A focused Electron GPU-process diagnostic now reaches RenderDoc API readiness
  and Electron DOM audit/geometry, but still fails with no `.rdc` and no
  offscreen ARGB paint:
  `build/renderdoc/electron-gpu-autocapture-elf-trigger-offscreen-failfast/electron-html/evidence.env`.

---

## 2026-11-11 addendum — lane ne11 (P3 traverse, batch ne11)

**Verdict: OPEN, BLOCKED on this host (Linux GPU + RenderDoc + Electron lane required).**

- Every product path referenced above still exists in the tree
  (`src/app/test/renderdoc_vulkan_widget_capture.spl`, the generated HTML
  fixture, `scripts/check/check-gui-widget-renderdoc-goal-status.shs`), so
  there is no stale/dead-reference basis for closure.
- This host is Windows with no Simple Vulkan Engine2D + Electron
  Chromium/Vulkan `.rdc` lane; the 2026-09-13 triage conclusion stands — the
  Electron widget `.rdc` gate remains unproven and "does not run on Windows"
  is not evidence of a fix.
- Grant: on the Linux evidence lane, run
  `sh scripts/check/check-gui-widget-renderdoc-goal-status.shs --strict` with
  real Simple Vulkan Engine2D and Electron Chromium/Vulkan `.rdc` artifacts
  present, and record the resulting gate report under `doc/09_report/`.


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: OPEN, BLOCKED on this host — unchanged from the 2026-11-11 ne11
addendum.** Every product path referenced still exists in the tree
(`src/app/test/renderdoc_vulkan_widget_capture.spl`, the generated HTML fixture,
`scripts/check/check-gui-widget-renderdoc-goal-status.shs`); the Electron
Chromium-on-Vulkan widget `.rdc` gate remains unproven and requires a Linux host
with Simple Vulkan Engine2D + Electron Chromium/Vulkan `.rdc` artifacts. This
Windows lane has no such evidence path. Grant unchanged: run
`sh scripts/check/check-gui-widget-renderdoc-goal-status.shs --strict` on the
Linux evidence lane and record the gate report under `doc/09_report/`.

## Triage 2026-11-13 (Linux aarch64, lane uia) — row stays OPEN

Blocked on this host: needs a live Electron-on-Vulkan RenderDoc capture; neither RenderDoc nor Electron was found on PATH, /usr/bin, /opt or the home directory, and the Simple leg runs the Vulkan backend under simple run (Vulkan-init lane).


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (host-blocked).** This host is Windows with no Simple Vulkan Engine2D + Electron Chromium/Vulkan .rdc lane; all referenced product paths still exist in the tree, so there is no stale-reference basis for closure. Grant: run `check-gui-widget-renderdoc-goal-status.shs --strict` on the Linux evidence lane.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-checked on ARM64 Linux (`thor`, HEAD `4892c7549c3`): `renderdoccmd` and `electron` absent on PATH; still host-blocked and RenderDoc-gated. Status stays `open`.

## Update 2026-12-19 (ARM64 Linux, lane G2)

- `sh scripts/check/check-gui-widget-rendering-fixture-coverage.shs` passed (`PASS — 43 widget kinds checked`, rc=0).
- `renderdoccmd` and `electron` remain absent on `PATH` on `thor`, blocking live Simple/Electron widget `.rdc` capture and `check-gui-widget-renderdoc-goal-status.shs --strict`.
- Transitioned shard `open` -> `blocked` with formal `bug_blockers` (`blk_linux_renderdoc_electron_tools`, `blk_linux_simple_widget_renderdoc_rdc`).

## Update 2026-12-20 (ARM64 Linux, lane C4-B, `9a62ff4fe34` / live Electron twin `74d9fc7bf9f`)

- Updated `scripts/lib/renderdoc-evidence-common.shs` and `tools/electron-live-bitmap/renderdoc_display_html.js` to dynamically probe `$HOME/toolchains/renderdoc/build` and `$HOME/toolchains/xvfb-root/root/usr/bin`, stage build-tree `lib/renderdoc_capture.json` fail-closed (rejecting symlinks, invalid or duplicate same-line `library_path`, backslash/quote/control chars, missing `librenderdoc.so`, and `..` traversal), and run Electron implicit-layer Vulkan capture (`--no-sandbox --disable-gpu-sandbox --in-process-gpu --use-angle=vulkan`) under `timeout`-bounded local `Xvfb` with caller-preserving/chaining `EXIT`/`INT`/`TERM` `trap` cleanup, recursive `host_proc_tree_mem` descendant reaping (with zero new `/proc/` constructs), and settled 1280x720 ARGB export.
- Verified under `MemoryMax=8G` on `linux_aarch64_gb10`:
  - `test/01_unit/scripts/renderdoc_build_tree_layer_manifest_test.shs`: `PASS` (14 scenarios verified at `9a62ff4fe342f5ba8a1ddbc2b29e981e7f98fc76`, including caller trap preservation/chaining, backslash/quote/TAB/CR rejection, same-line duplicate `library_path`, and depth-2 grandchild reaping).
  - `scripts/check/check-shs-host-constructs.shs`: zero regression for `scripts/lib/renderdoc-evidence-common.shs`.
  - `scripts/tool/renderdoc-evidence.shs capture-electron-html` against cached Electron 42.5.0 (verified on pre-rewrite `ab1f5117824`, reachable twin `74d9fc7bf9f804a8c2e5b961a38ac53e85d27fd5` on `origin/release/1.0.0`, zero overlap on `#108` files; not re-executed after shell-hardening pass): `rdoc_capture_status=pass`, `rdoc_capture_magic=RDOC` (`203101` bytes, `driver=Vulkan`, `6` `vkCmdDraw*` calls, `207` chunks), `rdoc_electron_argb_status=pass` (`1280x720`, `403594` nonblank pixels), `rdoc_electron_launch_exit_code=0`, `rdoc_chromium_gpu_process_exit_count=0`; unpacked scratch Electron and `.rdc` artifacts deleted immediately after verification.
  - SSpecs on bootstrap seed: `renderdoc_build_tree_layer_manifest_reproducer_spec.spl` (`2/2 PASS` at `9a62ff4fe34`), `renderdoc_electron_implicit_layer_cleanup_prevention_spec.spl` (`3/3 PASS` at `9a62ff4fe34`), `renderdoc_electron_html_gate_spec.spl` (`12/12 PASS` at `74d9fc7bf9f` twin).
- Transitioned `open` -> `verification_pending` awaiting deployed self-hosted pure-Simple release binary execution of `src/app/test/renderdoc_vulkan_widget_capture.spl` and integrated `check-gui-widget-renderdoc-goal-status.shs --strict` evaluation with retained build-dir `.rdc` artifacts. Evidence: `doc/08_tracking/evidence/wave_c4b_2026-12-20.md`.
