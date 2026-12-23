# UI and GUI Feature Expert

## Role

Maintain feature-specific process knowledge for UI and GUI. Use this skill when work touches this feature area and keep it current as the project process produces new artifacts.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Feature Links

- [GUI architecture](../../../04_architecture/compiler/graphics/gui_layer_contract.md)
- [Drawing stack](../../../04_architecture/ui/drawing_stack.md)
- [Graphical icon system](../../../04_architecture/ui/graphics/graphical_icon_system.md)
- [GUI/web/2D Vulkan RenderDoc capture guide](../../../07_guide/tooling/renderdoc_capture_infra.md)
- [Vulkan-backed 2D rendering guide](../../../07_guide/ui/gpu_backends/vulkan_backed_rendering.md)
- [Web render backend guide](../../../07_guide/ui/web_render_backend.md)
- [App source](../../../src/app/)

## GUI/Web/2D Vulkan RenderDoc Verification

Current canonical setup is macOS-only at the top level. Before claiming
GUI/web/2D Vulkan parity, run the macOS host probe and compare the direct
Electron, Chrome, and pure-Simple lanes from the same fixture:

```sh
scripts/setup/setup-gui-web-2d-vulkan-env.shs --check
scripts/setup/setup-gui-web-2d-vulkan-env.shs --run
SIMPLE_BIN=src/compiler_rust/target/release/simple \
  scripts/setup/setup-gui-web-2d-vulkan-env.shs --renderdoc-simple
sh scripts/check/check-gui-renderdoc-feature-coverage-status.shs
```

Required lanes:

- Electron Chromium with requested `--enable-features=Vulkan --use-angle=vulkan`.
- Original Chrome with the same Vulkan/ANGLE request.
- Pure-Simple GUI/web/2D through Engine2D Vulkan readback.
- RenderDoc `.rdc` evidence with `RDOC` magic for each capture lane before a
  completion claim; on macOS, the supported debug capture is Simple-first and
  browser RenderDoc captures remain exploratory unless Chromium logs and gates
  both prove Vulkan.

Do not report Windows or Linux GUI/web/2D RenderDoc status from this top-level
Mac runbook yet. Those lanes should be added later with their own setup notes
and the same evidence keys, after the macOS workflow is stable.

On macOS, Vulkan readiness means `vulkaninfo --summary` reports MoltenVK, not
that Chrome/Electron accepted ANGLE Vulkan and not that RenderDoc is installed.
The setup wrapper must also record the selected Simple executable and why,
including `gui_web_2d_vulkan_simple_bin_selection_reason`; a fresh macOS-capable
driver should report `macos-vulkan-loader-paths-present`. Homebrew covers the
Vulkan/MoltenVK stack, but the macOS runbook must record
`gui_web_2d_vulkan_renderdoc_macos_homebrew_package_status` because this host
has no `renderdoc` formula or cask. Upstream official RenderDoc support lists
Windows/Linux/Android rather than macOS; use only a project-approved
`RenderDoc.app`/fork or unpacked tree that actually contains `renderdoccmd`.
If Electron or Chrome renders pixels but records `vulkan-angle-unavailable`,
keep the browser Vulkan gate failed and compare only as fallback bitmap
evidence. If `renderdoccmd` is unavailable, the setup scripts expose
`rdoc_status_reason`, `gui_web_2d_vulkan_renderdoc_reason`, package/support
status, and install hints; do not treat missing RenderDoc as a skipped pass.

## GPU-selected GUI content and perf ratchets (2026-11-30)

- The hosted compositor renders GUI-session windows on its selected Engine2D
  backend through `HostCompositor.gui_content_engines`
  (`GuiContentEngineCache`, `src/lib/gc_async_mut/ui/gui_content_renderer.spl`).
  It holds one retained engine per GPU window, keyed by (window, size,
  backend). The engine is released on close or detach, resize, backend
  change, a failed frame, and `close_gpu_surface`. CPU lanes retain nothing.
  Spec: `test/03_system/gui/gui_content_retained_engine_spec.spl`.
- Perf SSpecs measure software vs GPU per frame on fixed scenes. They check
  0 px parity and `device_readback`, and they ratchet the GPU/software permille
  ratio against `test/05_perf/gui/gpu_offload_perf_budgets.sdn` (shared helper
  `test/helpers/gpu_offload_perf_ratchet.spl`):
  - `test/05_perf/gui/gpu_offload_gui_perf_spec.spl` (GUI)
  - `test/05_perf/graphics_2d/gpu_offload_2d_perf_spec.spl` (2D)
  - `test/05_perf/browser/gpu_offload_web_perf_spec.spl` (web)
- How to run:
  - From the CLI: `bin/simple test <spec>`, with `VK_ICD_FILENAMES` set for
    the GPU lanes.
  - From the IDE: the VS Code extension's "Simple Tests" explorer, or the
    "Run Simple Test File" command. Both run `simple test <file>` with cwd set
    to the workspace folder, so open the repo root as the workspace.
  - A GPU lane that VS Code's environment cannot reach prints `not exercised`.
  - On the JIT: `SIMPLE_JIT_SPEC_ENTRY=1 bin/simple run <spec>`. Plain
    `simple test` is the interpreter, where `cuda_vulkan` cannot initialise.
    Ratios differ about 100x between the two engines, so budgets are keyed
    `<lane>_permille` (interpreter) and `<lane>_jit_permille` (JIT), selected
    by `rt_is_jit_runtime()`.
  - A file tagged `@tag:in-development` is neutralised only in a whole-suite
    run. The seed runner treats each file under a directory target as
    explicit, so `simple test <dir>` still reports it as failed.
- Traps:
  - After `present()`, a Vulkan readback is `host_cache_after_device_copy`,
    not `device_readback`.
  - The cuda and cuda_vulkan GUI lanes are 7764 px off the software oracle (web on those lanes is 0 px)
    (`doc/08_tracking/bug/cuda_gui_content_parity_7764px_2026-11-30.md`).

## Re-baselining the GPU-offload ratchets (2026-12-03)

Table and method: `doc/10_metrics/ui/gpu_offload/rebaseline_seed_a02ac5ab_2026-12-03.md`.

- The ratchets are **ratios against software**, never absolute time. A row
  goes over budget when software gets faster and the GPU lane does not move.
  Before calling a regression, put both absolute times next to the committed
  ones; re-baseline only with both recorded.
- A cell that names a GPU lane and renders on the CPU is **not exercised**,
  not a slow GPU result. `gpu_perf_lane_verdict`
  (`test/helpers/gpu_offload_perf_ratchet.spl`, spec
  `test/05_perf/gui/offload_4k/gpu_offload_lane_verdict_spec.spl`) classifies a cell;
  `gpu_4k_sweep_probe.spl` prints it as `verdict=`.
- Measure from a pinned copy of the seed with its sha in every cell header,
  in a worktree, one process per cell under the GPU perf lock, run order
  alternated. `bin/simple` is redeployed by other sessions.
- On the shared GB10, other sessions create Vulkan devices outside the lock.
  `vkCreateDevice` then fails after its retries in about 1 cell in 6 and the
  lane's first frame takes seconds or the lane falls back. Record load and
  count the failures; do not rank 3-frame medians taken under load above 15.
- 4K cells: `test/05_perf/gui/offload_4k/gpu_offload_4k_cells_perf_spec.spl` (IDE frame
  on a retained `IdeGuiFrameEngine`, and a second GUI form). JIT only; under
  the interpreter it prints `not exercised`. `simple test` runs a
  `@jit_spec_entry` spec under the JIT.
- The probe's `ide` scene is the retained engine (the native IDE host since
  #13842); `ide_oneshot` is `ide_render_gui_frame`, which still retains a
  whole frame per frame.

## Host WM input (`src/app/ui.web`, 2026-12-22)

- **Logic is in Simple.** `wm.js` forwards raw pointer frames and runs
  animation. Routing and press pairing live in `WmBridge`; the held press, hover
  dedupe and denial state live in `HostWmPointerLane`, both in `wm_bridge.spl`.
  Every connection shares one `UISession`, so per-client pointer state goes on
  the lane (one per WebSocket connection), never on the session. The titlebar drag still starts in `wm.js`; moving it to
  Simple is the target state.
- **Never hold an input event for a later frame.** The `/ui` loop blocks on
  reads and has no idle tick, so a held event is lost when input stops. #19315
  broke this for hover; #19721 fixed it.
- **Stacking:** `raise_surface` in `window_surface_registry.spl` sets click-to-raise
  order; the later window wins an equal z.
- **Wheel units:** line and pixel deltas differ. Use `host_wheel_scroll_px` /
  `host_wheel_scroll_notches` from `host_input_event.spl`.
- **Dispatch cost:** `UISession.dispatch` hover went from about 16 ms to 8 ms in
  #19314 by caching layout on the widget store revision.

Repo and review rules: [Which repo, which tip, which reviewer](../../../../.claude/skills/spipe.md#which-repo-which-tip-which-reviewer-owner-rules-2026-12-22).

## Update Rule

After research, requirements, architecture, design, implementation, verification, or release work changes this feature area, add or refresh links here so the next agent can start from the current project state.

Template: [feature_skill.md](../../template/feature_skill.md)
