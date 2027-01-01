# browser (Simple Browser) Feature Expert

## Role

Own feature-specific process knowledge for **Simple Browser** — the
`app.ui.render`-contract browser app (`src/app/browser/`). Use this skill
when work touches `src/app/browser/`, its wiring into
`src/app/wm_showcase/`, or its specs.

**Read first for any script, VM, JIT or web-text work:** [simple_web_shared_execution](../simple_web_shared_execution/skill.md) (decisions D01-D14, owner decisions, lane map, TODO id ranges).

## Pipeline Links

Invoke as slash-commands (`/research`, `/design`, …); sources live in `.claude/skills/`:
[research](../../../../.claude/skills/research.md) ·
[design](../../../../.claude/skills/design.md) ·
[impl](../../../../.claude/skills/impl.md) ·
[verify](../../../../.claude/skills/verify.md) ·
[release](../../../../.claude/skills/release.md) ·
[spipe](../../../../.claude/skills/spipe.md) (spec-writing landmines)

## Feature Links

- [Source](../../../../src/app/browser/) — `main.spl` (CLI entrypoint,
  mirrors `src/app/terminal/main.spl`'s shape), `render_adapter.spl`
  (`render_browser`/`render_browser_html`/`render_browser_text`, the
  `app.ui.render.types.RenderConfig`/`RenderResult` contract ~20 sibling
  apps already use — terminal, ide tools, dashboard, office, ...)
- Consumer: [`src/app/wm_showcase/session.spl`](../../../../src/app/wm_showcase/session.spl)
  — the "Simple Browser" showcase window feeds `render_browser_html(...)
  .html_output` through the same
  `simple_web_render_html_to_readback_result_with_engine2d_backend` cascade
  + layout + paint path every other HTML-backed showcase window uses; the
  window opens `simple://home`, the real Hello World page
  (`browser_page_body_html`), not a placeholder/pixel shortcut.
- Glossary: [Simple Browser](../../../glossary.md#simple-browser)
- Sibling apps this mirrors: [terminal feature expert](../../feature_expert/)
  (if/when one exists) — see `src/app/terminal/render_adapter.spl` for the
  identical contract shape.

## Relationship to other "browser" things in this repo (do not confuse)

Three unrelated modules share the word "browser" — know which is which
before touching any of them:

1. **`src/app/browser/`** (this feature) — hosted, `app.ui.render`-contract
   app. Runs in-process, pure function in → HTML/text out. No event loop of
   its own.
2. **`src/os/apps/simple_browser/`** — baremetal/freestanding-only.
   `spl_start()` entry, VFS externs, boots as a QEMU kernel directly via
   `native-build --entry-closure --target x86_64-unknown-none`. Cannot run
   in a hosted session; do not try to reuse it for hosted work.
3. **`src/app/ui.browser/`** — a standalone winit-windowed GUI-widget-tree
   app with its own event loop and host window (`app.spl`/`main.spl`), not
   an `app.ui.render`-contract app. Predates this feature; not touched by it.

## Where to edit and land (2026-12-22)

`src/app/browser/**` is owned by
[ormastes/simple-browser](https://github.com/ormastes/simple-browser): make the
change in a checkout of that repo and open the PR against its `main`. The copy
here is frozen. The engine it calls (`src/lib/gc_async_mut/gpu/browser_engine/`,
`src/lib/gc_async_mut/web/`) stays in this repo. Rules: [Which repo, which tip, which reviewer](../../../../.claude/skills/spipe.md#which-repo-which-tip-which-reviewer-owner-rules-2026-12-22).

Top-100 site captures (WARC) stay outside git by owner decision. Only a
manifest with digests belongs in the repo.

## Update Rule

When the project process creates or changes research, requirements,
architecture, design, tests, implementation, verification, or release
artifacts for this feature, update this skill with the new links and the
current handoff notes.

## Handoff Notes (2026-08-06)

- **Created this session**: `src/app/browser/render_adapter.spl` (new),
  `src/app/browser/main.spl` (new), wired into
  `src/app/wm_showcase/session.spl` (new `WmShowcaseWindowSpec` entries for
  `kind: "browser"` and `kind: "terminal"`; desktop height grown 360→430 to
  fit a second HTML-window row without overlap).
- **Recovered once already**: the first landing of these files was silently
  reverted by a shared-working-copy race (a known hazard class in this repo
  — see `[[reference-shared-wc-environment-traps-2026-07-30]]` in memory)
  before it could be committed. Recreated verbatim from the original
  authoring context; land promptly via plumbing CAS next time rather than
  leaving new files uncommitted in the shared tree for long.
- **Spec-tested since 2026-08-06** (supersedes the earlier "not yet
  spec-tested" note): `test/01_unit/app/browser/browser_render_adapter_spec.spl`
  (9 examples, pure dispatch/content logic — engine calls deliberately
  excluded, one alone blows the spec runner's 10M-op budget) and
  `test/02_integration/app/browser_cli_log_modes_spec.spl` (4 examples,
  process-spawns the real CLI). The wm_showcase pixel-parity gate remains
  separately tracked in
  `doc/08_tracking/bug/wm_showcase_session_capture_spec_no_examples_executed_2026-08-06.md`.
- Full HTML-window renders in this environment cost 30-50 CPU-minutes each
  (interpreted cascade+layout+paint) — the wm_showcase suite now has 4
  HTML-backed windows (gui, web, browser, terminal) instead of 2, so a full
  `wm_showcase` spec run costs roughly double what it did before this
  change. Budget accordingly; do not run it synchronously inline.
- **`--open` real-GUI window landed 2026-08-06** (`115e1b522b6` +
  `88df83a75e5` idle-poll fix + `bb106fcc335` fallback fix):
  `main.spl --open` opens a real winit window via `GuiRenderer`, presents
  one engine frame, blocks until close. End-to-end verified under
  Docker+Xvfb (window on screen with real glyph pixels in 59s); usage guide:
  `doc/07_guide/app/browser.md`.
- **Load-bearing structure — do not "clean up"**: `main.spl` renders the
  pixels and passes them into `run_browser_window_gui(url, w, h, pixels)`.
  Moving the render into `gui_window.spl` looks tidier but silently drops
  the entire engine into the tree-walk interpreter (~10-50x, no diagnostic;
  four 1800s-budget runs never finished before the hoist). Compiler defect:
  `doc/08_tracking/bug/gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`.
- **2026-08-15 session lanes** (specs under `test/01_unit/browser_engine/`):
  - **Vulkan render lane**: `render_lane.spl` gained a `vulkan` lane
    (CPU paint → engine2d `VulkanBackend` present → `device_readback`,
    fail-closed provenance — never labels software pixels "vulkan");
    `browser_renderer.spl create_with_backend` routes `vulkan`/`webgpu`
    through `Engine2D.create_requested_backend` instead of silently
    degrading. Gate: `browser_vulkan_lane_spec.spl`. Docker lavapipe
    end-to-end: `scripts/check/check-simple-web-browser-docker-vulkan.shs`
    (needs a `simple-runtime/vulkan`-featured build at
    `build/browser-vulkan/simple`; `simple-compiler/vulkan` still blocked on
    an incompletely vendored rspirv — see
    `doc/08_tracking/bug/browser_has_no_vulkan_render_lane_2026-08-15.md`).
  - **Script execution + animation clock**: page `<script>` (JS and
    `text/simple`) executes pre-paint; `browser_engine_animated_frames`
    (render_adapter) drives rAF/CSS clocks per frame. The nogc JS subset
    parser now supports `function name() {}` DECLARATIONS (it previously
    dropped them AND the statement after the closing brace). Gates:
    `browser_script_execution_spec.spl`, `browser_animation_clock_spec.spl`.
    Promise / microtask / timer ordering: [js_async](../js_async/skill.md).
  - **Sandbox**: research + gap list in
    `doc/01_research/app/browser/browser_sandbox_model_research_2026-08-15.md`;
    page-script node natives (`require("process")`/`os`, `process.exit/cwd`)
    are now capability-gated (default DENY in `JsRuntime.new_browser`).

## Handoff Notes (2026-08-15, renderer hardening session)

All lanes below verified green this session. Run pattern for specs:
`SIMPLE_TIMEOUT_SECONDS=600 bin/simple test --no-session-daemon <spec>`; add
`SIMPLE_COVERAGE=1` for recordable-coverage runs (quirk: coverage is only
recorded on that flag, and the collector has known decision-skips — see bug
records `coverage_collector_skips_pub_val_and_match_heads_2026-08-15.md` and
`coverage_probe_plan_skips_struct_method_decisions_2026-08-15.md`).

- **Chrome layout-geometry differ** (`scripts/check/check-chrome-layout-geometry-diff.shs`
  + `src/app/ui/chrome_showcase/layout_geometry_diff.spl`). **Trap, round 14
  (2026-09-14):** the renderer's own wall-clock budget (`WEB_RENDER_BUDGET_MS`,
  10 s) truncates the style pass under the interpreter — it broke at node 46 of
  883 on `html.html` and every box came back `(0,0,0,0)`, which reads as "every
  element mismatches". `SIMPLE_TIMEOUT_SECONDS` is the RUNNER's timeout and does
  **not** disable it; the knob is `SIMPLE_WEB_RENDER_BUDGET_MS`, which the
  harness now pins. The differ fails closed on
  `simple_web_layout_last_render_degraded()`, so a truncated render can no
  longer be reported as a comparison. Lifting the budget moved html from 430 to
  329 mismatches. Records:
  `doc/08_tracking/bug/web_render_budget_truncates_geometry_differ_layout_2026-09-14.md`
  and the open follow-on
  `web_layout_vertical_drift_accumulates_16px_per_construct_2026-09-14.md`
  (all 136 root mismatches are dy-only; dx/dw/dh are mostly zero).
- **Chrome counterpart provider**: `src/lib/nogc_sync_mut/spec/evidence/counterpart/chrome_dom_snapshot_provider.spl`
  — real Chrome over pure-Simple CDP at boundary `chrome.dom_snapshot@1`.
  Spec: `test/01_unit/infra/counterpart/chrome_counterpart_compare_spec.spl`.
  Details in the [counterpart_conformance expert](../counterpart_conformance/skill.md).
- **Coverage closure**: ~40 `*_coverage_closure_spec.spl` files under
  `test/01_unit/browser_engine/` drive renderer modules (layout, style,
  paint, dom color, file renderers) to 100% recordable branch coverage.
  Counterpart-side closure record (link, don't duplicate):
  `doc/08_tracking/test/counterpart_branch_coverage_closure_2026-08-15.md`.
- **Vector-font differential lane**: `tools/vector_font_diff/`
  (`run_vector_font_diff.shs`, `chrome_vector_font_dump.js`,
  `simple_vector_font_dump.spl`, outputs in `out/`) + system spec
  `test/03_system/browser_engine/chrome_vector_font_differential_spec.spl`.
  See also [vector_fonts expert](../vector_fonts/skill.md).
- **Docker+Vulkan system lane**: `scripts/check/check-simple-web-browser-docker-vulkan.shs`
  (lavapipe in Docker) now gated by
  `test/03_system/browser_engine/docker_vulkan_browser_spec.spl`.
- **Interpreter fixes landed**: ClassInstance `simple` handling and nested
  field-index assignment — unblocked several of the coverage specs above
  (related record: `engine2d_landing_blocked_on_classinstance_seed_infra_2026-08-15.md`).

## Handoff Notes (2026-08-16, sandbox gate wiring)

- **The seccomp allow-list self-check was orphaned.**
  `src/runtime/test/rt_browser_renderer_seccomp_allowlist_selfcheck.c` landed
  2026-08-15 with the deny-list→allow-list fix and was invoked by **nothing** —
  no runner, no spec, no wrapper. The jail's strongest evidence was unreachable
  from any gate. Now wired by
  `scripts/check/check-browser-renderer-sandbox-seccomp.shs` (fail-closed:
  no-seccomp kernel and no-C-compiler host both give `ERROR — nothing was
  checked`, exit 2), gated by
  `test/03_system/browser_engine/browser_renderer_sandbox_spec.spl`
  (REQ-WEB-BROWSER-014, SANDBOX-N/E/D). Gate ran here: `PASS — 3 check(s)
  verified`, real `SIGSYS` kill on `socket()`.
- **Build trap**: the self-check needs
  `-ffunction-sections -fdata-sections -Wl,--gc-sections`. `runtime_process.c`
  drags in spawn/fork paths referencing `rt_array_len`/`rt_string_data`/`rt_fork_*`
  that a single-TU build cannot link; they must be dead-stripped. Cost one fix
  cycle — the sibling `run_process_piped_write_test.shs` already did this and is
  the pattern to copy.
- **Evidence split is deliberate.** The gate is native C-runtime evidence and it
  passed. The SSpec scenario is **unexecuted** — no admitted pure-Simple runtime
  on this host, and Rust-seed output is not evidence for this lane. So
  REQ-WEB-BROWSER-014 is **not promoted**. Do not read the green gate as a
  promoted production row.
- **Still open, do not claim covered**: problems 2 and 3 of
  `browser_seccomp_denylist_and_inprocess_unjailed_2026-08-15.md` — no
  namespace/privilege drop, and in-process browsers under `src/app/browser/**`
  still evaluate page script unjailed. The gate proves the jail's syscall
  contract, not that every browser surface enters it.

## Handoff Notes (2026-08-16, second pass — namespaces)

- **Problem 2 of the seccomp bug is now fixed** (user/net/IPC namespaces +
  uid/gid drop). The one thing to know before touching it: the order
  `namespaces -> landlock -> seccomp` is NOT rearrangeable. Landlock's ruleset
  has no allow rules, so it kills every write including `/proc/self/uid_map`;
  the seccomp allow-list has neither `unshare` nor `openat`. Move the namespace
  step after either one and the uid drop becomes impossible.
- **Do not make namespace failure fatal.** Ubuntu 24.04's
  `kernel.apparmor_restrict_unprivileged_userns=1` allows `CLONE_NEWUSER` but
  strips capabilities so `CLONE_NEWNET` gets EPERM. Hard-failing leaves NO jail
  on default Ubuntu — worse than seccomp+landlock. Posture is published via
  `rt_browser_renderer_namespaces_active()` instead.
- **To actually exercise the active path**: `docker run --privileged`. Default
  Docker and `--security-opt apparmor=unconfined` both still report
  `unavailable`, so they cannot prove the code works — only `--privileged` did
  (netns `net:[4026533421] -> net:[4026533540]`).
- **PID namespace is intentionally absent.** Don't "fix" it: `CLONE_NEWPID`
  only affects post-unshare children and `RLIMIT_NPROC=0` blocks forking.
## Handoff Notes (2026-08-16, layout box contract system coverage)

- **New system lane**:
  `test/03_system/browser_engine/layout_box_content_contract_spec.spl` states
  the `BeLayoutBox` contract that the `81684d8af46` layout/paint recovery
  settled — content rectangle derived per call from padding/border, element
  named by integer `node_id` and never by an embedded node object. Plan:
  `doc/03_plan/sys_test/browser_engine_layout_box_content_contract.md`; mirror:
  `doc/06_spec/03_system/browser_engine/layout_box_content_contract_spec.md`.
  Layer detail lives in
  [browser_engine layer expert](../../layer_expert/browser_engine/skill.md).
- **Why it exists**: the recovery deleted `_paint_box` (written against a
  nonexistent box shape) but left that shape with no system-tier statement, so
  the defect shape was unguarded. Scenario 3 mutates padding after construction
  — the only assertion that tells a derived content rectangle from a stored one.
- **Coverage boundary, recorded rather than padded**: `_apply_opacity` is
  excluded. Unit tier already closes all four branches, `StyleProps` has no
  `opacity` property, and it has zero product callers — there is no
  CSS-to-paint producer to integrate against.
- **TEST_BLOCKED**: never executed; no admitted pure-Simple CLI in this tree
  (`deployed_selfhost_test_subcommand_segv_blocks_bootstrap_2026-08-16.md`).
  Fail-closed by construction, so it verifies automatically once one exists.
  Do not report it as passing until it has run.

## Handoff Notes (2026-08-16, problem 3 groundwork)

- **The flip-line is now two predicates, deliberately.** `browser_sandbox_worker_routing_available()`
  = `browser_sandbox_routing_probe()` AND `browser_sandbox_render_route_wired()`.
  The probe is operator config (`SIMPLE_BROWSER_RENDERER_WORKER`); the second is
  code capability. Do NOT collapse them — setting an env var must never make the
  browser claim `jailed`.
- **What actually blocks the render route** (verified, not guessed): the broker's
  `render(kind, payload, timeout_ms)` returns `HostedBrowserRendererResult` whose
  payload is a `DrawIrComposition`, NOT `[u32]`; and no render call takes
  width/height (viewport is fixed at `create(generation, width, height)`, changed
  via `begin_resize`). So the app needs a rasterization step it lacks.
- **Do not add the worker arg to the CLI entry casually.** It is dispatched only
  at `src/os/hosted/hosted_entry.spl:285`; importing that into the CLI pulls
  `os.hosted.*` into every `simple` invocation's closure. That is a startup-cost
  design decision, which is why the executable is operator-supplied instead.
- **Layering is NOT the blocker.** 47 files under `src/app/` already `use os.*`.
- **Only the session paths run page script**: `browser_session_pixels_at_time`
  and `browser_engine_animated_frames`. `browser_render_html_to_pixel_array` is
  pure parse/layout/paint. Jail those two, not everything.
- **`to_not_contain` does not exist** despite ~10 specs under `test/03_system/`
  calling it. Use `expect(x.contains("...")).to_equal(false)`.

## Handoff Notes (2026-08-16, third pass — render route wired, startup failure covered)

- **The render route is WIRED.** `src/app/browser/sandbox_render.spl` drives
  broker -> jailed worker -> Draw IR -> software raster -> pixels, and
  `render_adapter.browser_engine_pixels_at` takes it whenever a sandbox is
  requested. `browser_sandbox_render_route_wired()` is now `true`.
- **The blocker that justified `false` was never real.** It was documented as
  "the broker returns `DrawIrComposition`, not `[u32]`, and no rasterizer
  exists". `Engine2dCompositorBackend.render_draw_ir_composition`
  (`src/os/compositor/compositor_engine2d.spl:364`) has 20 call sites, and
  `src/os/hosted/hosted_browser_render_evidence.spl:77` already ran the exact
  sequence. The false negative came from the repo's `.gitignore`-honouring
  `grep` wrapper returning 0 hits. Use `/usr/bin/grep` for absence claims —
  see the rule added to `.claude/skills/spipe.md`.
- **The second "blocker" was real but irrelevant to that flag.** The worker arg
  is dispatched only at `hosted_entry.spl:285` and must not reach the CLI — but
  the broker takes the worker executable as a PARAMETER
  (`hosted_browser_renderer_process.spl:1578`), so the operator-supplied
  `SIMPLE_BROWSER_RENDERER_WORKER` satisfies it with no CLI change.
- **Fail-closed on jail failure**: `browser_engine_pixels_at` returns an EMPTY
  buffer, never an in-process re-render. A fallback would be indistinguishable
  from a successful jailed render.
- **Startup-failure coverage now exists**:
  `src/runtime/test/rt_browser_renderer_startup_failure_selfcheck.c`. Two arms
  that can never SKIP because they fire before any kernel capability is
  consulted — a non-empty envp must be fatal (exit 126), and
  `rt_browser_renderer_sandbox_enter` must refuse without preinit. Both proven
  to bite under sabotage.
- **The gate's check count was a lie and is fixed.** It printed a hardcoded
  `4 check(s) verified`, which would keep claiming 4 if a check were deleted.
  Now accumulated as each self-check passes; currently 6.
- **Live behaviour observed on the Rust seed** (diagnostic, not lane evidence):
  the browser runs and renders (`61 pixels painted`, real font shaping and
  Draw IR). All three routing states are distinct and correct — unset ->
  `worker-executable-not-configured`, bad path -> `worker-executable-not-found`,
  valid path -> the route is actually taken and reaches the broker spawn.
- **The remaining blocker on the sandboxed render is the SEED, not this code**:
  it dies with `unknown extern function: rt_browser_renderer_spawn_sandboxed`.
  The C runtime defines it (`runtime_process.c:889,1408`); the Rust seed's
  extern registry does not. Same class as
  `deployed_binary_missing_rt_raw_i64_to_string_extern_2026-08-04.md`.
- **Google/real-URL rendering is NOT possible from this app.**
  `render_adapter.spl:110-113` returns `"(no page loaded for {url})"` for every
  URL except `simple://home`. Real TLS/HTTP exists
  (`src/lib/gc_async_mut/gpu/browser_engine/net/{fetch,h1_client,tls}.spl`) but
  is wired only into the hosted worker browser. Wiring it here is a separate
  lane; do not claim a real page rendered until it is.

## Do not re-derive the jailed-render sequence (2026-08-16)

**One entry point for a jailed render**: `os.hosted.hosted_browser_render_session`.

```
open(executable, generation, width, height, timeout_ms)  -> Result<Session, text>
render_frame(session, kind, payload, timeout_ms)         -> Result<Frame, text>
rasterize(session, result)                               -> Frame   # for polled frames
close(session)                                           -> bool
```

`Frame` carries BOTH `result` (the worker's `HostedBrowserRendererResult`, incl.
the Draw IR composition) and `raster` (the `[u32]` pixels plus
`rendered_command_count` / `fallback_required`), because evidence paths assert
on draw commands and product paths want pixels.

**Why a session and not `render_html_to_pixels(...)`**: `hosted_browser_animation_evidence`
holds ONE worker across `init` -> `begin_advance(16)` -> `_await_evidence_frame`
poll -> a second rasterize. A one-shot helper cannot express that and would have
broken it. Read every caller before choosing an extraction shape.

**Current callers** (add yourself here if you become one):
- `src/app/browser/sandbox_render.spl` — product path, returns pixels
- `src/os/hosted/hosted_browser_render_evidence.spl` — both evidence functions

**History**: this handshake existed in three copies before the module was
written, and the third copy was authored by someone who had already read the
first. If you are about to write `HostedBrowserRendererProcess.create(...)` +
`Engine2dCompositorBackend.create_named(...)` + `start` + `render` yourself,
stop — open a session instead.

## Tiny browser is NOT downstream of this (2026-08-16, verified)

A common assumption is that the tiny browser depends on the large one. It does
not, at import level. All 37 files under `src/lib/nogc_sync_mut/tiny/`,
`src/os/apps/tiny_browser/` and `src/os/services/tiny_wm/` import only
`std.tiny.*`, `os.services.tiny_wm.*`, `os.apps.tiny_browser.*`, `std.common.*`
and `std.nogc_sync_mut.*` — zero references to `HostedBrowserRendererProcess`,
`Engine2dCompositorBackend`, `render_draw_ir_composition`, the hosted evidence
functions, or anything under `src/app/browser/`. It has its own renderer
(`TinySoftware2D`, `std.tiny.engine2d.software`), and
`.spipe/tiny_ui_web_wm/state.md` explicitly EXCLUDES the full compositor and
full Web renderer from the tiny base closure.

Consequence: refactors of the large browser's render path cannot break the tiny
browser, and conversely the tiny browser must not be "fixed" by importing large
browser modules — that would violate its stated scope exclusion.

## Real page loading merged onto one engine (2026-08-16)

- `src/app/browser/page_loader.spl` = scheme gate (REQ-WEB-BROWSER-015, was
  enforced by NOTHING) + one-entry cache + `browser_load_page_html` -> the
  shared `FetchEngine`. Do NOT add a second fetch path; both browser fronts
  ride this engine now.
- `render_adapter`: text mode shows a load receipt; the ENGINE gets the
  origin's untouched document via `browser_page_document_html`. Failures keep
  the `(no page loaded for {url}: {reason})` shape — never a fabricated page.
- Seed truth (updated 2026-08-16): TCP real AND TLS real — the seed
  interpreter's `rt_tls_*` externs delegate to the runtime rustls client
  (`interpreter_extern/net_tls_client.rs`, driver `runtime-tls` feature), so
  both `http://` and `https://` work live under the seed, with real cert
  verification (self-signed hosts are rejected). Without `runtime-tls` the
  stub variant refuses honestly. Two traps bit this path, both since resolved
  (see `doc/08_tracking/bug/seed_optional_query_comparison_divergence_2026-08-16.md`):
  `.? == false` dead guards — NOT a seed quirk; `.?` returns T? under both
  compilers, so the idiom is dead everywhere (converted tree-wide to
  `.? == nil` / `.? != nil`, spec:
  `test/03_system/feature/usage/exists_check_bool_comparison_trap_spec.spl`)
  — and the seed's missing ByteArray `+` concat arm (fixed at root in
  `interpreter/expr/ops.rs`).
- Seed trap fixed: `.?` + `.unwrap()` on a module-level optional dies in the
  seed's semantic pass (`h1_client.spl` get_mock_registry). Use optional
  `match`. If you see "method `unwrap` not found on class X" under
  `bin/simple run`, this is why.
- GUI viewport limit: `--open` is 64x36; a real page renders as its
  background fill there (text lays out off-frame). Glyph evidence needs a
  larger viewport through `browser_engine_pixels_at`.

## Nested-list UA margins, and the cascade memo (2026-09-14, round 15)

Chrome's `html.css` zeroes `margin-block-start`/`-end` on a list container
(`dir`/`dl`/`menu`/`ol`/`ul`) that has a list-container ANCESTOR — the full 5x5
descendant cross product, so `ul > li > ul` matches through the `li`. Simple
had no such rule; every nested list carried 16 px Chrome does not give it and
`html.html` drifted 16 px per occurrence (`html` 330 -> 230 mismatched once
fixed). Implemented in `simple_web_html_layout_renderer_core.spl` as
`list_container_tag()` / `has_list_container_ancestor()` right after
`tag_defaults()` — the point where the ancestor chain is known and author
declarations have not run yet, which is where a UA rule belongs.

Two traps worth carrying forward:

- **It hides behind margin collapsing.** When the nested list is the li's FIRST
  in-flow child the spurious margin collapses through the li, so the geometry
  is right for the wrong reason. Only an inline run before it (`<li><code>x
  </code><ul>..</ul></li>`) exposes the bug — which is why the drift's first
  step looked like an anonymous-block-box defect and sent round 14 after CSS
  2.1 §9.2.1.1. The anonymous block was correct all along; `div`, bare text,
  `span` and `p` in that position all match Chrome to the pixel.
- **`memo_key` is keyed on `(parent inherit id, tag, em_base, writing mode,
  pres_decls, combined_decls)` and its comment claims those are the WHOLE key.**
  Any new style input that is not a function of those six must be added to the
  key or it silently does nothing on the second node with the same tag. The
  nested-list bit is ancestor-derived, so `ul`-in-`ul` (same tag, same
  inherit-identity parent) copied the outer list's cached margin straight back
  over the zeroing while `ol`-in-`ul` and `dl`-in-`ul` looked fixed. The memo
  only runs when `combined_decls != ""`, i.e. when some author rule matches, so
  a bare-UA fixture cannot reproduce it.

Spec: `test/01_unit/browser_engine/nested_list_container_ua_margin_spec.spl`
(8/8; three controls that must KEEP their 16 px; both defects sabotage-proven
separately). Fixtures for bisecting this family live in
`test/fixtures/browser/anon_*.html` and run through
`GEOM_DIFF_PAGES=<path> sh scripts/check/check-chrome-layout-geometry-diff.shs`.

Known-open neighbours found by the same fixtures: an outer `<ul>`'s top margin
does not collapse out of `<body>` (Chrome y=0, Simple y=16 — neutralise it with
`style="margin:0;padding:0"` when asserting absolute y), and `Style.font_size`
is `i32` so Chrome's fractional `13.3333px` form-control size is lost, which is
the real cause of the `tab-bar` flex-item width cluster.

## Image decoders behind the image store (2026-10-05)

`BrowserSession._store_image_response` (`gc_async_mut/web/browser_session_loading.spl`)
dispatches on the declared media type through
`src/lib/common/image/image_decode.spl` (`image_decoder_format` ->
`image_signature_valid` -> `decode_image_to_argb_bounded`). `image/png` is the
unchanged PNG path; `image/jpeg` (also `image/jpg`, `image/pjpeg`) goes to
`src/lib/common/image/jpeg_decode.spl` — baseline + progressive Huffman,
any sampling, restart markers, bit-exact with `djpeg -dct int`.
`image/webp` goes to `src/lib/common/image/webp_decode.spl` (RIFF + VP8X
container; VP8L lossless with all transforms, color cache, meta codes; lossy
VP8 key frames via `webp_vp8_decode.spl` plus ALPH alpha — all bit-identical
to libwebp; animation rejected by name).
`image/svg+xml` goes to `src/lib/skia/feature/codec/svg_render.spl`: a
static-SVG subset (shapes, all path commands incl. arcs, transforms,
fill/stroke/opacity, viewBox) rasterized with skia's CPU `fill_path_aa` +
`expand_stroke`, at the document size scaled down to the pixel budget;
nothing is fetched (`<image>`, `<use>`, `url()` paints are inert). The session
pixel budget (`BROWSER_MAX_IMAGE_PIXELS`) is passed in and enforced from the
JPEG SOF before allocation. EXIF orientation is recorded
(`JpegImage.exif_orientation`), not applied. Note `img src` data: URLs are
capped at 256 bytes (`SIMPLEOS_HOST_GPU_MAX_IMAGE_URI_BYTES`), so real image
bodies only arrive over the network path. Specs:
`test/01_unit/lib/common/image/{jpeg_decode,webp_lossless_decode,webp_lossy_decode,browser_image_decode_dispatch}_spec.spl`,
`test/01_unit/lib/skia/svg_render_spec.spl`;
fixtures `test/fixtures/image/{jpeg,webp_lossless,webp_lossy,svg}/` (kept out of LFS by a local `.gitattributes`).

## Image binding states and render keys (2026-12-03, lane work/browser-image-key-state-20261203)

- **Keys are per binding, not per URL — on purpose.** `_start_image_source`
  (`gc_async_mut/web/browser_session_loading.spl`) gives every started image
  an opaque `simple-render-image:<n>` key. Paint resolves `url(...)` by plain
  string match, so URL keys would alias pixels across CSP verdicts
  (`simple_web_browser_engine_security_spec` "should bind identical image URLs
  to each node CSP decision"). URL dedupe happens inside `_start_image_source`
  (an `admitted` binding with the same `resolved_url` lends its key). Specs
  assert the bound `resolved_url` plus the key prefix, never an authored key.
- **`<n>` comes from `BrowserSession.next_image_render_key_id`** — monotonic,
  never reset, never a list length. Numbering from
  `admitted_image_sources.len()` let a pending image pruned by `stop_loading`
  hand its successor the key of a still-live image, whose pixels the next
  commit then overwrote (spec "never reissues a live render key after stop
  and a new dynamic image").
- **`BrowserImageSource.load_state`** is `discovered` before start and then
  `admitted` / `blocked` (CSP) / `limit` (resource cap) / `failed` (load
  error). Only `admitted` owns a non-empty `render_resource_key`; decide on
  the state, never on key emptiness. `admitted_image_sources` therefore holds
  every binding, not only admitted ones — count `load_state == "admitted"`.
- **A failed or blocked inline-background binding is retired** by
  `_retire_stale_unadmitted_image_bindings` (`browser_session_runtime.spl`,
  start of `_reconcile_dynamic_image_sources`) once its node drops or no
  longer carries that URL; until then it suppresses re-requests. Re-binding
  a node (admitted -> `simple-blocked-image:load-error`) matches the hidden
  render style's span by the *previous* key (`bind_render_background_url`
  `previous_key`), since that `url()` is already the render key, not the
  authored URL. A `style` write clears `\u0000simple-render-image-style`;
  `_reapply_cleared_background_bindings` (start of reconcile) re-applies the
  node's bindings from the authored style, else an admitted image vanished
  and a failed one fell back to its authored URL. Reconcile only runs when the DOM sync
  reports `image_source_changed`, which now also fires when a style *drops*
  its `url(` (`browser_session.spl` DOM sync). Without that, `url(x)` ->
  `none` -> `url(x)` never retried: the binding outlived the gap. The DOM walk is uncapped on purpose —
  the discovery path stops at `BROWSER_MAX_IMAGE_RESOURCES` (64) and would
  retire live bindings past that. Stylesheet (`render_node_id < 0`,
  positional in `bind_render_stylesheet_image_urls`) and `img src`/`poster`
  bindings are not retired. Reconcile *does* re-read every `<style>` node
  under the final CSP; `BrowserLoadState.stylesheet_claims` makes it skip one
  `url()` occurrence per existing stylesheet binding (consumed before the
  64-source cap), so only genuinely new occurrences bind. Before that every
  reconcile appended a duplicate binding, judged under the final policy —
  a `<style>` above a meta CSP gained a second, `blocked` twin.
- **Image fixtures:** `encode_argb_to_png([p], 1, 1)` is 1x1; with
  `background-repeat:no-repeat` Chrome paints one pixel, so a "2x2 image"
  oracle needs a 2x2 PNG. A 4x4 render of a page without `margin:0` puts
  body content at (8,8), off canvas — no draw-IR command at all.

## HTTP Content-Encoding (h1_client)
`build_request_bytes` sends `Accept-Encoding: gzip, deflate` unless the caller set one. `parse_http_response_bytes` decodes `Content-Encoding` after chunked/length framing (list decoded in reverse; identity no-op; deflate = zlib first, raw fallback), then drops `content-encoding`/`content-length` from the returned header text. Unknown tokens (`br`, `zstd`: not advertised) and decode failures are parse errors, never a pass-through. Cap: decoded size > `BROWSER_MAX_RESOURCE_BYTES` errors, but the check is post-decode (decoders buffer fully). zstd is held back only because `std.common.compress.zstd` costs ~29 MB RSS per interpreted process (the decoder handles predefined/repeat tables since #3739) (gzip+deflate cost ~6 MB). Spec: `h1_content_encoding_spec.spl`.

## Form-control geometry vs Chrome 159 (2026-11-14)

Spec: `test/01_unit/browser_engine/form_control_chrome159_geometry_spec.spl`
(every number is a Chrome 159 `getBoundingClientRect`). Residue:
`doc/08_tracking/bug/web_form_control_chrome159_residue_2026-11-14.md`.

- **`web_glyph_scale(fs)` is `fs / 8`, so "scale 1" means 8..15 px, not 8.**
  The bitmap-cell inked-width clamp in the style stage keyed on the scale and
  widened real-face advances at 13 px (`l` 3 -> 4). It is now gated on
  `font_size <= 8`. Any other `scale == 1` test in this engine deserves the
  same suspicion.
- **A constant fitted on one label hides text under-measure.** The select
  "arrow" was 22 only because `Alpha` measured 33 instead of ceil(34.09) = 35;
  Chrome's interior is 20. Sweep the EMPTY control and several labels before
  believing an intercept.
- **The UA control font is 40/3 px.** `Style.font_size` is integer (13), so
  labels are measured by resolving the run at `40/3 * 30 = 400 px` and
  dividing (`form_control_label_width_px`). A control with an author
  `font-size:13px` is indistinguishable and measures 2.5 % wide.
- **Text-control widths are FACE metrics**: `(size-1)*round(xAvgCharWidth) +
  round(bbox width)` for input, `cols*round(avg) + 15` for textarea. Keyed by
  resolved face identity (Liberation Sans / DejaVu Sans Mono vs the
  Helvetica/Menlo numbers) because nothing reads OS/2 or `head` here.
- **Anything that reads an ATTRIBUTE before the author cascade must be in the
  cascade memo key** (`ua_control_decls`, like `nested_list_ua`): the key is
  per tag, so a checkbox copied the text `<input>`'s cached style.
- **No-doctype fixtures are quirks mode in Chrome**: `form` gets
  `margin-bottom: 1em`. Do not assert a y BELOW a `<form>` from such a fixture.

## SimpleScript VM parse cache (2026-11-30)

- `simple_script_vm.spl` parses each expression text once into a
  `SimpleScriptExprPlan` (`_ss_plan_expr`, cached in `expr_plan_ids` /
  `expr_plans`) and each plain statement line once into a
  `SimpleScriptStmtPlan` (`_ss_plan_stmt`). `_eval_expr` only dispatches on
  the cached plan kind. Plans hold STRUCTURE only: lambdas still push a fresh
  fn and capture the env, map literals still allocate, string interpolation
  still evaluates per run. Both caches reset in `install_document(.., true)`.
- Globals resolve through `var_index` (name -> slot; global names are unique).
  Frame and closure scopes stay linear (small, and may hold duplicates).
- Trap: `simple_script_security_check` rejects any source containing `fs.`,
  so a script variable named `fs` makes `execute` return false with no log.
- Specs: `test/01_unit/lib/gc_async_mut/gpu/browser_engine/script/`.
- Depth: `SIMPLE_SCRIPT_VM_MAX_DEPTH` (512 nesting units, ~4 per script call)
  must stay under the seed interpreter's 1000-frame host limit (1024 hit it).
  Exceeding it sets `depth_exceeded` + `error`, stops every block, and makes
  `execute` return false. The old limit of 32 silently cut recursion off at ~8
  calls, so fib(8) gave 20.
- `%` on a float operand is the truncated float remainder (`_ss_mod`).
- After a depth overflow nothing is written: index, map-key and property
  targets re-check `depth_exceeded` after evaluating the receiver/key, since an
  overflowed sub-expression yields none (index 0), not an abort.
- Each plan cache is dropped once it holds 4096 plans. Text `.length` / `.len()`
  count bytes, matching byte indexing `s[i]`.

## JS libraries in the page engine (2026-12-01, lane work/js-libs-gui-effects-20261201)

Sanity guard: `test/03_system/feature/js/js_builtins_sanity_spec.spl` (11 its,
~80 s, BrowserSession page per it). Engine: `src/lib/nogc_sync_mut/js/engine/`.

- **Global object.** `window`/`globalThis`/top-level `this` are one namespace:
  an identifier miss falls back to the window object's slot, and a window
  property miss falls back to the global scope (`interpreter_eval.spl`
  identifier arm, `interpreter_object.spl` `get_object_property` tail). UMD
  bundles write `root.X = ...` and read `X` bare.
- **Builtin values.** Native method stubs are cached per name as hidden globals
  (`_cached_native_value`, `__simple_native_*`) — never `_register_native` on a
  hot read, it grows the function table per read. `NATIVE_PROTO_METHOD` (-2001)
  = `Array.prototype.slice` & co; `NATIVE_STATIC_METHOD` (-2002) = `Object.keys`
  read as a value; it re-enters `eval_call` by NAME (`Member(Identifier(ctor))`),
  so it is only listed for statics a by-name arm implements (`_is_call_site_static`).
- **Trap: stub recursion.** A proto-method stub that re-dispatches through
  `eval_call` lands in `_member_call_fallback` on a miss, which calls the stub
  again — stack overflow (underscore/handlebars, rc=134). Answer such methods
  directly in `_invoke_proto_method` (hasOwnProperty, propertyIsEnumerable,
  isPrototypeOf, toString, call/apply/bind).
- **Accessors.** `Object.defineProperty` get/set live in hidden
  `__simple_get_<k>` / `__simple_set_<k>` slots; reads/writes consult them only
  when `has_accessors` is set (cold path). Object-literal and class `get`/`set`
  members use the same slots (parser emits `__simple_get_<k>` keys).
- **Unary `+`** did not parse (`+"5"` was `undefined + "5"`); fixed in
  `_js_parser_binary_operator_is_unary` with a `a++ + b` guard. ToPrimitive now
  runs for unary +/-/~ and numeric binary ops, gated on an object operand first.
- **Probe harness.** Seed `run` of a driver that opens a `BrowserSession` and
  evaluates a library file, then a probe that assigns `__r`; read globals via
  `window.X`. Simple string literals interpolate `{...}` — escape JS object
  literals as `{{ }}` in specs.
- **Library sanity suite** (2026-12-01): `test/03_system/feature/js/libs/` —
  one green `*_sanity_spec.spl` + one `@tag:in-development` spec per area
  (utility, date, template, ui, chart), fixtures + licenses in
  `test/fixtures/js/libs/`. Each `it` loads fixtures into a BrowserSession page
  (`run_after_libraries`), 30-220 s per file. Flip an in-development scenario
  by moving it to the sanity file; open rows are todo 706-713.
- **ES2015 params** are lowered in the PARSER (`_js_parser_lower_params`):
  defaults/rest/destructuring become a JS prologue on the body source. The
  interpreter still binds params by plain name — keep it that way (perf lane).
- **Date/Map/Set/WeakMap/WeakSet** are JS source (`JS_BUILTIN_POLYFILL_SOURCE`,
  `interpreter_object.spl`) installed on the first identifier miss of one of
  those names. Date is UTC with a deterministic clock (`NATIVE_CLOCK_NOW` =
  2026-01-01Z + `timer_current_time_ms`, so `advance_time` moves it).
  keys/values/entries return arrays — no iterator protocol yet (todo 712).
- **Truncation is real now.** `pop`/`shift`/`splice`/`length = n` call
  `ObjectStore.truncate_array`, which marks detached index slots
  `DEAD_SLOT_OWNER` (-7); `sync_prop_slots` must skip them. Polyfills may splice.

## Real-library language gaps closed (2026-12-02, lane work/js-libs-fixes-20261202)

Green and moved to sanity: React.createElement, Chart.register, dayjs, Mustache, underscore,
plus 7 builtins scenarios (labels, destructuring defaults, getters, stale
slots, array ToPrimitive, Map/Set for-of/spread, shorthand methods).

- **Parser:** labels (`L: for`, `break L`/`continue L` ->
  `LabeledStmt`; loops read `pending_loop_label`), function-declaration hoisting
  (`_js_parser_hoist_fn_decls`), `return!0`, `void`, `typeof(`, nested/default
  destructuring (`_js_parser_binding_target`), object members
  (`_js_parser_object_member`: spread, computed, get/set, methods), class fields
  and statics (`__simple_sfield_`/`__simple_static_` keys). A sign after a
  keyword is unary, unless the keyword follows `.` (`rxjs.of + ','`).
- **Trap: arrow `this`.** Arrows must take `this` from their closure env
  (`_arrow_lexical_this`), not the call site; class fields exposed this (marked).
- **Trap: spread calls** lower to `.apply(recv, ...)` — pass the member's
  receiver (`_js_parser_spread_receiver`), never null.
- **Trap: `push.apply(arr, xs)`** used to mutate a COPY; `_invoke_proto_method`
  now works on the real array and writes array-likes back.
- **`abstract_equals` was strict.** Loose `==` now coerces primitives and runs
  ToPrimitive when one side is an object (dayjs). `{} == '[object Object]'` is
  still false.
- **`Array(n)` / `new Array(n)`** make n holes (`_js_array_ctor_call`).
  `String.prototype.search` added (Mustache); `fn.length` = params before the first default or rest (the parser appends a hidden `__simple_len_<k>`; underscore sizes `Array(fn.length)`).
- **Trap: class fields are a step, not constructor text.** The parser emits
  them as a hidden `__simple_fields` member; `_js_init_fields` runs it at
  base-constructor entry and right after each `super()` returns (also the
  implicit one, and one nested in a block). Splicing them into the constructor
  ran them before `super()` and dropped the implicit `super(...args)`.
- **Setter errors propagate:** `_assign_object_property` / `_write_member_value`
  return a result; never discard a setter call's result.
- **Trap: do not make an identifier miss throw ReferenceError.** Without `var`
  hoisting, react-dom/Vue/rxjs read vars before their assignment and die.
  Catchable ReferenceError waits on scope resolution (JS perf lane); todo 711.

## Simple page scripts (`<script type="text/simple">`) — 2026-12-01

Design: `doc/05_design/ui/web/simple_page_script_shared_execution.md`. Read its shared-component table before touching script execution in either the JS engine or the Simple page path.

- `SimpleScriptDomVm` is not the Simple language: it splits source text line by line, binds `val x: i64 = 1` to a variable named `x: i64`, and evaluates unknown names to none. It is frozen as a transitional engine; do not extend it.
- The seed can compile and run Simple source in-process from any library: `rt_jit_create` / `rt_jit_compile_source` / `rt_jit_call_i64`. Measured on seed `f43f68c218e`: fib compiles in 11.7 ms and fib(35) runs in 0.090 s. Text, lists, capturing lambdas, structs, `match`, module-level `var` and `print` work.
- That JIT is not a sandbox. Page source declaring `extern fn rt_env_get` read the host environment; `use` and undeclared `rt_*` calls fail to compile. There is no step or time budget and calls pass only i64. TODO 581-583, 588 (traps kill the process) and 589 (the JIT entry skips the type checker) are the seed changes that close this; no page path calls the JIT until all five are in the deployed seed.
- `app.io.jit_sffi.jit_eval` (self-hosted frontend + interpreter) costs 33 s and 1.7 GB to import under the seed and fails on a recursive function. Do not route pages through it.
- Shared with the JS lane, one of each: the execution budget type in `src/lib/common/`, the DOM/BOM capability module, `pump_script_turn`, the JIT wrapper. JS keeps its own bytecode tier; only the native tier is shared.
- Step 1 landed with the design: `ScriptExecutionBudget` (`std.common.script_host.execution_budget`), `script_source_admission_error` (`std.common.script_host.script_trust`) and `SandboxedJitModule` (`std.jit.sandboxed_jit`, trusted bundles only, no page caller yet). The VM now charges one step per loop iteration and per script call (262,144 per task; `vm.budget.step_limit` is settable) and stops with `vm.error` at `match`, `class`, `struct`, `enum`, `impl`, `trait`, `use`, `import`, `break`, `continue`, `pub`, `loop`, `try`, `catch`, `unsafe`, `with` and `defer` wherever one starts a statement or an expression, and at an inline `if` / `while` / `for` body (`if c: stmt`) or an `if` / `elif` / `else` / `while` / `for` used as an expression (`val y = if c: 1 else: 2`). Malformed expressions (`foo bar baz`, `1 +`) still run silently (TODO 691). The old silent 4,096 loop cap is gone.
- Measured: compiled fib(20) 40 µs against 193 to 271 ms in the VM and 61 µs in node 22; tight `%` loops are 4x to 5x slower than V8.
- In a spec, write `\{` and `\}` inside a text literal that holds page source with interpolation, or the host interpolates it first.
- The seed JIT entry is not the full frontend: it skips the type checker (`val` reassignment and `1 == "1"` compile), and a trap kills the process (`10 / 0` is SIGILL, unbounded recursion aborts). TODO 588 and 589. Probe such cases one per process.
- DOM capability (S2, first slice): `script/dom_capability.spl` holds `DomCapabilityContext` (authority bits, per-task `mutations`, first `denied` reason). The VM's `getAttribute` / `hasAttribute` / `setAttribute` / `removeAttribute` go through `vm.dom_ctx`; a refused operation stops the script. Setting an attribute to its current value records nothing and no longer dirties the DOM. Operation ids are meant to become `HostOperation.op_id` values (`std.common.exec_contract`). `dom_api.spl`'s `node_get_attribute` reports a present-but-empty attribute as absent; the capability does not.
- Document lookups (`getElementById`, `querySelector`, `querySelectorAll`, `document.body`, `document.title`) pass `_admit_dom_read`, the same gate as `_find_node`; without it an attribute selector is a value oracle. Option `selected` changes from `selectedIndex` and `value` are recorded: `browser_select_update` is shared with BrowserSession, so the VM replays each changed option through `dom_ctx`.

## JS codec answers come from execution, not exact source (2026-12-01, D14)

`JsRuntime.eval` checks `_eval_browser_host_fast_path` (runtime.spl) before
parsing. Its 15 TextEncoder/TextDecoder/WebAssembly.validate exact-string
entries were deleted: they ignored runtime state, such as a global replaced by an
earlier eval. Traps found behind them:
- Plain `JsRuntime.new` had no `Uint8Array`/`ArrayBuffer` globals; only
  BrowserSession registered them. They are now in `setup_globals`.
- `encodeInto` counted `read` in bytes and split multibyte sequences. It is now
  WHATWG (whole sequences, UTF-16 `read`).
- The honest cost of `new TextEncoder().encode('hello')` is ~10 ms/eval on the
  seed (TODO 693). JS strings are code-point based (TODO 694).
  `String.fromCharCode` is missing (TODO 692).
- `node_api_conformance_spec` `_eval_str` calls `JsLogger.new(LogLevel.Error)`
  (arity error), so 215 of its 218 failures never reach `eval`. Use
  `JsLogger(level: ...)`. Evidence specs: `test/03_system/feature/js/text_codec_general_spec.spl`
  and `test/03_system/app/browser/feature/wasm_validate_general_spec.spl` (node 22 oracle).
- About 100 other exact strings (process/os/Buffer/require/fs/http) remain in
  the same function and in `_eval_node_file_fast_path`. They are the same D14 class.
- A native throws a real Error object with `_native_throw_error(kind, msg)`
  (interpreter_native.spl); a thrown string has no `e.name`. The decoder is the
  WHATWG state machine (`_native_utf8_decode_from`, one U+FFFD per maximal
  subpart). `WebAssembly.validate` checks section ids/order and
  function/code counts only (TODO 628).
- `new Object()` evaluates to undefined (TODO 629): build options objects with
  literals in specs, or they silently lose their properties.

## JS engine execution speed and watchdog (2026-12-01)

Engine: `src/lib/nogc_sync_mut/js/engine/` (`JsInterpreter`), a tree-walker the seed JIT-compiles.
Roadmap and all numbers: `doc/05_design/lib/js_engine/js_engine_execution_perf_roadmap.md`.

- **Speed today:** 150x to 1,700x slower than a cold V8 run on five micro-benchmarks, about 5,000x on a long hot run. About 7 µs per `s = s + i` loop iteration, 18 µs per call, 0.4 µs floor per node. Tree-walker tuning cannot reach the 2x goal; that needs the bytecode and compiling tiers (todos 574, 575).
- **Step watchdog:** `JsInterpreter.execution_step_budget` (default 20,000,000; creating a scope costs 20 steps because environment frames are never released). Every task starts through `_begin_task_budget`. At the limit `eval_expression` returns `Err("RangeError: Script execution step limit reached")`. Lower the budget in a spec; never test exhaustion with the default. Loops have no cap of their own.
- **`this`:** the receiver of the running call; an undefined receiver (top level, plain call) is the host window when a host is attached (`_sloppy_this`), `undefined` on a bare interpreter. The engine has no strict mode.
- **Identifier lookup order:** `this`, then `_script_binding` (scope chain, including the global frame), then the host and lazy-global name chain, then `global_var_names`. A global-frame binding that is `undefined`, or is named like a host object (`window`, `document`, ...), still goes through the chain.

Traps:

- **A spec on a bare `JsInterpreter` does not cover host names.** `window`, `self`, `document` and `this` behave differently with a host attached; test those through `BrowserSession.eval_script` (`browser_session_js_this_spec.spl`). In a spec string, `{ v: 4 }` is read as interpolation: use a raw string `r"..."` for scripts with object literals.

- **Never return a placeholder value at a limit.** The first watchdog fix returned `undefined` and unwound through `control_return`; the script kept evaluating and stored `NaN`. Return `Err` so `?` unwinds.
- **The global frame holds only script declarations.** Builtins are in `global_var_names` (`define_global_value` appends, never replaces, and `lookup_global_value` scans it linearly).
- **`do { } while ()` is not parsed** (todo 576): the body never runs and `while (true)` after it does not loop.
- **Benchmarks under 100 ms are noise** on the shared host (2x between runs). Use 100,000+ iterations, a base worktree pinned to a sha, alternating order, and time `execute()` in-process: start-up is 8 to 14 s wall and 1.2 GB.
- **`simple test` runs a spec as a `simple run` child, but most engine specs run in the seed interpreter**: reading `error.message` from an untyped `Err` fails JIT lowering and drops the whole spec to interpreter mode (about 45x slower). Never let a spec use the default step budget, and time with a harness that does not read `.message`. A spec file outside the repository tree reports `executed=0`.
- **`browser_session_security_boundary_spec.spl` does not finish** within the runner's 900 s budget; run single cases from a temporary copy inside `test/`.
- **`Dict.get` on a field is O(size)** in the seed interpreter; use `has` then `d[k]`, or arrays indexed by id.
- **Lazy `arguments`:** a call's frame keeps `pending_args`; the object is built on first read (`_materialize_arguments`) and the pending values are GC roots. A new call path must call `env_stack.set_pending_args`, or `arguments` is undefined in it.
- **Frame release:** a call that registered no function drops its frames (`_release_call_frames`). This is sound only while frame ids live in call frames and `JsFunction.closure_env` alone; anything new that stores a frame id must register a function or block the release.
- **A released scope is still charged** `JS_SCOPE_STEP_COST`: process RSS grows per call even with frames released (todo 571), so the cap of about 870,000 calls per task stays. Refunding it brought a runaway call loop back to 14 GB.
- **`git push --force-with-lease` fails the pre-push hook** ("EMPTY ref-rows file"); push a rebased topic branch with `git push origin +<branch>`.
- **Timing under load above 30 on this 20-core host is unusable** for differences under 30 %; count-based evidence (objects allocated, frames added) is deterministic and belongs in the spec.
- **Bytecode tier (`bytecode_tier.spl`, `_bytecode_run`):** plain global functions made of `var`, `if`, `while`, `return` and expressions are compiled on first call; anything else stays on the tree-walker (todo 597). A sub-expression that names no local is evaluated by the tree-walker in the global scope. Turn the tier off per interpreter with `interpreter.bytecode.enabled` (copy out, set, store back) to compare tiers; `bytecode.states[fn_id] >= 2` means compiled.
- **A compiled call has no `Environment` and no call frame**, so anything that needs one (`this`, `arguments`, closures) must keep the function off the tier in `js_compile_function`.
- **Coroutine bodies never compile:** `_bytecode_index` refuses a body whose first statement is the `__simple_coroutine:<kind>` directive the async/generator parser adds (`js_bc_coroutine_body`), so async functions and generators keep returning a Promise / generator. The tier is OFF by default (`js_bytecode_cache_new`) until todo 598: the walker keeps an undeclared assignment in the function frame where the tier makes a global, and the walker cannot just define the global because it does not hoist `var`.
- **Page scripts run Node-compat OFF.** `script_runner` (`run_script_with_type`, `run_page_scripts`, `run_page_scripts_with_dom`) and `web_multi_script_engine` build their runtime with `js_browser_runtime_with_default_logger` (`JsRuntime.new_browser`), like `BrowserSession`; `js_runtime_with_default_logger` (Node compat ON, real host cwd/home/fs) is for Node-host specs only. Deny spec: `page_scripts_bom_globals_spec.spl`.

## Script turn pump (2026-12-01)

`BrowserSession.pump_script_turn(now_ms)` (`web/browser_session_runtime.spl`) runs one
turn in the #13335 S3 order: JS due timers (each followed by its JS microtasks), then
Simple-script timers (`SimpleScriptExecutor.tick`). rAF stays in the frame path.
`advance_time(ms)` no longer jumps straight to the target. It steps through every timer
deadline (`_next_timer_step_ms`: JS tasks that are not `is_animation_frame`, plus
`SimpleScriptExecutor.next_timer_due_ms`), so an interval fires once per period across a single
jump. It runs at most `BROWSER_PUMP_MAX_STEPS` = 256 steps per call. At the cap the turn ends: the clock moves to the target but no catch-all drain runs, so remaining due timers stay due and the next call drains them in deadline order, each overdue interval once (WEB-PUMP-005/006). Pending JS DOM edits are published once per turn, and before a Simple callback only when it is not timer-only (`_simple_callback_is_dom_independent`, WEB-PUMP-007/008). Known gap: the catch-up drain runs all JS timers before all Simple timers (todo 799).
rAF deadlines are excluded from stepping, so a self-rescheduling rAF fires at
most once per call. `EventLoop.next_timer_due_micros` is the timer-only deadline;
`next_due_micros` still includes the rAF deadline. Deliberately NOT routed through the pump:
`_flush_runtime_side_effects` in `browser_session.spl`. It runs inside `eval_script`, and
running Simple callbacks or a real clock there would fire timers in the middle of an eval.
Trap: a Simple `body_text` callback resets the document and kills a running interval, so
specs observe Simple timers through `title`. Spec: `browser_session_async_spec.spl`
WEB-PUMP-001..008.

## GUI effects suite and script-originated dispatch (2026-12-01, lane work/js-gui-effects-20261201)

- **Suite:** `test/03_system/feature/web_platform/effects/` —
  `widget_effects_sanity_spec.spl`, `interaction_effects_sanity_spec.spl` and
  `css_effects_sanity_spec.spl` (green regression guards; the last was
  `gui_effects_in_development_spec.spl` until all eight cases passed on
  2026-12-31). Each scenario goes through the
  spec-local `run_effect(html, steps)`: a step is a script, `adv:N` (16 ms
  frames), or a host gesture `click:<id>` / `down|move|up:<id>:x,y`.
- **Oracle method:** expected values come from Chromium 1255 headless driven
  over CDP with real frames (`Runtime.evaluate` + `Input.dispatchMouseEvent`).
  `chrome --headless --dump-dom` does NOT run frames (no rAF, timers or
  transitions advance), so it is not an oracle for effects. Keep the same
  HTML/script on both sides. Trap (2026-12-01): `Input.dispatchMouseEvent`
  timed out (10 s) on the first gesture in every run, including a
  gesture-only fresh session, so gesture cases could not be re-verified that
  day; script-only cases were fine.
- **Script dispatch design (one registry):** the session table
  `BrowserRuntimeState.dom_callable_listeners` stays the only listener
  registry. Every rebuild publishes a read-only view of it into the
  interpreter (`host_listener_view_*`, `_browser_dom_listener_view`).
  `dispatchEvent` from script (`_native_dom_event_dispatch`,
  `interpreter_native.spl`) walks the JS `parentNode` chain (+ document and
  window when connected) and, per node, snapshots the view with the pending
  `pending_host_event_*` registrations replayed over it, so listeners added
  earlier in the same script are found and listeners added during dispatch do
  not run for that node. `once` and removals during dispatch go through
  pending `remove` ops; the host executor also queues one when it retires a
  `once` listener, so a nested script dispatch never refires it. A listener
  exception is logged and dispatch continues (Chrome); re-dispatching an event
  mid-dispatch throws InvalidStateError (`host_event_dispatching_ids`).
  Deviations: a plain object is accepted as an event and a non-object
  argument returns false without dispatching (Chrome throws TypeError for
  both) — the hardening fixture dispatches a plain object and the
  ScriptRunner host (script_dom_bridge_spec) a bare type string.
- **click():** prelude `__simple_el_click` dispatches `new MouseEvent('click')`
  (isTrusted false, detail 0); checkbox toggles before dispatch, reverts on
  preventDefault, else fires input + change (Chrome marks those two trusted;
  ours are not); summary toggles its details. Event/UIEvent/MouseEvent/
  KeyboardEvent/FocusEvent/CustomEvent are prelude JS constructors writing the
  host flag names (`propagationStopped`, `immediatePropagationStopped`,
  `defaultPrevented`).
- **Open gaps:** todo 714 — appending a new element directly under `<body>`
  from script fails the DOM publish with `invalid_document`
  (`adopt_host_body_bridge` needs an unchanged element count;
  `_refresh_dom_node` cannot bind new nodes); appending inside a div works.
  Breaks tooltips/toasts. Todo 715 — no layout readback for scripts (no
  `getComputedStyle`, fixed `getBoundingClientRect`, no `offsetWidth`/
  `offsetTop`), blocking transition/keyframe/transform/CSS-variable/sticky/
  flex-grid reflow effects.

## 2026-12-03 — bytecode tier: global receiver with an object or array literal argument

`compile_call` (bytecode_tier.spl) keeps the lazy global-receiver form (`JSON`,
`Object`) only when every argument is pure, because JS evaluates the receiver
before the arguments (`o.m((o = p, 0))` must call the old `o.m`). #13720 made
that gate, but `_bc_expr_pure` rejected object and array literals, so
`JSON.stringify({ a: 1 })` fell to the register path and returned undefined.
`_bc_expr_pure` now accepts arrays and plain `key: value` object literals of pure
elements (not spread, computed keys, accessors, `__proto__`). The seed `f43f68c218e` lacks `rt_jit_sandbox_create`, so
5 other cases of `js_bytecode_tier_spec` fail there for that reason alone.

## 2026-12-03 — script pump: cross-engine deadline order (TODO 799)

`advance_time` steps by `_next_timer_step_ms()` (min over JS and Simple timers),
but a catch-up turn after the 256-step cap starts with `monotonic_time_ms`
already at the jump target, so the old drain at "now" ran every JS timer before
every Simple timer. Each step now drains with a bound: `drain_due_timers_until(step_ms,
now)` (JS) and `tick_until(step_us + 999, now_us)` -> `ScriptEventLoop.drain_expired_until`
(Simple) fire only timers due at the step deadline; intervals still reschedule from
`now`, so the interval backlog collapses to one fire (WEB-PUMP-005). Ties at one
step keep JS-then-Simple (WEB-PUMP-001/009). Cross-engine registration order is not
tracked, so equal deadlines are engine-ordered, not registration-ordered. Test
observable: engines do not see each other's live title writes before a sync, so
use absolute `document.title = 'J'` vs Simple `title "S"` and check who ran last.

## 2026-12-03 — FIXED: register-held builtin namespace receivers

Was open after #13834: `JSON.stringify(g())`, `Object.keys(g())` (impure
argument) returned undefined on the bytecode tier, because `CALLM` with a
register receiver calls `eval_call(Member(Literal(recv)))` and the `JSON` /
`Object` branches of `eval_call` match the receiver's identifier NAME. The fix
makes the namespace values dispatch themselves, so the `pure_args` guard and
receiver-before-arguments order are untouched:
- `Math` / `JSON` are namespace objects built by `_js_builtin_namespace`
  (interpreter_object.spl), used by `setup_globals` and created on first read
  in a bare interpreter (they read undefined before). JSON's `parse` /
  `stringify` are `NATIVE_STATIC_METHOD` stubs that re-enter the call-site
  implementation; the old natives -30 / -31 (no parse handler, stringify was
  `js_to_string`, giving `[object Object]`) are no longer installed.
- `_member_call_fallback` runs a call-site static (`_is_call_site_static`) on a
  held constructor value (`var O = Object; O.keys(x)`) through
  `_invoke_static_method`, as the `Object.keys` value stub already did. The
  held-constructor set (`_builtin_ctor_name`) also covers `Symbol`,
  `ArrayBuffer`, `Uint8Array`, so `Symbol.for`, `ArrayBuffer.isView`,
  `Uint8Array.from`/`of` dispatch from a register too.
- #13875's `literal_receiver` warn-only path in `_eval_call_resolved` (a
  workaround for this bug) is removed: every non-function call throws
  TypeError on both tiers (`var o = {}; o.nope()`).
Aliases (`var J = JSON; J.stringify(..)`) now work on both tiers too. Pinned by
`js_bytecode_tier_spec` "dispatches builtin namespace methods through a
register-held receiver" (bare and `setup_globals` harnesses).

## 2026-12-03 — browser_session_spec 39/89 -> 75/89 (lane work/browser-session-spec-fix-20261203)

- **The big red cluster was not a TypeError.** The spec NOTEs blamed "undefined
  is not a function"; a probe printing `session.warnings` showed the one warning
  was `browser native globals: undefined:undefined:undefined`. The runtime
  recorded that diagnostic on every scripted load, so every `warnings.len() == 0`
  oracle failed. It now fires only when a Node global (require/process/Buffer)
  actually leaks (`browser_session_runtime.spl`, runtime init). The
  `webgpu_js_wasm_simple_spec` helper that pinned exactly one diagnostic was an
  accommodation (#67c55967cd3) and now expects zero warnings;
  `tools/electron-shell/pure_simple_browser_daemon.spl` still filters the prefix.
- **Lost spec helpers**: `_browser_route`, `_browser_focused_author_id`,
  `_browser_image_png_hex` (+ their imports) were dropped by the
  `88aac2ffe28` transplant; restored from `88aac2ffe28^`. `n.to_hex()` on an
  i64 binds the free `to_hex(color: Color)` under the seed, so the hex helper
  formats digits by hand (bug `ufcs_to_hex_resolves_color_free_fn_2026-12-03`).
- **Oracles corrected to Chrome**: `location.assign/replace` and
  `history.pushState/replaceState` return `undefined`; `localStorage.x = v`
  makes `length` 1 at once.
- `location.replace` now rewrites the current history entry (it only moved
  `current_url` before).
- **Still red (14)**: image render-key model vs spec, @import parent remainder,
  once-listener retirement, focused-input UTF-8 editing, raw keyboard key —
  `doc/08_tracking/bug/browser_session_image_key_model_vs_spec_2026-12-03.md`.
- Running it: `simple run <spec>` with `SIMPLE_TIMEOUT_SECONDS=7200`; the 900 s
  CPU-spin guard and `simple test`'s 900 s daemon budget both kill the full file
  under load (~80 min at load 140).

## Handoff Notes (2026-12-08 — Production & Web Compatibility Carbon Plan, Review & Policy Gate)

- **Proposal & Carbon Review/Redesign (`BPWC-W0`):**
  - Proposal: `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md` (restores all four `<=` targets in Section 4).
  - Carbon Review & Replan: `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md` (`C1-C7` findings, `BPWC-W0..W8` waves).
  - Carbon Architecture v1 & Detail Design: `doc/04_architecture/simple_browser_production_web_compatibility_carbon_v1.md` and `doc/05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md`.
  - Agent Tasks & Sys-Test Plan: `doc/03_plan/agent_tasks/simple_browser_production_and_web_compatibility_carbon.md`, `doc/03_plan/sys_test/simple_browser_production_web_compatibility_carbon.md`.
- **Shipped Policy & Gate Evaluator:**
  - `config/ui/browser_production_compat_policy_v1.sdn` (`simple.browser-prod-compat-policy/v1`) and `src/app/browser/qual_policy_v1.spl` (fail-closed parser + M0/3a/4/5 evaluators).
  - Unit & System SSpecs: `test/01_unit/app/browser/qual_policy_v1_spec.spl`, `test/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.spl`, manual `doc/06_spec/03_system/app/browser/feature/browser_production_compat_carbon_policy_spec.md`.
- **Guardrails for upcoming `BPWC-W1..W8`:** Keep bulk WARC/PNG artifacts in out-of-repo CAS (`check-tree-size-push.shs`); keep qualification harnesses outside `src/app/cli/main.spl` closure (`<= 1669`); reuse `src/app/browser/service/broker.spl` + `RenderSurfaceLeaseV1` for M0 killed-renderer recovery without breaking `gui_window.spl` JIT isolation; register `simple_browser` (#24) in `config/tools/compute_policy_tools.sdn` in lockstep with `spm_org_app_simd_gpu_policy_acceptance_spec.spl`.

## Handoff Notes (2026-12-08 — Unified GUI Theme + `BPWC-W1..W4` Pure-Simple Core Landed)

- **Unified Browser & GUI Theme (`REQ-BPWC-009`, `REQ-BPWC-010`, Finding `C8`):** `src/app/browser/gui_theme_v1.spl` unifies `fluid_light`, `fluid_dark`, `aetheric_dark`, and `aqua_light` across `main.spl` (`--theme`, `--reduced-motion`), `interactive_shell.spl`, `render_adapter.spl`, `wm_chrome_theme`, `hosted_theme_runtime`, and `browser_engine` CSS Media Queries Level 5 (`prefers-color-scheme`, `prefers-reduced-motion`). Gated by `evaluate_gui_theme_parity_gate_v1` in `qual_policy_v1.spl` and `browser_gui_theme_media_spec.spl`.
- **Tool Registry & `BPWC-W1..W4` Pure-Simple Owners:** Registered `simple_browser` (#24) in `config/tools/compute_policy_tools.sdn` and `config/tools/error_report_tools.sdn` (+ `spm` lockstep specs); landed `src/app/browser/render_surface_lease_v1.spl`, `config/ui/browser_m0_corpus_manifest_v1.sdn` (20 fixtures, 10 markets, 80/20), `src/app/browser_qual/corpus_cas_v1.spl`, `src/app/browser_qual/composited_motion_oracle_v1.spl`, and `src/app/browser_qual/perf_paired_runner_v1.spl` (`0` impact on `src/app/cli/main.spl` closure), verified by `browser_qual_carbon_waves_spec.spl` and `browser_gui_theme_and_carbon_qual_spec.spl`. Live external 1,500-site WARC & multi-OS Chromium sweeps remain scheduled in `BPWC-W2-OPS..W8`.


## Lifecycle events, event-type case, adoption agency (2026-12-19, lane work/browser-load-events-adoption-20261219)

- **Window `load`:** `_maybe_fire_window_load` (`web/browser_session_loading.spl`) runs after `DOMContentLoaded`. It is called once at finalize and again from each image commit made after the load. It waits while any style, script, module, wasm or image request is queued or in flight. It sets `readyState = complete`, then dispatches through the JS engine's `dispatch_host_event_at_target`, so only window listeners run and `event.target` is the document. The `window_load_pending` flag on `BrowserSession` keeps `_sync_from_runtime` from setting `complete` too early. Navigation and Stop clear the flag. Spec: `test/01_unit/lib/common/web/browser_window_load_event_spec.spl`.
- **Event types are case-sensitive.** Nothing lower-cases them any more. `normalize_dom_event_type` only trims the type and drops an `on` prefix. Spec: `browser_event_type_case_spec.spl`.
- **Adoption agency:** `_TreeStack` in `browser_engine/html_tree_builder.spl` holds the list of active formatting elements (`afe_*`) and `adoption_agency` / `reconstruct_afe`. Children attach to their parent only when popped, so the algorithm re-links open entries through `parent_indices`. Spec: `test/01_unit/browser_engine/html5lib_adoption_agency_spec.spl`. **Direct projection (2026-12-20):** `html_tree_builder_direct_projection` (the renderer arena) handles well-nested markup; it records per open element the entry the canonical builder would list (`st_afe`), and at the first token that needs the list it hands its open elements to `_build_from_tokens_at` (resume from that token, completed children as one `#arena-children` placeholder). The canonical run hands back once its list is empty (`adopt_canonical_stack`, completed BeDomNode subtrees in `dom_refs`). `_direct_projection_from_canonical` (full rebuild) is only a safety net. Tag classes are `_tag_flags` bitmasks. Do not port `afe_*` or the adoption agency into the arena. Specs: `html_direct_projection_adoption_agency_spec.spl`, `html_layout_renderer_misnested_formatting_spec.spl`, `html_direct_projection_resume_spec.spl` (oracle: canonical flat projection), `html_direct_projection_misnest_perf_spec.spl` (misnest within 1.3x). Retiring the arena loop is an owner decision: see `doc/08_tracking/bug/html_direct_projection_misnested_fallback_cost_2026-12-20.md`.
- **Fixed (2026-12-20):** `install_document_state` re-keyed listeners through `dom_route_index_by_object_id`, which has no document entry, so document listeners were dropped after a script DOM insert. It now uses `route_for_object_id`. Specs: `browser_dom_content_loaded_spec.spl`, `browser_document_listener_generation_spec.spl`.

## JS History API completion (2026-12-21, lane work/history-api-complete-20261221)

- The page-facing History API lives in the `BROWSER_MATCH_MEDIA_HISTORY_JS` shim (`gc_async_mut/web/browser_session.spl`) plus the session sync in `browser_session_runtime.spl` / `browser_session_loading.spl`. `gpu/browser_engine/script/location_api.spl` is the stateless Simple-script API, not the page path.
- `history.go(delta)`: the shim bounds it by `history.__simple_index`/`history.length` (out of range = no-op) and writes `__simple_traversal_delta`; `go(0)` writes `BROWSER_HISTORY_RELOAD_DELTA` (4096) and the pump calls `reload()` (an `https://` entry reloads over the network). `BrowserSession.history_go(delta)` is the host twin; `go_back`/`go_forward` share `_go_to_history_index`.
- `history.length` / `__simple_index` are published by `_publish_history_length()` after every entry change (push, replace refresh, traversal, load commit).
- `history.state` is a structured-clone copy (shim `cloneState`, cycle-safe, `DataCloneError` for functions) — the copy is what the entry store keeps.
- The host mailbox (`location.__simple_*`) still carries one call per script turn; earlier calls of the same turn go to `history.__simple_ops` and `_apply_queued_history_ops` replays them first. While a load is active every call is queued and `_finalize_load` commits the load entry under its own URL, then replays (no more "pushState during load = redirect").
- Load-time calls yield to a real navigation: `_take_load_history_ops` replays only when `current_url == document_url` (push/replace move both; `location.assign` moves only `current_url`), else drops the queue. `_finalize_stopped_load` replays too.
- Clone limit: `cloneState` copies plain objects, arrays, primitives and Date; Map/Set/RegExp/typed arrays become plain objects.
- Frozen limits (`src/os/hosted/hosted_browser_renderer_worker.spl`): the frame encodes one history proposal per turn (~649-667, `session.history_proposal_action`), so only a turn's last pushState reaches the parent-side history; script-initiated traversal (`back`/`forward`/`go(n)`/`go(0)`) runs in the worker session and sets no proposal ("T" is set only for parent-driven back/forward, ~1239), so the parent history UI does not follow it. Both predate this change.
- Spec: `test/01_unit/lib/common/web/browser_session_history_api_spec.spl`.

## `@media` height and orientation in the cascade (2026-12-21, lane work/css-media-height-orientation-20261221)

- **Evaluator:** `_media_group_applies_vh` in `browser_engine/simple_web_html_layout_renderer_core_css_rules.spl` (shared with `matchMedia`) handles `width`, `min/max-width`, `height`, `min/max-height` and `orientation`. Height and orientation terms are evaluated only when `viewport_h >= 0`; a negative height makes them unknown (the group fails).
- **Plumbing:** `extract_css_vw(html, w, trace, viewport_h = -1)` passes the height to `_media_prelude_applies`, to the `:root` custom-property pass and to the extract cache key (`_CssExtractCacheEntry.viewport_h`). Every render/geometry/hit-test entry that takes `height` now forwards it. Animation reconcile forwards `BrowserSession.viewport_height`, and `animation_end_ms` forwards `req.viewport_h`, so they share the render's cache entry. Reconcile re-runs when the width or `viewport_height` changes (`css_animation_viewport_height`). The retained render session already routes a height change through `viewport_changed` -> `"css"` re-extract.
- Spec: `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_renderer_media_height_orientation_spec.spl`.

## Top-100 corpus and offline replay (2026-12-22, lane work/top100-corpus-replay-20261222)

- **Storage:** captures of third-party sites live outside git in `$SIMPLE_BROWSER_CORPUS_DIR` (default `store_default` of `config/ui/browser_top100_corpus_manifest_v1.sdn`), one `<sha256>/site.warc` + `replay.sdn` per site. Never commit site content.
- **Capture:** `scripts/tool/capture-browser-corpus.shs fetch <id> <url>`, `pack <id>`, `verify`. robots.txt is enforced. Discovery is static; URLs a script builds show up as replay misses and go into `$CORPUS_EXTRA_URLS`.
- **Replay:** `net/replay_corpus.spl` `replay_corpus_open` yields the same `ReplayManifest` that `FetchEngine.new_with_replay` and `browser_session_replay_drain` take; v2 manifest rows are byte spans of the WARC. There is no second fetcher.
- **Run one site:** `simple run src/app/browser_corpus/main.spl <id> <out.png>`. `RENDERED` means a non-uniform frame, not a match with Chrome.
- Spec: `test/01_unit/lib/gc_async_mut/gpu/browser_engine/replay_corpus_spec.spl` (synthetic archive, no store or network).
- Open defects: `doc/08_tracking/bug/browser_top100_first_five_replayed_sites_render_defects_2026-12-22.md`.

## Merging main's browser work into the release (2026-12-30)

- PR #22397 merged main's Waves 1-5 but left out part of Wave 5 (scoped properties, theme classes, `@layer`, `@container`) and broke scripts and transitions. The files loaded, and nine green specs hid it. Run the session, transition and web animation specs after any merge of these files.
- PR #22460 repaired it with two rule readers. `css_sheet_stands_alone` picks one: a large sheet with no `@layer`, `@property` or `@container`, and with variables only on the root element or an id, is read once and kept by `style/kept_sheet.spl`. All other sheets use main's page reader (`Rules.page_cascade`).
- Rules of the page reader depend on the markup, and its filter changes the nodes. Do not keep them under the key of `KeptPageRules`: one page would get the rules of another. So a large sheet that sets a variable on a class is read again for each page; four examples of `kept_sheet_isolation_spec` fail for this reason.
- Create the script runtime only when `_admitted_blocks_have_js` holds. Without it, `text/simple` bodies keep their script text.
- A layout published before hydration binds the elements reaches none of them. Hydration clears the two shim flags so that the layout is published again.
- In the interpreter `2_i32` is not equal to `2`. `_parse_nth` uses casts, or the parsed path matches no `:nth-*` rule.
- Compare fonts exactly in `_sfnt_memo_holds_font`. A sample of bytes gives one font the glyphs of another, and the exact scan of a 17.8 MB font takes about 1 ms.
- Never write `val blob = font.blob`: it copies the whole font. Pinned by `sfnt_glyf_no_whole_font_copy_prevention_spec.spl`.
- Specs that put `{` of a style sheet in a normal string read it as interpolation (`variable background not found`): use `{{` or a raw string. `css_interaction_host_style_spec` and `browser_session_host_style_spec` still fail for this reason.
