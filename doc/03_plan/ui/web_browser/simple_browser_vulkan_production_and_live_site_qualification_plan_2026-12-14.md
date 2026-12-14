# Simple Browser • Vulkan production and live-site qualification

14 December 2026 · Execution plan for `ormastes/simple`, `release/1.0.0` · Proposed targets, no measured pass claims

> **Carbon Replan, Baseline & Shared Architecture Artifacts:**
> - **Carbon Beauty, Hardening & Headless Agent CLI Replan (2026-12-14):** [simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md](simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md)
> - **Phase 3 Bug & Verification TODO Closure Plan (2026-12-14):** [simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md](simple_browser_phase3_bug_and_verification_todo_closure_plan_2026-12-14.md)
> - **8 December 2026 Baseline Plan & Carbon Replan:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](simple_browser_production_and_web_compatibility_plan_2026-12-08.md) · [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
> - **T32 / Caret / Browser Service Design:** [simple_browser_t32_semantic_caret_suite.md](../../../05_design/simple_browser_t32_semantic_caret_suite.md)
> - **Fable Browser Architecture Guide:** [simple_web_browser_fable_guide.md](../../../07_guide/app/simple_web_browser_fable_guide.md)
> - **Executive GUI & Studio Icon Guides:** [gui_guide.md](../../../07_guide/ui/gui_guide.md) · [icon_guide.md](../../../07_guide/ui/icon_guide.md)
> - **Canonical Policy & M0 Corpus SDN:** [browser_production_compat_policy_v1.sdn](../../../../config/ui/browser_production_compat_policy_v1.sdn) · [browser_m0_corpus_manifest_v1.sdn](../../../../config/ui/browser_m0_corpus_manifest_v1.sdn)

**First milestone** — Launch the packaged browser on a physical GPU. Open a real page with external CSS and JavaScript, type Korean into a search control, select a result, navigate back and verify the restored page. Collect the native window, presented frame identity, script effects, event order and timings from that same process. Repeat with a deterministic local twin. This vertical test should run while the UI and engine teams build the remaining features.

**Release scope** — Desktop Simple Browser running Simple Web on Engine2D Vulkan. Chrome is an independent comparison process. Preserve the 8 December plan's Aqua theme, animation sampling, 1,500 unique sites, 30,000 page fixtures and 3,000 journeys. Expand regional sampling from ten markets to fifteen. Publish a separate result per OS, GPU and driver family. Mobile emulation does not qualify a mobile device. Also qualify a first-class **headless LLM agent browser CLI** on the same Pure-Simple `BrowserSession` and `BrowserServiceBroker` stack (Section 9).

## 1. Start from the release branch

Source inspection establishes entry points. It does not establish runtime behavior. Freeze a single commit, self-hosted compiler, package digest, symbols, fonts and driver manifest before taking baselines. Reconcile changes since these file revisions.

| Inspected source and blob prefix | Engineering consequence |
|---|---|
| [Browser guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/app/simple_web_browser_fable_guide.md) `066188de` | Keep B1 shell, B2 Web and B3 renderer responsibilities. Recheck historical input and toolbar issues on the shipped executable before opening duplicate bugs. |
| [main.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/browser/main.spl) `9ad38ae3` and [render_adapter.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/browser/render_adapter.spl) `ab0920d6` | Trace interactive launch separately from CLI summaries and HTML output. Use the existing command and navigation controller. |
| [gui_window.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/browser/gui_window.spl) `ebb32ec0` | Keep native input and presentation here. Keep layout and page paint in the caller. Detect interpreter demotion with a build report and a runtime execution-mode counter. |
| [render_lane.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/browser/render_lane.spl) `253f0183` | The Vulkan function tries GPU paint and supports CPU paint with Vulkan presentation. Both can involve device readback. Check every interactive call site, including scrolling and resizing. A backend label alone cannot prove GPU paint. |

**Target frame path** — OS event → shell or page routing → `BrowserSession` → `browser_engine` task and microtask processing → dirty style/layout → retained DrawIR → Engine2D Vulkan raster and composite → swapchain presentation. Route trusted toolbar actions separately from document input. Bind the presented frame to navigation, document revision, layout epoch, input sequence and GPU submission. Drop stale work after navigation, resize or tab closure. Keep the last valid frame until replacement.

## 2. Parallel delivery and ownership

Start all streams on day one. Assign one writer per shared module. Agree on typed Simple records, versioned SDN output and fixture IDs first. Until integrated, use recorded inputs for development and reserve acceptance for the running product. Estimates assume eight concurrent owners and available hosts. Reforecast after the pilot.

| Stream | First merge, days 1–5 | Next implementation | Proof required |
|---|---|---|---|
| A • B1 shell and design | Capture current UI and inventory shared Aqua tokens and icons | Complete tab strip, toolbar, address suggestions, history, bookmarks, downloads, errors, settings and recovery | Native screenshots, keyboard and screen reader journeys |
| B • B2 CSS and layout | Reduce first five page mismatches to fixtures | Cascade, intrinsic sizing, flex/grid, fonts, overflow, stacking, responsive layout and incremental invalidation | WPT, geometry, pixels and hit tests |
| C • B2 JS runtime | Trace script discovery, evaluation, exceptions and jobs | Modules, async semantics, built-ins, workers and measured hot paths | Test262, workload checksums and JS timings |
| D • B1/B2 input and DOM | Trace a native pointer click, keyboard shortcut and IME commit | Event propagation, focus, editing, pointer capture, scrolling and lifecycle | Event logs plus visible postconditions |
| E • B3 graphics | Separate paint, upload, readback and present counters | Retained GPU resources, dirty tiles, direct present, recovery | Physical GPU traces, image parity and pacing |
| F • loading and storage | Log critical document, CSS, font and module outcomes | Redirects, caching, streaming, cookies, storage, service workers and cancellation | Cold, warm, offline and history journeys |
| G • harness and country labs | Package launcher, paired Chrome run and rank importer | Sharding, evidence viewer, replay, live scheduling and failure reduction | Deliberately broken controls fail correctly |
| H • release and reliability | Clean-install smoke, crash capture and platform matrix | Accessibility review, isolation, update, soak, rollback and triage | Independently reproduced release report |

**Integration order** — G and E define frame evidence with D. B and C agree on synchronous style reads and mutation boundaries with D. F supplies the same resource graph to B and C. A consumes D's input routing and E's scene interface. H owns the release decision. Merge small changes behind independently reversible switches. Every day integrate a package, rerun affected journeys, publish the ten largest distinct failure groups and allocate the next fixes. Reserve one owner per stream for regressions during expansion.

## 3. Aqua GUI and icon acceptance

Design for a quiet workspace with a clearly identifiable active tab, stable address field, consistent alignment and a visually distinct trusted toolbar. Use shared Simple GUI primitives. Web content retains author styling. Keep the browser origin visible during permissions and fullscreen transitions.

* Start with a 4-unit spacing grid, 36-unit tabs, 44-unit toolbar, 20-unit glyphs in 36-unit desktop targets, and 44-unit touch targets. Tune after actual captures. Collapse secondary actions into an overflow menu before truncating the origin. Support narrow windows, pinned tabs, 50 tabs and long titles.
* Commission an original scalable app mark and a common vector family for back, forward, reload/stop, home, new/close tab, site information, bookmark, history, downloads, menu, profile, zoom, find, audio, warning and restore. Share path assets with Simple GUI. Hand-tune the 16, 20, 24 and 32 pixel variants. Export platform app icons through 512 pixels plus high-density variants. Keep favicons separate from trusted indicators.
* Specify idle, hover, pressed, selected, disabled, keyboard focus, busy and error states. Check light, dark, high contrast, reduced transparency and reduced motion. Aim for 4.5:1 normal text and 3:1 essential graphics contrast. Require accessible names, visible focus, logical traversal and no color-only state.
* Review contact sheets at 100/125/150/200% scaling on Windows, Linux and macOS. Include Korean composition, Arabic mixed direction, Japanese fonts, long German labels and missing favicons. Mirror directional navigation where appropriate. Verify clickable bounds match the painted control.
* Capture new tab, populated tab, typing, suggestions, menu, permission prompt, download, certificate error, find, restored session and a dense live page. Approve the shell against Simple design references. Compare the content viewport separately with Chrome. Require design and accessibility sign-off before updating goldens.

## 4. Engine work in priority order

### CSS, rendering and motion

1. Trace decoding, parser pauses, stylesheet arrival, imports, media queries, specificity, cascade layers, inheritance, variables and computed values. Check layout both before and after web fonts arrive. Exercise inline SVG, pseudo-elements, generated content, replaced elements and form controls.
2. Fix containing blocks, bidi shaping, wrapping, min/max content, grid tracks, flex shrinking, sticky/fixed positioning, transforms, z-order, clips and nested scroll offsets. Compare key boxes and hit targets before tuning screenshot tolerances.
3. Add invalidation counters for dirty nodes, selectors, layout roots, display items, damaged tiles and bytes uploaded. Reuse unchanged subtrees. Batch writes until an observable read requires a flush. Differentially compare incremental output with full recomputation after each mutation.
4. Capture motion at trigger, active start, 25/50/75%, just before end and settled state on the same reference timeline. Sample two cycles of repeating motion and test reversal, cancellation, background resume and reduced motion. For asynchronous image/video layers compare layer-local clocks and final composition separately. Report unsynchronized regions as inconclusive with area recorded. Never conceal a wrong overlay or hit target with a mask.

### JavaScript, loading and event correctness

* Record parser-blocking, defer, async, module dependency, dynamic import and hydration milestones. Trace script URL or fixture ID, MIME, fetch result, compile, evaluation, promise resolution, exceptions and resulting DOM changes. Exercise redirects, CSP, CORS, integrity, cache revalidation and service worker updates under controlled fixtures.
* Test closures, prototypes, classes, iterators, descriptors, typed arrays, RegExp, Intl, JSON, promises, fetch, streams, timers and workers. Separate ECMAScript failures from Web IDL bindings and event-loop bugs. Maintain a separate SimpleScript suite. Ordinary sites must run their own JavaScript.
* Route native input through the frontmost painted hit region with correct zoom, transform and scroll. Inspect composed paths, shadow DOM retargeting, capture/target/bubble, once/passive, cancellation, default actions, focus, selection, pointer capture, drag, wheel and keyboard activation. Verify tab switching during pending work and IME composition with modifiers.
* Use fixture-specific expected order for tasks, microtask checkpoints, MutationObserver, animation frames and paint. For asynchronous network races check required ordering constraints instead of comparing unrelated timestamps. Cover double navigation, history restoration, aborted loads, iframe focus and detached listeners.
* Profile parse/compile, execution, DOM crossings, allocation and GC independently. First optimize measured hotspots such as property lookup, array operations, string conversion, selector calls and wrapper churn. Test guarded inline caches with shape invalidation and deoptimization. Keep an interpreter comparison for semantic parity. Require identical results before counting a speedup.

### Vulkan delivery

| Classification | Required evidence | Counts toward GPU release |
|---|---|---|
| Software | CPU frame or fallback reason | No |
| CPU paint + Vulkan present | Full page pixel upload and Vulkan submission | No |
| GPU paint + diagnostic readback | DrawIR commands, GPU work and device pixels | Correctness only |
| GPU paint + direct present | Hardware device, scene work or retained surface reuse, frame-to-present correlation, no routine full-frame readback | Yes |

Instrument existing paths before changing them. Record GPU identity, device type, driver, surface, present result, draw counts, fallback area by operation, bytes copied and timestamps. Exclude software Vulkan devices from hardware results. Validate that GPU commands actually contribute to the visible document. A GPU toolbar over a CPU page fails this test.

Move normal browsing to retained GPU textures, glyph atlases, batched clips, asynchronous image upload and bounded frames in flight. Keep readback available on sampled diagnostic runs. At 3840 × 2160 RGBA8, one complete copy is 31.6 MiB, or about 1.85 GiB/s at 60 Hz per direction. Measure actual transfers. Compare against CPU output on the same document. Test swapchain resize, minimize, DPI change, device loss, memory pressure and restoration without losing edits. Publish native Vulkan and MoltenVK separately.

## 5. Global and country site program

**Two selection rules** — Run the global top 100 and the top 100 inside each of 15 countries. For a literal top-15 ranking, select countries by latest comparable internet-user count from one dated dataset, record year and ties, and freeze the ordered list. Derive counts from same-year population × internet-use percentage if necessary. Exclude aggregates and disclose missing data. Separately retain the following proposed language coverage panel, extending the earlier ten. Run any panel countries outside the ranked fifteen as extra coverage. This panel makes no claim about numerical rank.

| Panel | Local checks |
|---|---|
| KR ko-KR · JP ja-JP · TW zh-Hant-TW | Hangul composition and search, kana conversion and ruby, Traditional Chinese fonts |
| IN hi-IN/en-IN · TH th-TH · SA ar-SA | Indic shaping, Thai wrapping, RTL navigation and mixed numbers |
| DE de-DE · FR fr-FR · BR pt-BR · US en-US | Long labels, spacing and accents, localized prices, complex applications |
| Added CN zh-Hans-CN · ID id-ID · MX es-MX · GB en-GB · TR tr-TR | Simplified Chinese input, constrained networks, Spanish forms, date formats, Turkish case mapping |

**Build the manifest**

1. Prefer a licensed website-visit ranking with full country and global coverage for the same month. Verify depth and redistribution rights. Use [Similarweb](https://www.similarweb.com/top-websites/) where available. Keep [Cloudflare Radar](https://developers.cloudflare.com/radar/investigate/domain-ranking-datasets/) ordered top domains as a separate DNS-based signal. Do not silently substitute DNS ranks for visited websites or fabricate ranks 51–100. Mark incomplete lists explicitly.
2. Persist source, period, region, rank, original domain, canonical origin, redirect, registrable domain, page language, locale, timezone, test region, runner identity and journey revision. Keep all **1,600 core slots** even if the same service appears 15 times. Report distinct domains and regional editions separately. Keep inaccessible, non-page, restricted or unavailable entries in the ledger. Add supplementary sites without overwriting them.
3. Assign an actual in-country host where available. Verify region with runner inventory. A locale-only emulation gets a separate label. Use clean signed-out profiles, ordinary public navigation, conservative per-origin limits and permitted fixtures. Respect site restrictions. Stop at challenges, login, payments, publishing or private data. Use owned test environments for state-changing flows.
4. Add independent local services and framework-heavy sites until there are 1,500 distinct browsable sites. Target 20 distinct pages on average and two meaningful journeys per site. Keep 10% of supplementary sites held out from tuning. Record templates separately from viewport repeats. Freeze a monthly snapshot and preserve the preceding one for regression comparison.

Country data references — [World Bank internet use](https://data.worldbank.org/indicator/IT.NET.USER.ZS) and [population](https://data.worldbank.org/indicator/SP.POP.TOTL). Use one common reference year and deterministic country-code tie breaking.

### CSS, JavaScript and repository checks

Treat repositories, documentation pages, runtime demos and raw assets as different tests. Candidates below require verification when the manifest is frozen. Pin versions and expected outputs on an owned fixture origin. Check both live and local results.

| Family | Public journey | Controlled proof |
|---|---|---|
| GitHub, GitLab, npm | Open public project, expand directory or versions, read a source file, follow history and go back | Syntax highlighting, long scrolling, client routing, deep links and restored positions |
| Bootstrap, Tailwind CSS, MDN | Navigate component docs, resize, expand a disclosure and use keyboard navigation | Verify CSS cascade, breakpoints, focus trap, theme changes and computed geometry |
| cdnjs, jsDelivr, unpkg | Browse public package/version listings and open a CSS or JS asset | Load pinned CSS, classic script, module and font into a fixture. Assert applied style, export value and DOM update. Check invalid MIME and integrity controls. |
| React, Vue, Svelte, Angular, Lit | Open official examples or public demos and exercise the interactive control | Hydrate, type, filter 1,000 rows, update a counter, navigate and restore state. Confirm each action changes visible output exactly once. |
| CodePen, StackBlitz, CodeSandbox | Open permitted public examples and inspect preview readiness | Test iframe messaging, worker startup and preview rendering on owned equivalents. Record unsupported dependencies explicitly. |

## 6. Actual launch and evidence protocol

Use a Simple/SHS runner with SSpec assertions and SDN manifests. These are proposed jobs. Discover supported arguments from the packaged browser help. Start with the existing `bin/simple browser` entry and its documented open path. Never treat a CLI render, a downloaded response or an external browser screenshot as a successful Simple window.

1. Install into a fresh profile, launch the exact package and record executable digest, PID, native window ID, viewport, scale, fonts, backend and first presented frame. Detect background crashes and blank frames. Capture outside the page process as well as inside the renderer.
2. Run pinned stable Chrome independently on the same host settings, locale, viewport and network class. Alternate order for timed pairs. Save initial image, critical requests, accessibility landmarks, key DOM boxes and computed styles. Use semantic readiness plus bounded visual stability, with a per-journey timeout. Persistent connections need no idle wait.
3. Drive native pointer, keyboard, wheel and IME input. Inspection may read state but must never invoke the action under test. Check visible target, resulting URL/history, focus, DOM mutation, content and presented pixels. Require a meaningful action for each site. For static pages use link navigation and back, with script applicability declared in advance.
4. Repeat warm and after reload. Exercise resize and history. Record failures by stage. Reproduce once with a clean profile and once against a permitted replay or reduced fixture. Preserve the first outcome. A replay pass cannot replace a live failure.
5. Verify the harness with a blank frame, missing stylesheet, skipped script, swallowed click, duplicate handler, stale frame, CPU upload, fabricated readiness and renderer crash. Each must fail its assigned assertion.

**Pilot SSpec scenario** — Given a visible search fixture with deferred JS, external CSS, an input and suggestions, focus it by pointer, compose `한국어`, commit and press Enter after composition. Require exactly one committed string and one submission, the correct query, a rendered results heading, working back navigation and restored text. Repeat on an eligible public search site with site-specific expected behavior. Verify the native candidate window manually on each OS.

**Evidence record** — One immutable row per build, slot, journey, attempt and engine. Include stage outcomes, timestamps, paint mode, frame ID, critical resource outcomes, event trace, script exception fingerprint, screenshot and diff paths, reference status, issue ID and owner. Strip cookies, tokens, private text and sensitive URL parameters. Store captures only where permitted. Keep performance runs free of continuous capture.

**Verdicts** — `PASS`, `PRODUCT_FAIL`, `CRASH`, `HANG`, `EXTERNAL_BLOCK`, `REFERENCE_FAIL`, `LAB_ERROR`, `UNTESTED`. An obstacle unique to Simple goes to product triage. Confirm external causes independently. Report attempted/all slots, passed/all slots, passed/evaluable, blocked counts and distinct-site results. Evaluable includes passes, product failures, crashes and hangs. Show every country separately, plus equal-country mean and worst country. Never average away missing regions.

## 7. Performance and correctness gates

All thresholds below are proposed release budgets. Collect baseline distributions before committing dates. Publish numerator, denominator and confidence intervals. Compare identical successful work. Count incomplete benchmarks as failures to qualify.

| Metric | Proposed threshold |
|---|---|
| Public journeys | Attempt every core slot, at least 95 evaluable per 100 in every list. Global 98% of evaluable passes, each country 95%. Require all designated critical journeys to pass. |
| Critical rendering | No blank page, obscured primary control, unreadable text or incorrect click target. Key layout geometry within `<= 1` CSS pixel box difference and `<= 0.5%` differing stable pixels above a calibrated color tolerance. Review every exception. For deterministic fixtures start with 80% of Chrome. Target parity after qualification. |
| Loading and input | Paired replay p75 LCP `<= 1.25×` Chrome and `<= 2.5 s`, interaction latency p75 `<= 200 ms`, CLS p75 `<= 0.1`. Report lab proxies separately when standard metrics are unavailable. |
| GPU pacing | On fixed sustained 60 Hz scrolling scenes, `>= 99%` of frames meet their refresh deadline. Report 120 Hz separately. No routine full-frame readbacks. No unexplained CPU fallback in hardware qualification. |
| Functional suites | All pinned release-critical SSpecs, WPT and Test262 cases pass. No new failures in wider suites. Report unsupported, skipped and timed-out counts by feature. |
| JS and application speed | Matched JS workload p95 time `<= 1.5×` Chrome, no critical workload `> 2×`. Speedometer 3.1 score tracked against Chrome on identical hardware (`>= 80%` initial deterministic baseline, targeting parity after qualification). |
| Cost and stability | Track startup, peak and steady memory, GPU allocations, CPU time and package size. Investigate `> 5%` regression against the pinned previous release. No unresolved P0/P1, crash, hang or unbounded growth in a 24-hour mixed-tab soak. |

Run [WPT](https://web-platform-tests.org/) reftests and testharness suites for CSS, DOM, input, HTML and Fetch, [Test262](https://github.com/tc39/test262) for ECMAScript, [Speedometer](https://browserbench.org/Speedometer3.1/) for interactions, and pinned [JetStream and MotionMark](https://browserbench.org/) for complementary workloads. Use official scoring rules. For custom workloads use five warmups, 30 measured warm repetitions and at least ten fresh starts. Expand borderline samples before making a decision. Track p50/p95, variance, GC pauses and input-to-present traces. Run benchmarks on dedicated idle hosts, never concurrently with throughput jobs.

## 8. Schedule, fixes and release

| Milestone | Earliest planning window | Exit proof |
|---|---|---|
| M0 | Week 1 | Clean package, instrumented real window, deterministic and public vertical journey, all negative controls working |
| M1 | Weeks 2–3 | Global top 10 plus five slots per ranked country, 85 slot observations. Extend to 50 distinct sites × 10 pages, 100 journeys and repository pilot. Resolve three most widespread failure causes. |
| M2 | Weeks 4–6 | Global 100 plus 20 per ranked country, 400 observations. 300 distinct sites, 6,000 pages and 600 journeys. Native captures on three desktop OS families. |
| M3 | Weeks 7–10 or later | All 1,600 core slots plus extra panel regions, 1,500 distinct sites, 30,000 fixtures and 3,000 journeys. Complete release gates, review holdout and publish exceptions. |
| M4 | After gates pass | Staged rollout, monitored recovery, weekly replay and fresh monthly rankings. Roll back on a critical regression. |

The windows schedule evidence collection. Missing engine capabilities, regional hosts or ranking access can extend them. Qualify Linux x86-64 and ARM64, Windows x86-64 and macOS ARM64 separately, including representative NVIDIA, AMD, Intel and Apple devices where applicable. Start with one available physical host. Add each platform to the support list only after its own gates pass.

**Parallel capacity** — Shard by region and origin, then by journey. Serialize a given origin per region, enforce a shared origin budget, isolate profiles and cap workers by measured RAM and GPU memory. For 1,600 slots × two engines × two cache states there are 6,400 visits before retries per platform. At an assumed 45 seconds each that is 80 worker-hours, or five ideal hours on 16 workers. Rate limits, geography, setup and failures increase elapsed time. Reserve live regional jobs for nightly samples and weekly full sweeps. Run changed fixtures and a small local smoke set on every PR.

**Fix loop** — Group by earliest divergence, such as missing resource → script dependency → mutation → layout → hit test → present. Link affected country slots to one root issue and a minimal failing SSpec. Prioritize crashes, data loss and incorrect origin display first, then blocked primary actions by affected site count and country impact. Fix the shared engine path. Rerun fixture, affected sites, neighboring cases, performance and full regression. Store linked commit, build, host and before/after evidence in the bug DB. Keep implementation complete and verification pending distinct. Reopen on recurrence. Never close a cross-platform defect from one passing host alone without documenting remaining platform coverage.

**Release packet** — Signed package and rollback rehearsal, security and privacy review, platform support matrix, Aqua contact sheets and icon review, per-country ledger, repository journeys, animation diffs, benchmark distributions, GPU provenance, crash/soak report and unresolved issue list. Publish what passed, what failed and what could not be tested.

## 9. Headless LLM agent browser CLI and Caret semantic qualification

Alongside interactive desktop Vulkan GUI qualification, Simple Browser MUST ship and qualify a first-class **headless LLM agent browser CLI** so Caret, Codex, Claude, Gemini, external MCP clients, and CI scripts can inspect, navigate, fill forms, assert DOM/navigation state, and optionally render offscreen frames without spawning Electron, Playwright, Node.js, or an OS window.

1. **Single shared Pure-Simple engine & broker**: Route all headless agent CLI traffic through the same `BrowserSession` (`src/lib/gc_async_mut/web/`) + `BrowserServiceBroker` (`src/app/browser/service/`) + `common.ui.access` (`UiAccessSnapshot` / `WinTextSnapshot`) contract specified in [simple_browser_t32_semantic_caret_suite.md](../../../05_design/simple_browser_t32_semantic_caret_suite.md). Unify `bin/simple browser` (`src/app/cli/browser.spl`) and standalone `simple_browser` (`src/app/browser/main.spl`, distributable via `simple pkg tools install browser` / `spm install browser`) while keeping `0` growth to `src/app/cli/main.spl` closure (`<= 1669`).
2. **Four headless agent execution modes**:
   - **One-shot inspection (`--page <url>`)**: Run `tabs`, `tab show`, `find`, `node describe` with `--depth`, `--max-nodes`, `--role`, `--name`, `--frame`, `--state`, and `--format=sdn|json|compact` (SDN default; JSON for explicit external LLM/tool interop).
   - **Multi-step batch script (`run-steps <journey.sdn|--steps-stdin>`)**: Execute deterministic sequences (`open`, `find`, `act` for `click|type|set_value|press|submit|scroll`, `back`, `forward`, `reload`, `wait`, `assert`) inside one live in-process `BrowserSession`, returning typed per-step SDN receipts (`frame_generation`, `observed_revision`, `layout_epoch`, URL, focus, and visible text delta).
   - **Persistent local session daemon (`session start|status|close` + socket client)**: Bind an OS-authenticated per-user endpoint (`0700` POSIX socket or restrictive-ACL Windows named pipe via `ipc_auth.spl`), enforce scoped `["observe", "act", "navigate"]` grants, `request_id` deduplication, and CAS generation/revision checks, and support `attach-window` / `Continue in Caret` / `Show in Browser` workspace handoff without losing live forms or JS heap.
   - **Optional headless offscreen visual/layout proof (`--headless-render=cpu|vulkan --capture=<out.png> --tile-sig`)**: Capture layout boxes or offscreen PNGs when geometry/canvas inspection is explicitly requested, always stamped `presentation_mode: "headless_offscreen"` so an offscreen capture is never miscounted as a physical native OS swapchain present.
3. **Agent safety, prompt-injection & honesty invariants**:
   - Filter password inputs, `sensitive=true` fields, cookies, auth tokens, and restricted frames before serialization, diffing, or MCP/CLI output.
   - Wrap extracted DOM text and accessible names in explicit `trust_domain: "untrusted_page_content"` fields so downstream LLM callers can separate browser status from page text.
   - Stop immediately and emit `EXTERNAL_BLOCK` on CAPTCHAs, Turnstile, proof-of-work challenges, login walls, or payment gates — never automate challenge bypasses.
