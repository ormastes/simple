# Simple Browser — Phase 3 bug and verification TODO closure plan

**Branch:** `ormastes/simple/release/1.0.0`  
**Audit baseline:** [ea91105e8c775dd909b4145a092ae4eb544c715d](https://github.com/ormastes/simple/commit/ea91105e8c775dd909b4145a092ae4eb544c715d), 2026-12-14 13:34 KST  
**Scope:** Browser, Simple Web, browser-facing JS/WASM runtime, DOM/BOM, HTML/CSS layout/paint, Engine2D/Vulkan, browser integration with GUI/WM and associated verification infrastructure.  
**Goal:** Resolve browser bugs and close verification-related TODOs using the **admitted self-hosted Phase 3 compiler**. Do not wait for the full Phase 4 CLI unless the original acceptance criterion genuinely requires the final release artifact or difficult performance/memory/storage qualification.  
**Status:** Actionable plan and audited candidate inventory; no tests have been executed or DB statuses modified.

> **Companion Browser Qualification & UI Execution Plans (`release/1.0.0`):**
> - **Vulkan Production & Live-Site Qualification (2026-12-14):** [simple_browser_vulkan_production_and_live_site_qualification_plan_2026-12-14.md](simple_browser_vulkan_production_and_live_site_qualification_plan_2026-12-14.md)
> - **Carbon Beauty, Hardening & Headless Agent CLI Replan (2026-12-14):** [simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md](simple_browser_vulkan_beauty_hardening_agent_cli_carbon_replan_2026-12-14.md)
> - **8 December 2026 Baseline Plan & Carbon Replan:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](simple_browser_production_and_web_compatibility_plan_2026-12-08.md) · [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)

## 1. Browser-only backlog

The earlier multi-tool audit detected 33 directly associated nonterminal browser bugs and 34 associated TODOs. A second pass through linked TODO issue IDs and adjacent Web/WASM/rendering areas adds 8 browser-related nonterminal bug IDs and 13 review-candidate TODOs.

### 1.1 Bug priority summary

| Priority | Direct open | Additional linked open | Fix verification pending | Total candidate |
|---|---:|---:|---:|---:|
| P0 | 0 | 0 | 0 | 0 |
| P1 | 0 | 0 | 4 | 4 |
| P2 | 0 | 1 | 9 | 10 |
| P3 | 8 | 7 | 12 | 27 |
| **Total** | **8** | **8** | **25** | **41** |

All 16 unresolved bug rows are recorded as `open`, even when their descriptions mention a blocker. No bug row in this candidate set is currently recorded as `blocked`. Verify actual blocker and owner during triage. The two shared infrastructure bug records referenced by TODO 1260 and 1277 are listed separately as dependencies, not charged to the browser-only root-owner backlog.

### 1.2 TODO summary

| Queue | Count |
|---|---:|
| Direct browser association | 34 |
| Additional adjacent Web/WASM/rendering review candidates | 13 |
| **Unique screening candidates** | **47** |

Of the original 34: 20 open and 14 blocked; 9 classified verification, 12 implementation, 8 documentation, 5 performance. Additional candidates are screened in the appendix, including existing bug repair, verification, genuinely shared infrastructure and separate difficult optimization. The 47 is not a claim that all items are browser-owned or verification-only.

### 1.3 Scope decision

- Include unresolved browser defects, pending fixes and their original regression/qualification cases.
- Include verification TODOs and bug-linked repair work, even when misclassified as documentation/implementation/performance.
- Include old promised behavior necessary to resolve a bug: CSS/DOM correctness, actual script and event output, Vulkan route, typography, layout/paint evidence.
- Exclude unrelated new features, GUI redesign, top-country mass site qualification and deep optimization except where they are the original acceptance criterion for a tracked bug. Carry such residuals to the applicable production plan without claiming them complete.
- Preserve exact IDs and cross-links. A shared compiler, runtime, GUI, GPU, test-runner or infrastructure defect gets one root owner and a browser integration receipt if required.

## 2. Phase 3 build and qualification gate

Start from latest `release/1.0.0` and refresh the pinned audit. Coordinate with TODO 1235 (grouped Phase 3 compiler/native reproduction build). Use its admitted, source-matched P3 producer or a newer equivalent; verify native execution, native hello/exit/stdout, compatible runtime/link inputs, target and backend. Pin source SHA, P3 artifact digest, runtime/link artifacts, build options, target architecture/OS, features and renderer selection. Do not use the Rust seed as product acceptance or mislabel hand-linked artifacts.

Build the existing production browser entrypoint and focused native test harnesses with P3, using the same Simple Web, layout, script execution and Engine2D implementations. Inspect the current repository build and command help; do not invent flags. Compile separate affected module closures rather than waiting for the monolithic P4 CLI. Qualify the test runner used for evidence: exact test counts, nonzero execution, correct fail/skip/timeout/not-run distinctions and selected execution mode.

Required smoke:

1. Standalone browser executable: start, open a controlled local HTML page, paint a frame, perform scripted navigation/input, close cleanly. Retain actual outputs and state.
2. Production CPU/software path: prove selected renderer and measured output, including intentional negative controls.
3. Production Vulkan path: use a supported physical GPU/driver and matching binary features; prove actual device execution and visible pixels. Reject a fallback frame as GPU acceptance. GPU unavailability is an environment block, not a failed implementation or pass.
4. Script execution: run fixtures with side effects, expected DOM state and emitted events, including positive/negative cases. Confirm interpreter/JIT/WASM mode for tests specifying it.
5. Evidence: record case counts, source/artifact digests, route, fixture, viewport/device scale, font identities, reference/browser version, time and memory where required; retain pixel/Draw IR/trace records.

If P3 producer is not admitted, triage, repair source and prepare regressions while the bootstrap owner completes it. No verification receipt is accepted without meeting its exact source/route criteria. A P3 tool-specific executable is sufficient when it exercises the required production behavior; it does not certify final P4 umbrella CLI packaging.

## 3. Parallel work packages

Run independent lanes concurrently on isolated worktrees with bounded CPU/RAM/GPU/IO admission. One owner per bug and each shared root component; recombine after fixes. Prefer existing reusable SSpec and production boundary adapters rather than duplicate browser implementations.

| Lane | Focus | First tasks | Closure gate |
|---|---|---|---|
| B0 | P3 admission, executable and runner | Source-matched standalone browser build; software and GPU smoke | Artifact and route witness; test runner negative controls |
| B1 | Vulkan / Engine2D / device layout | Vulkan producer, bounded device layout, render capture | Actual Vulkan device + pixel evidence; no software fallback |
| B2 | CSS/layout/paint | z-index, containment, insets, transforms, sizes, paint ordering, LayoutBox and vertical advance | Native rendered regression versus matching reference; 90% coverage criterion retained |
| B3 | Font/text/forms/WM materials | Noto SC raster, Devanagari hinting, large glyphs and button layout, blur, CSS variables | Nonblank glyphs, script-specific geometry and genuine compositing output |
| B4 | Page JS, DOM/BOM and events | Parser gaps, DOM globals/readback, JS libraries, UI effects, event/animation captures | Real script execution, state changes and frame/event sequence |
| B5 | Browser-facing WASM and shared execution | WebGPU/JS/WASM fixture; shared WASM memory and i64 exchange review; P1 compiler boundary regression | Correct results on specified native/interpreter/JIT route; original performance thresholds preserved |
| B6 | Corpus, coverage and evidence assurance | HTML/CSS fixture render credit, 4K comparer, request-port evidence, site corpus | Actual rendered credit/trace authenticity, positive and negative controls |
| B7 | Tracking/receipt QA | Merge bug shards, TODO reconciliation, reviewed routes, PR/commit links | Only eligible evidenced closure; remaining scope explicit |

Native/target-specific dependent issues remain with the relevant runtime/compiler/GUI owner, coordinated by the browser lane. The browser agent does not claim their global issue closed on a single consumer pass.

## 4. Detailed implementation and verification tasks

### 4.1 Vulkan and GPU rendering

- Resolve `browser_has_no_vulkan_render_lane_2026-08-15` via TODO 1308: use required dependency and production Engine2D GPU paint route; verify hardware execution and image evidence. Test backend selection and correct explicit unsupported behavior.
- Resolve bounded GPU layout device slices (TODO 1343) with actual device-run receipt and complex-script geometry. Use existing WPT layout parity corpus if it is the recorded acceptance. Replace a historic Stage 4 route with an equivalent P3-native carrier only after reviewed acceptance update; retain final P4 independent product test.
- Review RenderDoc capture TODO 505 and associated bug. Use supported controlled test fixture and existing capture tools; record actual Simple-side capture and matching reference environment, not just a successful wrapper.
- Separate physical GPU/target prerequisite from source repair. Shared QEMU/container GPU showcase and physical-Vulkan corpus TODOs 198, 416, 417 are environmental dependencies only if required by browser acceptance.
- Verify Linux native renderer isolation using production installed artifact and its existing defensive acceptance tests. Do not treat a source-only check as proof of installed renderer behavior.

### 4.2 Layout, paint, typography, form controls and WM

- Reproduce known HTML/CSS mistakes on original fixtures: containment, negative z-index, transform + inline inset merge, transform origin, relative percentage insets, em unit conversion, button overflow/measurement/baseline, lead-space snapping.
- Verify supported viewport/device-scale combinations, exact layout rectangles and paint oracle where applicable; differential comparison with reference engine uses recorded reference version, fonts and scale. If a retained Chrome reference version is no longer available, owner must approve compatible replacement, retaining the original expectation.
- Repair typography correctness: Noto Sans SC variable-weight nonblank glyph rasterization, Devanagari script-specific baseline, large glyph/font cap and fallback paint. Test multiple sizes/weights/scales and distinguish raster vs atlas upload vs compositing. Retain exact source/fixture and screenshot/Draw IR evidence.
- Verify WM backdrop-filter blur and CSS variable/material behavior through actual producer and compositor; if the root target is guest or freestanding, run corresponding supported environment. Do not close the guest-specific defect from host screenshot alone.
- Investigate layout vertical advance (~12% in its recorded report) via measured geometry and exact test fixtures; map LayoutBox owners and required conversions without unrequested type refactor.
- Coverage: TODO 1395 requires original 90% renderer line-coverage target (reported baseline 40%). Add behavioral assertions for uncovered branches. Do not lower threshold, skip cases, or replace render verification with syntax-only proofs.

### 4.3 JS engine, DOM/BOM, event and animation correctness

- Verify pending JS ES2015 parser and DOM/BOM globals fixes; run named original SSpecs and actual page effects. Fix only remaining recorded behavioral defects; additional new capabilities need separate scope.
- TODO 706–710: test existing utility/date/template/UI/chart-library fixtures (lodash, immer, moment/dayjs, Mustache/Handlebars/marked, React/Preact/jQuery/Vue, Chart.js). Retain executed case counts and original outputs; only graduate `in_development` specs when original conditions pass. Existing green smoke does not prove untested rendering.
- TODO 715: script-visible computed style and geometry must reflect real layout changes (bounding rect, offsets, reflow); fix where necessary for recorded effect/event defects.
- TODO 713 and 803: use known GUI effect/event cases for hover/focus, CSS transitions and keyframes, scroll, pointer/drag, class changes, CSS variables, sticky/flex/grid layout, rAF. Record controlled input sequence and actual event delivery. For animations, compare start, middle and end or phase-aligned periodic frames; reject zero-pixel or missing capture as pass.
- TODO 712, 717, 718: review Map/Set iterator, JS/WASM shared-memory and i64/BigInt boundary issues. Verify existing promised semantics via original fixtures. Separate any unimplemented language capability beyond reported defect; do not absorb full new-feature roadmap.
- TODO 572, 581, 583–588: distinguish already-landed shared script execution/correctness verification, required bug-linked repair and broad architectural replacement. Qualify actual existing behavior with P3; defer unrelated native-tier redesign/deletion until its own feature plan is accepted.

### 4.4 Regressions and performance evidence

- TODO 1309: WebGPU/JS/WASM original system spec, all 127 cases executed successfully per TODO and original time bound measured on warm native carrier. Never report success from skip or no execution.
- TODO 1396: preserve famous-site corpus fixture/coverage, identify per-site/phase cause of reported ~86s runtime, remeasure against the original warning/threshold. Fix focused regressions; deep overall browser speed optimization is outside this campaign.
- TODO 504/506/507/870: re-run focused native renderer paths, actual 4K comparer and RenderDoc evidence on eligible P3 artifacts. The linked pixel-differ bug for TODO 506 was recorded closed; verify whether the TODO has its own outstanding acceptance rather than auto-closing. On unsupported/non-Linux targets require real target environment, not host-only evidence.
- For 4K/8K final-artifact resource or throughput optimization, retain original numbers and clear unresolved budget. Do not count a partially rendered frame, different resolution or a software fallback as the native performance acceptance. TODO 1433/1436 need original lane and owner-defined target; if the criterion is inherently P4, retain that exact requirement.
- TODO 1340: validate per-feature Draw IR rendering credit; syntax-only fixtures receive no rendering credit. Exercise positive and negative traceability examples. TODO 1435: bind web request/port evidence to actual observed run; mismatched/stale records must be rejected by tests. 
- TODO 1277: scope shared check-script vacuity census to browser portion; verify size cap and affected probe/example on appropriate binary route if required. The broader shared bug stays with its own owner.
- Large production-scale site compatibility, 15-country top-site testing, general visual redesign, full engine redesign and difficult memory/storage optimizations are not new requirements here. Refer separate browser production plan for those.

## 5. How to close the bug and TODO DB

Refresh snapshot first. Use the repository's canonical merged bug DB (legacy tables plus per-bug shards) and TODO DB. Keep existing tracking v2 schema. Example read-only checks:

```sh
sh scripts/check/bug-db-shard.shs count
sh scripts/check/bug-db-shard.shs merged > /tmp/browser-p3-merged-bugs.sdn
sh scripts/check/check-open-bug-todos.shs
```

Inspect current scripts and tool help before writes. Claim exact IDs with existing workflow; one owner/writer per root item. Join bug IDs to TODO `issue` links, review current commits/PRs, and reconcile stale statuses. Use source/owner/route/acceptance side tables, actual receipts and canonical tracking writer; never patch shards or sealed TODO database by hand to bypass locks. Final branch must contain fix and evidence/closure PRs.

Per item:

1. Confirm current lifecycle, actual bug scope and reproducibility; classify root component, applicability, confidence, work kind, severity, required environment, original acceptance criteria. Correct misleading categories individually.
2. Open defect: reproduce on relevant old/current artifact where available, fix root cause, P3 build if needed, original regression plus neighbor and negative controls. Record fix implemented but verification pending if eligible receipt unavailable.
3. Pending fix: check exact merged patch and execute original eligible P3 test using production code. No need to reimplement a landed fix.
4. Verification TODO: execute its own criteria, record receipt and update status. Linked bug closure does not automatically satisfy every TODO. Transfer requirements explicitly when splitting duplicate, stale or mixed records.
5. Common reviewed root can close globally on one eligible P3 lane only if there is no contradictory failure; platform-specific/multi-platform items need matching selector groups. Unknown or candidate/unreviewed scope cannot be fixed-closed. See normative tracking policy (2026-12-13).
6. Positive receipt must include source SHA, evidence reference, artifact identity, environment/route, execution count >0 for execution criteria, backend/mode/stage, actual verdict. Skip, not_run, timeout, stale and invalid cannot pass.
7. If old criteria specify P4, change only after reviewed proof P3-built carrier actually satisfies same production requirement; no blanket relaxation. Unresolved original performance threshold or contradictory failure remains open. Record precise hardware/external fixture/final P4 residual.
8. Use existing tracking/claim/closure workflows from the branch. Non-fix dispositions (duplicate, obsolete, invalid, superseded, wontfix) require review and remaining obligation transfer; never count them as verified fixes.

## 6. Wave and completion gates

| Wave | Deliverable | Exit |
|---|---|---|
| W0 | Refresh 41 bug candidates and 47 TODO screening records; classify; obtain P3 compiler/standalone tool | Exact ownership, artifact provenance and scoped manifest |
| W1 | Four P1 verification-pending defects first, then P2 capture defect/P2 pending fixes and prerequisites | All eligible original tests execute; failures routed to root owner |
| W2 | Parallel P3-priority repairs across B1–B6 and regression re-run | Browser functional fixes/historical acceptance with native receipts |
| W3 | Browser-wide P3 integration smoke, real rendering, scripts/events, affected corpus and platform lanes | Verified cases actual outputs and no fallback; unrun routes recorded |
| W4 | Reconcile bug/TODO DB, source/evidence/approval links; rerun changed dependencies | No generic P4 blockers, no false closure, exact residual queue |
| W5 (not part of functional closure) | Genuine final P4 integration, hard performance/memory/storage and missing independent host qualification | Preserve release acceptance; separate owners, thresholds, next actions |

Daily dashboard: exact unique IDs by priority and status, bug-fixed vs non-fix closure, verification TODOs reclassified and completed, failed tests/timeout/not-run, source/artifact SHA, P3 eligible vs hardware/P4 residual, and baseline/current delta including newly found/reopened items. Track actual active/machine/lead-time estimates only when measured; unknown stays unknown. Use existing test/feature/bug/TODO traceability.

## 7. Repo references

- [Earlier multi-tool plan baseline](https://github.com/ormastes/simple/tree/ea91105e8c775dd909b4145a092ae4eb544c715d) and tracking DB: [bug_db.sdn](../../../../doc/08_tracking/bug/bug_db.sdn), `doc/08_tracking/bug/db/`, [todo_db.sdn](../../../../doc/08_tracking/todo/todo_db.sdn).
- Normative policy: [tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md) and [tracking_db.md](../../../05_design/infra/tracking/tracking_db.md).
- Browser production plan: [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](simple_browser_production_and_web_compatibility_plan_2026-12-08.md).
- Source: `src/app/browser`, `src/app/browser_qual`, `src/lib/gc_async_mut/gpu/browser_engine`, `src/lib/nogc_sync_mut/js`, `src/lib/nogc_sync_mut/text_layout` and relevant shared Engine2D/compositor owners.
- Existing checks to inspect and reuse when their route matches: `scripts/check/check-browser-interaction.shs`, `scripts/check/check-simple-web-browser-conformance-contract.shs`, `scripts/check/check-simple-web-browser-docker-vulkan.shs`, `scripts/check/run-simple-browser-vulkan-cpu-chrome-compare.shs`.

The appendix is a broad branch-derived candidate inventory, not a proof of root ownership or P3 test pass. A P3 compiler artifact and actual GPU/platform hosts must be admitted by executing agents. No database modifications or actual closure have been performed.


## Appendix A — exact bug IDs, status and proposed P3 route

Direct = original 33-record search; linked = additional 8 IDs from exact TODO issue links. Proposed lane and route require root-owner review; canonical test references and acceptance details remain authoritative.

### A1. 16 unresolved bug candidates

| Priority | Exact bug ID | Origin | Recorded issue (excerpt) | Lane | Proposed proof route |
|---|---|---|---|---|---|
| P2 | `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23` | linked | RenderDoc .rdc capture gates for Simple/Electron/Chrome remain blocked with nonzero | B1 | P3 + physical Vulkan |
| P3 | `browser_has_no_vulkan_render_lane_2026-08-15` | direct | Browser has no Vulkan render lane; deployed seed lacks the vulkan feature | B1 | P3 + physical Vulkan |
| P3 | `browser_webgpu_js_wasm_spec_perf_2026-06-14` | direct | WebGPU JS/WASM system spec sits near its perf threshold | B5 | P3 measured first; original bound retained |
| P3 | `gui_renderdoc_feature_coverage_spec_daemon_timeout_2026-06-28` | linked | gui_renderdoc_feature_coverage_status_spec.spl times out under the SPipe test daemon | B6 | P3 native, original fixture/route |
| P3 | `html_css_full_goal_fixture_render_credit_2026-11-30` | linked | Full-rendering reports credit fixture syntax without per-feature render evidence | B6 | P3 native, original fixture/route |
| P3 | `layout_gpu_semantic_device_boundary_2026-07-31` | direct | GPU layout semantic/device boundary only partially completed (bounded device slices) | B1 | P3 + physical Vulkan |
| P3 | `simple_web_html_layout_renderer_layout_paint_coverage_gap_2026-08-07` | direct | Layout renderer line coverage measured 40% against a 90% target, a 50-point gap | B2 | P3 native, original fixture/route |
| P3 | `simple_web_layout_corpus_perf_2026-05-31` | direct | famous_site_corpus_spec takes 86222ms and the runner flags it PERF BUG | B6 | P3 measured first; original bound retained |
| P3 | `text_layout_noto_sans_sc_variable_blank_raster_2026_11_05` | direct | blocked (GPU atlas-upload lane, postponed): Bundled Noto Sans SC [wght] variable font instance rasterizes fully transparent glyphs (16px/wght=100) while staging receipts report success; engine2d detects and degrades but  | B3 | P3 native, original fixture/route |
| P3 | `three_layoutbox_variants_2026-08-10` | linked | Four unrelated 'LayoutBox' types across the layout lanes (2026-08-10) | B2 | P3 native, original fixture/route |
| P3 | `web_block_vertical_advance_12pct_2026-09-12` | linked | Block vertical advance over-measured ~12 % — cause still NOT isolated (2026-09-12) | B2 | P3 native, original fixture/route |
| P3 | `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11` | linked | Web/DrawIR 8K frame-switch evidence cannot reach native execution — 2026-08-11 | B6 | P3 measured first; original bound retained |
| P3 | `web_render_devanagari_latin_blue_zone_hint_2026-11-22` | direct | Devanagari glyphs are y-hinted with Latin blue zones (2026-11-22) | B3 | P3 native, original fixture/route |
| P3 | `web_request_port_evidence_authenticity_2026-08-25` | linked | Web request-port evidence authenticity gap | B6 | P3 native, original fixture/route |
| P3 | `web_showcase_4k_frame_time_unbudgeted_2026-09-13` | linked | The 4K web showcase lane pins no frame-time budget, and measured cost is not monotonic in pixel count | B6 | P3 measured first; original bound retained |
| P3 | `wm_scene_web_lane_layout_scrambled_2026-07-03` | direct | backdrop-filter blur unimplemented so WM glass shows sharp detail instead of frosted | B3 | P3 native, original fixture/route |

### A2. 25 verification-pending bug candidates

| Priority | Exact bug ID | Origin | Recorded issue (excerpt) | Lane | Proposed proof route |
|---|---|---|---|---|---|
| P1 | `gui_8k_native_renderer_artifact_build_timeout_2026-08-13` | direct | Native renderer artifact build exceeds 30s bound so 8K/80 GUI rows report | B6 | P3 measured first; original bound retained |
| P1 | `p3_v21_pop_option_and_array_repeat_global_lowering_2026-11-30` | direct | p3-v21 native LLVM lowering emits raw Option<T> pointer on .pop() and re-evaluates module-level [V; N] globals per access (workarounds in src/lib/) | B5 | P3 native LLVM + compiler owner |
| P1 | `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01` | direct | CSS style pass truncates on wall-clock budget so the vector-font marker node keeps | B3 | P3 native, original fixture/route |
| P1 | `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09` | direct | Guest renders theme sheet with var() UNRESOLVED, failing two material-admission terms not | B3 | P3 + exact guest/target |
| P2 | `browser_engine_css_contain_size_unimplemented_2026-08-08` | direct | CSS contain:size parses but is never consulted by the sizing pass | B2 | P3 native, original fixture/route |
| P2 | `freestanding_text_local_recompare_flips_material_admission_2026-08-10` | direct | freestanding x86_64 text local re-comparison flips WM material admission; layers 1-2 only | B3 | P3 + exact guest/target |
| P2 | `js_engine_es2015_parser_gaps_2026-07-05` | direct | JS engine es2015 conformance: 13 of 38 cases fail on parser gaps | B4 | P3 native, original fixture/route |
| P2 | `js_engine_no_dom_bom_globals_2026-07-11` | direct | JS engine binds no DOM/BOM globals, so real-page DOM JS silently no-ops | B4 | P3 native, original fixture/route |
| P2 | `simpleos_baremetal_backend_resolve_empty_override_rt_process_run_trap_2026-08-11` | direct | After metal/cuda/rocm probes are fixed, boot dies in 21 repeated FAULT @ 0x49bacXXX (ca... | B1 | P3 + exact guest/target |
| P2 | `simpleos_simple_web_decode_string_fault_storm_2026-07-12` | direct | Baremetal decode_string faults on heap-like tagged values so the canonical renderer | B5 | P3 + exact guest/target |
| P2 | `simpleos_wm_gate_provenance_reject_after_boot_chain_fixes_2026-08-04` | direct | After the boot-chain fixes the WM gate still rejects every window with | B3 | P3 + exact guest/target |
| P2 | `web_render_negative_z_index_parsed_positive_2026-11-28` | direct | web render: a negative z-index is parsed as positive and paints on top | B2 | P3 native, original fixture/route |
| P2 | `web_style_producer_4s_per_node_interpreted_lane_2026-07-29` | direct | Web style producer costs ~4s per DOM node on the interpreted lane, blocking the showcase | B6 | P3 measured first; original bound retained |
| P3 | `browser_renderer_linux_pre_exec_sandbox_gap_2026-07-28` | direct | Source fixed and C gates PASS on Linux x86_64/ARM64; installed pure-Simple renderer READY/frame proof pending | B1 | P3 installed renderer/Linux; P4 if artifact criterion |
| P3 | `web_css_package_authority_adapter_2026-07-27` | direct | generate_package_authoritative_css emitted literal n and dropped traffic-light ::before | B2 | P3 native, original fixture/route |
| P3 | `web_render_button_device_label_width_skips_measure_cap_2026-11-28` | direct | web render: device-scale button label width path skips the FORM_CONTROL_MEASURE_MAX_PX cap | B3 | P3 native, original fixture/route |
| P3 | `web_render_button_huge_font_label_5px_low_2026-11-28` | direct | web render: a 200px <button> label paints 5 CSS px below Chrome at every device scale | B3 | P3 native, original fixture/route |
| P3 | `web_render_button_overflow_label_start_aligned_2026-11-29` | direct | web render: a <button> label wider than its content box is centred and clipped on both sides, not start-aligned as Chrome 159 does | B3 | P3 native, original fixture/route |
| P3 | `web_render_class_translate_dropped_by_inline_insets_2026-11-29` | direct | web render: a class-rule translate is dropped when the inline style sets left / top | B2 | P3 native, original fixture/route |
| P3 | `web_render_em_height_on_huge_font_fills_viewport_2026-11-29` | direct | web render: height in em on a huge-font block fills the viewport | B2 | P3 native, original fixture/route |
| P3 | `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28` | direct | web render: glyph runs above ~512 device px font size paint shrunken (k=4) or not at all (800 px at k=1) | B3 | P3 native, original fixture/route |
| P3 | `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29` | direct | web render: font sizes above 512 px still hit unlifted 512 caps; the atlas tile fallback is costly and indexes by codepoint | B3 | P3 native, original fixture/route |
| P3 | `web_render_k1_lead_space_run_start_tie_2026-11-28` | direct | web render: at k=1 a lead-space run needs the LayoutUnit-snapped space to hit Chrome's whole px; the exact advance loses rounding ties | B3 | P3 native, original fixture/route |
| P3 | `web_render_relative_percent_insets_resolved_as_px_2026-11-29` | direct | web render: relative percentage insets read as px; relative right/bottom ignored | B2 | P3 native, original fixture/route |
| P3 | `web_render_scale_origin_top_left_not_centre_2026-11-29` | direct | web render: scale grows from the top-left instead of the centre | B2 | P3 native, original fixture/route |

### A3. Shared dependency bugs (not included in 41)

- TODO 1260, `lib_specs_import_133_modules_that_do_not_exist_2026-08-04` (P3, open): OPEN (narrowed): 28 @tag:in-development lib specs import 39 absent std.* modules across 5313 scanned specs; 0 untagged missing std.* imports; 3 deleted-module specs resolved. Browser-owned subset only; root-owner review required.
- TODO 1277, `check_scripts_vacuity_census_2026-08-17` (P3, open): scripts/check vacuity census — guards that pass by construction or exit mute. Browser-owned subset only; root-owner review required.

## Appendix B — all 47 TODO screening records

The recorded category is copied from tracking metadata (not corrected). Proposed route is a review action, not a completed reclassification. Include only existing bug repairs and verification, plus necessary dependencies; exclude or keep separate hard optimization/new feature work as marked. Shared records must not be closed for other consumers from browser-only execution.

| TODO ID | Priority | DB status | DB work kind | Linked bug ID (if present) | Lane | Proposed action |
|---:|---|---|---|---|---|---|
| 198 | P0 | blocked | documentation | — | B1 | Shared GPU/QEMU mission; coordinate if required |
| 504 | P1 | blocked | performance | — | B6 | Hard speed parity; benchmark P3, retain original target |
| 581 | P1 | blocked | documentation | — | B5 | Review/verify existing value/host-call behavior |
| 583 | P1 | blocked | documentation | — | B5 | Review/verify existing execution-budget behavior |
| 588 | P1 | blocked | documentation | — | B5 | Verify existing runtime fault containment using approved tests |
| 716 | P1 | blocked | implementation | — | B5 | Deep native WASM optimization; separate unless required |
| 505 | P2 | blocked | verification | `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23` | B1 | P3 capture verification; actual device |
| 506 | P2 | blocked | performance | `pixel_diff_interpreter_4k_page_takes_over_an_hour_2026-12-01` | B6 | Reconcile linked closed bug; rerun exact comparer if needed |
| 507 | P2 | blocked | performance | `gui_renderdoc_feature_coverage_spec_daemon_timeout_2026-06-28` | B6 | Review 28 unresolved assertions with original criteria |
| 572 | P2 | open | documentation | — | B4 | Review landed shared execution; repair only existing defects |
| 584 | P2 | blocked | documentation | — | B5 | Architecture/JIT feature dependency; defer unless required by bug |
| 585 | P2 | blocked | documentation | — | B5 | Runtime provider/fallback dependency; require matching route |
| 586 | P2 | blocked | documentation | — | B4 | Shared DOM capability refactor; only necessary bug repair |
| 587 | P2 | blocked | documentation | — | B4 | Separate broad interpreter removal; no automatic closure |
| 706 | P2 | open | verification | — | B4 | Execute original utility library fixtures |
| 707 | P2 | open | verification | — | B4 | Execute original date library fixtures |
| 708 | P2 | open | verification | — | B4 | Execute original templating fixtures |
| 709 | P2 | open | verification | — | B4 | Execute original UI library fixtures |
| 713 | P2 | open | verification | — | B4 | Browser effect/event animation verification |
| 715 | P2 | open | implementation | — | B4 | Repair existing script-visible layout defect |
| 717 | P2 | blocked | implementation | — | B5 | Repair recorded shared-memory behavior; verify exact fixture |
| 718 | P2 | blocked | implementation | — | B5 | Review existing i64 boundary correctness scope |
| 870 | P2 | blocked | verification | — | B1 | Non-Linux host verification; matching platform only |
| 1277 | P2 | open | verification | `check_scripts_vacuity_census_2026-08-17` | B6 | Shared check vacuity/size gate; browser subset only |
| 416 | P3 | blocked | triage | — | B1 | Shared physical Vulkan qualification |
| 533 | P3 | blocked | implementation | — | B2 | Triage umbrella; retain only bug-related work |
| 710 | P3 | open | verification | — | B4 | Execute original chart fixtures |
| 712 | P3 | blocked | implementation | — | B4 | Review existing iterator/date semantics and defect link |
| 803 | P3 | open | triage | — | B4 | Fix missing/zero-pixel capture; rerun event regression |
| 987 | P3 | open | implementation | — | B1 | Review marker-only note; no closure without owner evidence |
| 1260 | P3 | open | implementation | `lib_specs_import_133_modules_that_do_not_exist_2026-08-04` | B6 | Shared library import bug; browser HTTP subset only |
| 1266 | P3 | open | implementation | `cpu_hotloop_gate_red_key_churn_and_prose_scoring_2026-08-01` | B6 | Shared renderer/MCP smoke; linked bug already closed |
| 1308 | P3 | open | implementation | `browser_has_no_vulkan_render_lane_2026-08-15` | B1 | Vulkan producer bug fix and real pixel witness |
| 1309 | P3 | open | performance | `browser_webgpu_js_wasm_spec_perf_2026-06-14` | B5 | Measure WebGPU/JS/WASM 127 cases on warmed P3 |
| 1340 | P3 | open | implementation | `html_css_full_goal_fixture_render_credit_2026-11-30` | B6 | Fix and verify actual render-credit traceability |
| 1343 | P3 | open | implementation | `layout_gpu_semantic_device_boundary_2026-07-31` | B1 | GPU device layout + complex-script WPT parity |
| 1395 | P3 | open | implementation | `simple_web_html_layout_renderer_layout_paint_coverage_gap_2026-08-07` | B2 | Renderer coverage original 90% target |
| 1396 | P3 | open | performance | `simple_web_layout_corpus_perf_2026-05-31` | B6 | Corpus regression; keep 86s baseline and real threshold |
| 1421 | P3 | open | implementation | `text_layout_noto_sans_sc_variable_blank_raster_2026_11_05` | B3 | Noto SC variable weight raster/atlas verification |
| 1423 | P3 | open | implementation | `three_layoutbox_variants_2026-08-10` | B2 | LayoutBox owner/conversion regression |
| 1432 | P3 | open | implementation | `web_block_vertical_advance_12pct_2026-09-12` | B2 | Vertical advance geometry regression |
| 1433 | P3 | open | implementation | `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11` | B6 | 8K native/JIT frame evidence; exact route |
| 1434 | P3 | open | implementation | `web_render_devanagari_latin_blue_zone_hint_2026-11-22` | B3 | Devanagari hinting verification |
| 1435 | P3 | open | implementation | `web_request_port_evidence_authenticity_2026-08-25` | B6 | Web request-port evidence authenticity |
| 1436 | P3 | open | implementation | `web_showcase_4k_frame_time_unbudgeted_2026-09-13` | B6 | 4K frame-time budget decision and measurement |
| 1441 | P3 | open | implementation | `wm_scene_web_lane_layout_scrambled_2026-07-03` | B3 | WM backdrop blur and host compositor timing |
| 417 | N2 | blocked | triage | — | B1 | Shared physical Vulkan C-path qualification |

### Appendix reconciliation

- 41 unique browser-associated bug candidates (16 open + 25 verification pending), plus 2 separate shared dependency bugs. The expanded count is a wider association review at the same commit, not a claim that new bugs appeared.
- 47 unique TODO screening records (34 direct + 13 adjacent).
- Recorded candidate TODO statuses: blocked 20, open 27.
- Recorded candidate TODO work kinds: documentation 9, implementation 21, performance 5, triage 3, verification 9.
- Final after ownership review: produce exact deduplicated browser-only eligible queue and a residual list; report actual closure only after evidence and merge.
