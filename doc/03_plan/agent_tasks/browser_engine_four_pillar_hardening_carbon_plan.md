# Simple Browser Engine — Four-Pillar Verification & Hardening Carbon Plan

Based on [browser_engine_rendering_js_verification_plan.md](../sys_test/browser_engine_rendering_js_verification_plan.md), this plan maps all four industry-standard verification pillars onto pure-Simple tooling, SDN-by-default expectation manifests & telemetry reports (with optional JSON export for `wpt.fyi` / external dashboards), and strictly disjoint parallel Carbon lanes.

---

## 1. Architecture & Policy Alignment
- **Pure-Simple core & runners** (`src/lib/common/browser_verify/**`, `src/lib/gc_async_mut/web/verify/**`, `tools/browser_verify/**`) — zero OS imports in `src/lib/common/**`, frozen `src/app/browser/**` untouched.
- **SDN by default, JSON export on demand**: all expectation manifests (`*.sdn`), baseline pass-rate ratchets, Golden 60 catalog manifests, and smoke-crawl telemetry reports default to SDN; `--format=json` emits `wpt.fyi` / Test262-compatible JSON when interoperating with upstream tools.
- **Ratchet discipline**: unexpected regressions (`PASS -> FAIL`, crash, or new geometry/SSIM regression beyond tolerance) fail exit code non-zero; unexpected improvements (`FAIL -> PASS`) are flagged so expectations stay tight.

---

## 2. Parallel Carbon Lanes (Strictly Disjoint File Ownership)

| Lane | Owner / Model | Pillar & Deliverables | Writable Scope (Strictly Disjoint) | Verification Spec |
|---|---|---|---|---|
| **V-1** | `Test262 & Expectation Ratchet Carbon` (`Gemini Carbon (High)`) | **Pillar 1 (JS Conformance & Fuzzing)**: Thin pure-Simple JS conformance CLI runner (`tools/browser_verify/simple_js_shell.spl` compatible with `test262-harness` / YAML frontmatter `negative`/`flags`/`includes`), SDN expectation-manifest & baseline pass-rate ratchet engine (`src/lib/common/browser_verify/expectation_manifest.spl`), deterministic parser/JS/CSS/image fuzz corpus harness (`src/lib/common/browser_verify/fuzz_harnesses.spl`), and built-in ES5/ES6/Promise/Proxy/TypedArray conformance suite verifying pass-rate reporting & regression gating. | `src/lib/common/browser_verify/expectation_manifest.spl`, `src/lib/common/browser_verify/test262_runner.spl`, `src/lib/common/browser_verify/fuzz_harnesses.spl`, `tools/browser_verify/simple_js_shell.spl` | `test/01_unit/browser_engine/browser_verify_test262_manifest_spec.spl` |
| **V-2** | `WPT Reftest & HTML5lib Carbon` (`Gemini Carbon (High)`) | **Pillar 2 (Web, CSS & HTML5lib Conformance)**: Pure-Simple `html5lib-tests` `.dat` tokenizer/tree-construction parser & runner (`html5lib_runner.spl`), WPT `testharness.js` headless shim + `reftest` pixel comparator (`wpt_runner.spl` supporting `<link rel="match"|"mismatch">`, tolerance fuzzy rules, Tier 1–4 directory tagging, SDN + `wpt.fyi` JSON report emitter), and minimal WebDriver protocol router (`webdriver_stub.spl`: `/session`, `/url`, `/execute/sync`, `/screenshot`, `/rect`). | `src/lib/gc_async_mut/web/verify/html5lib_runner.spl`, `src/lib/gc_async_mut/web/verify/wpt_runner.spl`, `src/lib/gc_async_mut/web/verify/webdriver_stub.spl` | `test/02_integration/rendering/browser_verify_wpt_html5lib_spec.spl` |
| **V-3** | `Golden 60 Replay & SSIM Diff Carbon` (`Gemini Carbon (High)`) | **Pillar 3 (Golden 60 Deterministic Regression & Diff Comparator)**: Canonical 60-page corpus manifest across all 6 categories (10 each: Static/Docs, Modern CSS/Grid, Heavy SPA, E-Commerce/Forms, SVG/Canvas, I18n/RTL/Quirks) (`config/browser_verify/golden60_manifest.sdn`), deterministic JS replay prelude (`Date.now`/`Math.random`/`performance.now` freeze + ad/analytics domain filter), Layer A DOM bounding-box geometry comparator (`±4px` tolerance catching layout drops/shifts), and Layer B perceptual **SSIM** (Structural Similarity Index) + anti-aliased pixel comparator (`golden_diff.spl`). | `config/browser_verify/golden60_manifest.sdn`, `src/lib/common/browser_verify/golden_diff.spl`, `tools/browser_verify/golden60_compare.spl` | `test/01_unit/browser_engine/browser_verify_golden60_ssim_spec.spl` |
| **V-4** | `Smoke Crawler, Invariants & Minimizer Carbon` (`Gemini Carbon (High)`) | **Pillar 4 (Live Smoke Crawler, Health Invariants & Delta Minimizer)**: Tranco list ingestor + tiered Stage 1–4 (`100 -> 1k -> 5k -> 10k`) shard planner (`1 homepage + 1 same-origin internal link`), automated 7-invariant health evaluator (zero crashes, idle/reflow-loop watchdog, RSS memory ceiling + `about:blank` leak check, `>1%` non-background pixel + glyph blank-screen detector, layout `NaN`/`Infinity`/overflow guard, grouped uncaught JS `TypeError`/`ReferenceError` API-gap ranker, synthetic scroll+hover+click interaction probe), SDN + HTML dashboard reporter, and delta-debugging HTML/CSS/JS test-case minimizer (`html_minimizer.spl`) that shrinks failing pages into minimal WPT-style repros. | `src/lib/common/browser_verify/smoke_invariants.spl`, `src/lib/common/browser_verify/html_minimizer.spl`, `tools/browser_verify/smoke_crawler.spl` | `test/01_unit/browser_engine/browser_verify_smoke_minimizer_spec.spl` |

**Sidecar Lanes**: N/A (all 4 lanes run on `Gemini Carbon (High)`).
**Integration / Merge Owner & Final Reviewer**: Coordinator agent.

---

## 3. Execution Waves & Acceptance Gates
1. **Wave A (In Progress)**: YouTube streaming & rendering lanes (`YT-1`..`YT-4`) -> integrate, verify, merge PR on `main`.
2. **Wave B (Four-Pillar Verification & Hardening Platform)**: Lanes `V-1`..`V-4` (strictly disjoint from `YT-1`..`YT-4`) -> integrate, verify all 4 new specs + Chrome 161 catalog `0.00%` + push gates, merge PR on `main`.
3. **Hard Acceptance Criteria**:
   - All 4 verification-pillar specs pass (`bin/simple test`) with real assertions against Simple's real JS engine, HTML parser, layout/paint engine, and `BrowserSession` (zero dummy stubs).
   - `Test262` shell executes real JS through `std.js` and gates regressions via SDN expectation manifests.
   - `WPT` runner executes real `testharness.js` and `reftest` HTML documents through `BrowserSession` & `Engine2d` and outputs SDN + `wpt.fyi` JSON.
   - `Golden 60` manifest defines all 60 categorized URLs, deterministic replay prelude, `±4px` geometry diff, and real luminance/contrast/structure SSIM computation.
   - `Smoke Crawler` evaluates all 7 invariants, ranks missing Web APIs, emits SDN + HTML summary dashboard, and `html_minimizer.spl` shrinks a multi-block failing HTML fixture to a minimal reproducer.
   - All blocking push gates (`push-lib-common-no-os-import`, `push-primitive-api-added`, `push-nil-outside-unsafe-added`, `push-text-len-unit-mix`, `push-sdn-row-shape`, `direct-env-runtime-guard.shs`) pass.
