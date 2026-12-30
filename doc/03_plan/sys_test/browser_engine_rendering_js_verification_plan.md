# Custom Browser Engine: Rendering & JS Verification Plan

Achieving production-grade rendering and JavaScript compatibility (comparable to Firefox/Gecko or Brave/Blink) requires separating **correctness testing** from **real-world stability testing**. Live websites are too dynamic for pixel-perfect correctness assertions, while synthetic tests alone miss real-world broken markup and undocumented browser quirks.

This plan outlines a four-pillar testing architecture, exact targets for site counts, which existing test suites to adopt, and which custom test harnesses to build.

---

## 1. Executive Summary: Testing Architecture Overview

| Pillar | Test Type | Source / Tooling | Scale / Target Count | Execution Frequency | Primary Goal |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Pillar 1** | **JS Engine Conformance** | Existing: `Test262` | ~53,000+ tests | Per Commit / PR (sharded) | ECMAScript spec compliance |
| **Pillar 2** | **Web & CSS Conformance** | Existing: `WPT` (Web Platform Tests) | ~52,000+ files (~2.1M subtests) | Per Commit (subset) / Nightly (full) | HTML, DOM, CSS, and Web API correctness |
| **Pillar 3** | **Deterministic Regression** | Custom: Recorded Web Corpus | **60 recorded pages** | Every PR / Merge to `main` | Layout diffing, visual regression, & speed |
| **Pillar 4** | **Live Smoke Crawls** | Custom: Automated Top-Site Crawler | **Tiered: 100 -> 1,000 -> 5,000 sites** | Nightly (1k) / Weekly (5k) | Crash hunting, hangs, memory leaks, JS fatals |

---

## 2. Standard Test Suites to Adopt (Do Not Reinvent)

Never write basic spec tests from scratch when standardized industry suites exist. Your primary engineering velocity comes from wiring your engine into these existing runners early.

### A. JavaScript Conformance: `Test262`
* **Repository:** `tc39/test262`
* **What it covers:** Lexing, parsing, bytecode/JIT execution, standard built-ins (`Array`, `Promise`, `Proxy`, `Intl`, `TypedArray`), and strict/sloppy mode semantics.
* **Target Milestones:**
  * **Phase 1 (Bootstrapping):** 40% pass rate (ES5 + core ES6 classes, arrows, modules, promises).
  * **Phase 2 (SPA Capable):** 75% pass rate (handles Webpack/Vite bundles, React/Vue runtimes).
  * **Phase 3 (Firefox/V8 Parity):** 88%+ pass rate (remaining ~10% are typically Stage 2/3 proposals or obscure `Annex B` legacy features).
* **Integration Requirement:** Build a thin CLI wrapper around your JS engine (e.g., `myjs-shell`) compatible with `test262-harness` or `eshost`.

### B. Rendering, DOM & Web APIs: `WPT` (Web Platform Tests)
* **Repository:** `web-platform-tests/wpt`
* **What it covers:** Two major test categories critical to your browser:
  1. **`testharness.js` tests:** Headless JS assertions checking DOM mutations, `fetch()`, Event Loop ordering, `URL`, `Storage`, `ComputedStyle`, and `DOMRect` geometry (`getBoundingClientRect()`).
  2. **`reftests` (Reference Tests):** Renders `test.html` and `reference.html` (which achieves the exact same visual layout using simpler CSS) and asserts that both produce identical pixel outputs. **This solves cross-platform font anti-aliasing false positives.**
* **Priority Subdirectories (Do not run all 2.1M subtests on Day 1):**
  1. **Tier 1 (Core Document & Box Model):** `html/syntax/` (HTML5 parser tree construction), `dom/`, `css/CSS2/`, `css/css-box/`, `css/css-display/`, `css/css-position/`.
  2. **Tier 2 (Modern Layout):** `css/css-flexbox/`, `css/css-grid/`, `css/css-sizing/`, `css/css-values/` (`calc()`, `var()`), `css/css-cascade/`.
  3. **Tier 3 (Scripting & Networking):** `FileAPI/`, `fetch/`, `xhr/`, `url/`, `encoding/`, `webstorage/`, `html/webappapis/scripting/` (microtasks/event loop).
  4. **Tier 4 (Graphics & Polish):** `css/css-transforms/`, `css/css-transitions/`, `svg/`, `html/canvas/`.
* **Integration Requirement:** Implement a **WebDriver** server stub (or custom WPT product adapter like Servo and Ladybird use) so the upstream Python `./wpt run` tool can drive your browser directly and output `wpt.fyi`-compatible JSON reports.

### C. Parser & Security Fuzzing Suites
* **`html5lib-tests`:** Standalone, fast unit tests specifically for the HTML5 tokenization and tree-building state machine (essential before full WPT works).
* **Custom Fuzzing (`libFuzzer` / `AFL++`):** Fuzz your HTML parser, CSS parser, image decoders (PNG/JPEG/WebP/SVG), and JS parser continuously to prevent memory corruption or panics on malformed web inputs.

---

## 3. Custom Suites & Harnesses You Must Build

Standard suites only verify isolated specifications. Real websites combine 5 MB of minified JS, 40,000 DOM nodes, nested Flexbox-inside-Grid layouts, and quirky CSS hacks. You must build **three custom tools**.

### Tool 1: Deterministic Recorded-Site Suite ("The Golden 60")
Live sites mutate every second. To measure whether a CSS engine commit broke Wikipedia or GitHub, you must freeze the network.

* **How to build it:**
  * Use **`mitmproxy`** (with replay mode) or Chromium's **`Web Page Replay (WPR)`** to record full HTTP/HTTPS responses (HTML, CSS, JS, WebFonts, images) into archive files.
  * Inject a deterministic prelude script during replay that overrides `Date.now()`, `Math.random()`, and `performance.now()` so JS animations and timestamps render deterministically.
  * Strip or stub external ad/analytics domains during recording to eliminate nondeterministic noise.
* **Exact Corpus Size: 60 Pages across 6 Categories (10 pages each):**
  1. **Static & Document-Heavy (10):** Wikipedia article, MDN docs, Hacker News, Craigslist, Project Gutenberg, ArXiv HTML paper, StackOverflow thread, Reddit (old), Python docs, Rust standard library docs.
  2. **Modern CSS / Grid / Editorial (10):** BBC News, NYTimes article, The Verge, Guardian, GitHub Repo page, Stripe landing page, TailwindCSS docs, Apple product page (static snapshot), Smashing Magazine, Medium post.
  3. **Heavy SPA & JS Frameworks (10):** React.dev, Vuejs.org, Next.js showcase site, Discourse forum thread, Mastodon web feed, Excalidraw (Canvas + React), TodoMVC bundle, YouTube watch page shell, DuckDuckGo search results, Bluesky public feed.
  4. **E-Commerce & Complex Forms (10):** Amazon product page, eBay listing, Shopify demo store, IKEA product catalog, Newegg tech specs, Etsy listing, Booking.com search view, Airbnb listing snapshot, Walmart item page, Target item page.
  5. **Graphics, SVG & Canvas (10):** OpenStreetMap view, D3.js chart gallery page, SVG technical diagram showcase, Chart.js dashboard demo, Three.js 2D/WebGL fallback test, Wikipedia SVG-heavy math article, CodePen static showcase, Figma marketing vector page, Weather radar portal, Financial candlestick chart page.
  6. **Internationalization & Edge Layouts (10):** Arabic news site (RTL layout + bidirectional text), Japanese portal (Yahoo! Japan — dense CJK tables/fonts), Korean portal (Naver), Chinese tech blog (Simplified CJK), Hebrew article (RTL), Thai script page (complex line breaking), Devanagari/Hindi news site, German compound-word layout test, Mathematical/LaTeX-heavy blog (MathML/KaTeX), Legacy Quirks-Mode 2005 HTML4 table page.

### Tool 2: Differential Layout & Pixel Comparator (vs. Headless Chromium/Firefox)
Instead of manually checking screenshots for the Golden 60 pages, compare your browser automatically against Headless Chromium or Firefox running against the *exact same `mitmproxy` archive*.

* **Layer A — Layout Tree / Geometry Dump Diff (High Signal, Low Noise):**
  * Inject a small JS script into both Chromium and your browser after `window.onload` + 1 second idle.
  * Walk the DOM tree and dump JSON containing `{ tag, id, class, rect: {x, y, width, height}, computedDisplay, visibility }` for every visible element.
  * Compare bounding boxes with a tolerance of `±4px` (to allow minor font metric differences). If a sidebar drops below the main content (`y` shifts by `800px`), this catches it immediately without false positives from font smoothing.
* **Layer B — Perceptual Screenshot Diff:**
  * Capture `1280x800` viewport PNGs in both engines.
  * Force the exact same open-source fallback fonts (e.g., Liberation Sans / Noto Sans) in both browsers via fontconfig.
  * Compare using **SSIM (Structural Similarity Index)** or `pixelmatch` with anti-aliasing detection enabled.

### Tool 3: Automated Live Smoke Crawler
A headless runner that pulls live URLs from a public ranking list, loads each URL in a sandboxed worker process with a strict timeout (e.g., 20 seconds), performs basic synthetic interactions, and logs telemetry.

* **Source List:** Use the **Tranco List** (`tranco-list.eu`) rather than raw Alexa/SimilarWeb lists. Tranco averages rankings over 30 days and filters out malware/CDN/API-only non-HTML domains (like `googleapis.com` or `akamaiedge.net`).

---

## 4. How Many Sites for Smoke Testing? (Staged Scaling Plan)

Do **not** test 10 pages per site across 1,000 sites (`1,000 x 10 = 10,000`). Pages 2–10 on the same domain almost always use the exact same CSS stylesheet and JS framework bundle as Page 1. You get **10x more bug discovery per CPU hour** by testing **1 homepage + 1 deep link** across diverse domains, or **1 page across thousands of unique domains**.

Scale your smoke testing in four distinct stages as your engine matures:

### Stage 1: Early Engine Bring-Up — **Top 100 Sites (1 page each = 100 URLs)**
* **When:** HTML/CSS layout works on basic pages; JS engine runs simple scripts.
* **Run Time:** ~3–5 minutes on a single machine (parallelized across 8 workers).
* **Goal:** Triage obvious missing Web APIs (e.g., sites crashing immediately because `window.matchMedia`, `ResizeObserver`, or `IntersectionObserver` is `undefined`).

### Stage 2: Daily CI Smoke Baseline — **Top 1,000 Sites (1 homepage + 1 internal link = ~1,500–2,000 URLs)**
* **When:** Passing >60% WPT core layout and >75% Test262.
* **Why 1 Homepage + 1 Internal Link?** Homepages are often lightweight landing/login gateways, whereas clicking/following the first major same-origin `<a href>` hits an article, product detail page, or documentation view—giving you the structural diversity you wanted from "10 pages per site" at 1/5th the cost.
* **Run Time:** ~20–30 minutes across 16 parallel workers.
* **Frequency:** Every Nightly build.

### Stage 3: Compatibility & Long-Tail Hunt — **Top 5,000 Sites (1 page each = 5,000 URLs)**
* **When:** Engine renders the Golden 60 cleanly and achieves >98% crash-free survival on the Top 1,000.
* **Why 5,000 instead of 10,000+ initially?** Beyond rank ~2,000, roughly 20–30% of live automated requests hit Cloudflare Turnstile, DataDome bot blocks, geo-blocks, or dead domains. 5,000 distinct Tranco domains typically yields ~3,500–4,000 clean, diverse real-world HTML/JS workloads covering legacy CMS templates (WordPress, Joomla, Shopify, Wix), regional scripts, and obscure Quirks-Mode CSS.
* **Frequency:** Weekly build or prior to major releases.

### Stage 4: Pre-Release Stress Crawl — **Top 10,000 Sites (1 page each = 10,000 URLs)**
* **When:** Preparing for public alpha/beta release as a daily-driver browser.
* **Goal:** Pure fuzzing at scale—catching rare race conditions in networking/TLS, Out-Of-Memory (OOM) leaks, infinite layout loops, and rare malformed font/image crashes.
* **Frequency:** Monthly or Pre-Release milestone.

---

## 5. What the Smoke Crawler Should Assert (Pass/Fail Criteria)

Because you cannot pixel-diff 1,000 to 10,000 live pages reliably, your smoke crawler must evaluate **automated health invariants** on every loaded URL:

1. **Zero Process Crashes / Segfaults / Panics:** Hard requirement (`0%` crash rate target).
2. **Zero Render/JS Hangs:** Main thread must return to idle within 15 seconds; layout reflow count must not exceed a runaway threshold (detects infinite `ResizeObserver` or Flexbox cycles).
3. **Memory Ceiling:** Per-tab RSS memory must stay under a strict cap (e.g., `< 1.5 GB`) and cleanly free allocations on `about:blank` navigation.
4. **Non-Blank Visual Output:** Painted frame buffer must contain `>1%` non-background pixels and render text glyphs (catches "white screen of death" where a JS error prevented React/Next.js hydration).
5. **Layout Sanity Heuristics:**
   * Horizontal overflow check (`document.documentElement.scrollWidth` shouldn't unintentionally be `50,000px` due to broken CSS positioning).
   * Zero `NaN` or `Infinity` coordinates in the internal layout box tree.
6. **Uncaught JS Exception Tracking:** Log every uncaught `TypeError` / `ReferenceError`. Group and rank missing APIs across the 1,000-site run (e.g., *"142 sites threw `TypeError: navigator.locks is undefined`"* -> instant roadmap prioritization!).
7. **Synthetic Interaction Probe:** After load idle, automatically scroll down `1000px`, move the mouse over the center viewport, and dispatch a click on a non-navigating UI toggle—asserting no crash or hang occurs during dynamic DOM mutation.

---

## 6. Phased Implementation Roadmap

### Milestone 1: Harness Foundation (Weeks 1–3)
- [ ] Integrate `Test262` CLI runner into CI and generate a baseline pass-rate JSON file (fail CI if any previously passing test regresses).
- [ ] Integrate `html5lib-tests` and `WPT` runner (`testharness` + `reftest` support).
- [ ] Implement an `--expectation-manifest` system (like Firefox/Servo `.ini` metadata files) so known failures are tracked and unexpected regressions block PRs immediately.

### Milestone 2: The Golden 60 Snapshot Corpus (Weeks 4–6)
- [ ] Record the **60 diverse sites** using `mitmproxy` / WPR and commit archives to LFS or object storage.
- [ ] Write the DOM Bounding-Box JSON dumper script and run it against Headless Chromium to generate golden reference layouts.
- [ ] Add Golden 60 layout & perceptual screenshot diffing to PR CI checks.

### Milestone 3: Top-1,000 Nightly Smoke Crawler (Weeks 7–9)
- [ ] Build a multi-worker crawler script consuming the Tranco Top 1,000 list (1 homepage + 1 internal link).
- [ ] Implement crash symbolication (minidump/backtrace capture), timeout watchdogs, blank-page detection, and missing-Web-API telemetry aggregation.
- [ ] Build an HTML dashboard summarizing nightly crash rate, blank-page rate, and top 20 missing DOM/CSS features across the Top 1,000 sites.

### Milestone 4: Scale to 5,000–10,000 Sites (Post-Beta Stabilization)
- [ ] Expand weekly smoke runs to Tranco Top 5,000 (and monthly 10,000) once Top 1,000 survival exceeds 98% crash-free and <5% blank-screen failures.
- [ ] Add automated test-case reduction (`creduce` / `cvise` / custom HTML minimizer) to shrink crashing live pages into minimal 20-line WPT-style regression tests.
