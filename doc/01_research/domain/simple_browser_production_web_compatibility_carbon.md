# Domain Research — Production Browser Compatibility, Corpus & Motion Qualification

**Date:** 2026-12-08 (KST)
**Proposal Reference:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md)

---

## 1. Standards Conformance & Interoperability Suites

- **Web Platform Tests (WPT):** Categorizes tests into `testharness.js` (DOM/JS/Fetch/Storage assertions), `reftest` (visual reference equality against `-ref.html` + `fuzzy` tolerance meta), `crashtest` (load+settle without hang/crash), and `wdspec` (WebDriver / WebDriver BiDi user input). Pinned revision + structured subtest/skip/timeout accounting avoids moving goalposts across PRs.
- **TC39 Test262:** Separates positive execution, `negative` parse/early/runtime expectations, strict vs sloppy modes, ESM module graphs, and `$DONE` async completion. Running identical Test262 revisions across interpreter, bytecode, and JIT isolates compiler semantic drift from engine bugs.
- **Speedometer 3.1:** Exercises multi-framework DOM/layout/style/paint cycles with synchronous and asynchronous work attribution; publishing blocked sub-steps prevents cherry-picking synthetic microbenchmarks.

---

## 2. Representative Site Corpus & Deterministic WARC Replay

- **Top-Site Methodology (Cloudflare Radar vs Tranco vs Visit Rankings):** Cloudflare Radar ranks top *DNS query* domains (which include CDN, API, telemetry, and infrastructure hostnames), whereas literal "top website" coverage requires retaining unfiltered rank tables, classifying infrastructure vs browsable web origins explicitly, and deduplicating via Public Suffix List (`common.web.public_suffix`) registrable domains while tracking country-rank membership separately from global Tranco supplements.
- **ISO 28500 WARC & Test-Only Trust Stores:** Deterministic cross-engine replay requires freezing HTTP status, headers, redirect chains, TLS origin boundaries, and compressed payloads (`gzip`/`br`/`zstd`) into content-addressed archives replayed on isolated loopback ports with an ephemeral test trust store. Live streaming, WebSocket, and auth-gated routes are tagged explicitly as non-replayable dependencies rather than silently counted as passes.
- **Capture Storage Economics:** Storing uncompressed `3840x2160` RGBA screenshots (`33.18 MB` each) across `120,000` paired executions (`30,000 pages x 2 viewports x 2 engines`) consumes `~3.98 TB` per pass (`~15.9 TB` with 4 checkpoints). Compact per-tile 64-bit FNV-1a vectors (`135 tiles x 8 B = 1,080 B` per 4K frame) + semantic tree digests reduce passing-run storage by `> 10,000x` (`< 500 MB` per sweep) while preserving full PNG/diff strips for failures and sampled canaries.

---

## 3. Chrome DevTools Protocol (CDP) Motion & Compositor Oracles

- **Deterministic Timeline Control:** CDP `Animation.enable`, `Animation.setPlaybackRate(0)` / `Animation.seekAnimations`, `Emulation.setVirtualTimePolicy`, and `LayerTree.layerTreeDidChange` allow both Chrome and Simple to pause, seek, and advance CSS/WAAPI clocks to exact logical checkpoints (`pre-trigger`, `start`, `25%`, `50%`, `75%`, `pre-end`, `settled`) without non-deterministic wall-clock jitter.
- **Opaque Loop Period Estimation:** Validating unknown-duration animations or animated images requires Nyquist-safe sampling (`>= 4x` candidate frequency) and normalized circular autocorrelation over regional frame signatures (`position`, `opacity`, `tile checksums`) across `>= 3` complete periods so sub-harmonics, double-speed playback, and stall-on-frame-1 failures cannot alias as passes.
- **Dynamic Mask Bounds & Primary-Content Rule:** Masking cross-origin/protected surfaces must declare explicit bounds, area %, reason, and owner; any mask covering primary journey content or exceeding the dynamic mask budget disqualifies a full visual pass.

---

## 4. Multi-Process Sandboxing & Paired Regression Statistics

- **Least-Privilege Process Boundary:** Separating the trusted Browser Service Broker (profile storage, credentials, OS window/UI grants) from untrusted renderer, network, and media/image decoder processes enables M0 killed-renderer recovery (`kill -9` on renderer worker without losing broker or sibling tabs) and enforces origin isolation on Linux (`namespaces`/`seccomp-bpf`), macOS (`sandbox-exec` Seatbelt), and Windows (`AppContainer`/`JobObject`).
- **Paired Block Benchmarking & Tradeoff Accounting:** Alternating candidate and baseline runs in `>= 30` paired blocks suppresses host thermal/frequency-governor (`schedutil`) drift. Time-vs-RSS tradeoffs are bounded fail-closed by `perf_joint_compare_v1` (`candidate_p95 / baseline_p95 + candidate_rss / baseline_rss < 2.0` plus independent hard caps).

---

## 5. Browser Chrome Theme Parity & CSS Media Queries Level 5

- **OS Theme & Preference Coupling:** Desktop browsers project the host/WM light/dark theme (`prefers-color-scheme: light|dark`), reduced-motion preference (`prefers-reduced-motion: reduce|no-preference`), and `color-scheme` CSS property simultaneously across browser chrome, compositor frames (`data-wm-theme-*`), and web page media queries without per-frame CSS string drift.
- **WCAG AA Floor:** Interactive chrome text and control surfaces require `>= 4.5:1` (`4500` milli) measured contrast across both light (`fluid_light`, `aqua_light`) and dark (`fluid_dark`, `aetheric_dark`) palettes, paired with deterministic `material_sha256` verification across host and sandboxed renderer processes.
