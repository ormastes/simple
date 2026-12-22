# Browser (simple_browser)

Pointer doc for the Simple browser. The source of truth for
`src/app/browser/**` is [ormastes/simple-browser](https://github.com/ormastes/simple-browser);
the in-tree files linked below are a frozen compatibility copy, so do not edit
them here.

## Sources

- CLI and GUI entry: [src/app/browser/main.spl](../../../../src/app/browser/main.spl)
- Browser modules: `src/app/browser/` (page loader, navigation, render lane, sandbox routing)
- Service layer (broker, IPC auth, CLI dispatch, transport): `src/app/browser/service/`
- Hosted render evidence: [src/os/hosted/hosted_browser_render_evidence.spl](../../../../src/os/hosted/hosted_browser_render_evidence.spl)

## Headless mode

The backend-only `simple_browser` binary renders text and `--log-mode=json`
without a window. `--open` needs the GUI library. Full usage and the install
path (`simple pkg tools install browser`) are in
[browser.md](../browser.md#install-from-github-headless-simple_browser-tool).

## Release and evidence links

- Install and release side: [browser.md, "Install from GitHub"](../browser.md#install-from-github-headless-simple_browser-tool),
  and [scripts/release/cross-compile-platform-tools.shs](../../../../scripts/release/cross-compile-platform-tools.shs)
  (`simple_browser` is in the `all` and `caret_suite_full` presets).
- Browser design and T32 caret suite: [doc/05_design/simple_browser_t32_semantic_caret_suite.md](../../../05_design/simple_browser_t32_semantic_caret_suite.md)
- Feature status report: [doc/09_report/feature_implementation_status_2026-07-27.md](../../../09_report/feature_implementation_status_2026-07-27.md)

## Companion repository

- Owner of `src/app/browser/**` (edit and land there, base `main`; the copy in
  this repo is frozen): https://github.com/ormastes/simple-browser
  (first inspected at commit `4d8394fcbc06c317b04c9242ba7de3abb49397d5`, 2026-06-07,
  "fix: make browser smoke imports standalone"; from `gh api repos/ormastes/simple-browser/commits/HEAD`).
- The repo has no GitHub releases.

## Not covered

Ego is not a backend of this browser in-tree. The only mention of Ego in the
repo is an external product comparison in the T32 design doc, so no Ego
service mode is documented here.
