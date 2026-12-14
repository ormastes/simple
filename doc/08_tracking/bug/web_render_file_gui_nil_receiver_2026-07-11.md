# Web file renderer nil-receiver crash

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

## Triage 2026-11-25

Still open; the header is accurate. The reported blocker is self-host
program loading/lowering for the runner's import shape (a compiler-lane
issue, not page content), and no resolution evidence exists in the tree.
The repro could not be re-run from this Windows worktree: `examples/` is
outside its sparse checkout, and the tracked seed's `test`/`run` lanes are
additionally constrained at release/1.0.0 HEAD by the known
`@representation_boundary` source/binary inconsistency. No execution
evidence claimed; left open for the renderer/compiler lane with the
acceptance criteria below unchanged.

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status

Open. Blocks `web_standards_showcase` standalone readiness.

## Reproduction

```text
bin/simple run examples/06_io/ui/web_render_file_gui.spl --mode=interpreter
runtime error: field access on nil receiver
exit=132
```

The control run with `examples/06_io/ui/sample_web_renderer_sanity.html` fails identically, so this is not specific to an advanced element. The runner now has no argv/env dependency and removed its unique UI-widget conversion graph, thread dependency, and module-level text path. It still traps before its first runner marker, so file access and HTML layout rendering are not reached. The remaining blocker is self-host program loading/lowering for this import shape, not standards-page content.

## Impact and ownership

The active worktree already contains concurrent changes in `simple_web_html_layout_renderer.spl` and the browser/compositor lane. Those files were not modified by this showcase lane. The crash must be diagnosed against the settled renderer change before enabling catalog readiness.

## Acceptance

- Both the legacy sanity page and `browser_common_elements_showcase.html` render without a nil receiver.
- Unsupported elements produce explicit diagnostics rather than blank success or a crash.
- The focused showcase test records visible content, backend provenance, dimensions, nonblank pixels, and real interaction state.
- Public URL/WM/SimpleOS paths must reject white, striped, canned `about:network`, and degraded tag-stripped output as standards-render success.

