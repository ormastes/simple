# browser_engine: CSS `float`/`clear` layout produces no visible geometry (all-zero pixel counts)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** open
**Found:** 2026-07-20 (whole-suite triage campaign, test/01_unit shard)
**Area:** `src/lib/gc_async_mut/gpu/browser_engine/**` (contested GPU/browser-engine area;
related to `browser_engine_text_metrics_api_drift_2026-07-20.md` filed same shard)

## Symptom

`test/01_unit/lib/gc_async_mut/gpu/browser_engine/float_layout_spec.spl` fails
11 of 18 examples. Every failure is either:

- `expected 0 to be greater than 0` (a colored-pixel region count that should
  be positive comes back 0), or
- `expected 384 to equal 0` (a `display:none` box that should render nothing
  still occupies area)

Representative case (`describe "CSS float placement"`,
`it "float:right renders colored box at right edge"` and siblings):

```
val html = "<html><body ...><div style='width:40px;height:40px'>
  <div style='float:left;width:20px;height:20px;background:#ff0000'></div>
</div></body></html>"
val pixels = render_html_to_pixels_with_viewport(html, VW, VH).pixel_data
expect(_count_region_color(pixels, VW, 0, 0, 20, 20, 0xFFFF0000u32))
    .to_be_greater_than(0)
```

The rendered pixel buffer never contains the expected colored region for any
float-related layout (`float:left`, `float:right`, two floats side by side,
`clear:both`, `clear:left`, in-flow content narrowing beside a float,
`overflow:hidden`/`display:flow-root` height-enclosing a float, non-
overlapping left/right floats) — 11 distinct float/clear scenarios all
return 0 painted pixels in the expected region. One `display:none` case
paints 384 pixels where it should paint 0 (element should not render at
all). Only `float wraps to next line when container is too narrow` passes.

## Assessment

This is consistent with CSS `float`/`clear` positioning being unimplemented
(or a no-op) in the browser_engine layout pass — not a renamed API or a
migratable spec issue. All 11 failures share the identical "expected N > 0,
got 0" signature, i.e. floated boxes never get painted at their expected
offset. This sits in the same contested `gpu/browser_engine` module already
flagged this shard for `text_metrics_spec.spl` (missing `content_x`,
`warnings` fields, missing font-probe function) — likely reflects a
still-in-progress DrawIR/browser-engine layout feature area rather than a
regression.

## Minimal repro

```
SIMPLE_RUST_SEED_WARNING=0 timeout 90 \
  /home/ormastes/dev/pub/simple/bin/release/x86_64-unknown-linux-gnu/simple \
  test test/01_unit/lib/gc_async_mut/gpu/browser_engine/float_layout_spec.spl \
  --no-session-daemon
```

## Affected specs seen this shard

- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/float_layout_spec.spl`
  (11 of 18 examples)

## 2026-08-08 update (U3.7 `web_css_positioning_spec.spl`, REQ-WEB-CSS-007)

Confirmed independently via the Draw IR tree (not pixel counts) in
`test/03_system/gui/web_css/web_css_positioning_spec.spl`:

- `it "float: left takes a box out of flow with text wrap"` — two
  `float:left` siblings stack vertically (`y` offsets by height) instead of
  sitting side by side (`x` offset by width); a paragraph's text run
  following a float starts *below* the float (`y=37`) instead of wrapping
  *beside* it at the float's own top (`x=10, y=0`). RED-by-design, left RED.
- `it "clear moves a block below preceding content"` — because floated
  boxes never leave normal flow, a following block-level sibling already
  lands below a float with or without `clear` (both give `y=20` for a 20px
  float, whereas real CSS gives `y=0` without `clear` since block boxes
  ignore floats for their own flow position). `clear` therefore has no
  currently-observable effect, independent of this file's own float gap.
  RED-by-design, left RED — same root cause, not a separate bug.


## Triage 2026-12-12 (browser layout group, origin/main d8ca16bcbed)
Float/clear handling exists in `simple_web_html_layout_renderer_layout_engine.spl`
(64 float/clear references), but `float_layout_spec.spl` produced no verdict
within a 600 s timeout on the macOS host, so the 11 failing examples could not
be re-checked. Status: open, blocked on a runnable (time-bounded) spec lane.

## Re-check 2026-12-12 (browser2 layout group, macOS aarch64) — blocked on compiler redeploy
Profiled why the spec lane never produces a verdict on this host, using a
single-render probe (`render_html_to_pixels_with_viewport`, 96x16 blockquote
page, run from the repo root) instead of the whole spec:
- deployed `bin/simple` (Dec 7 build): source closure 433 files in ~10 s, then
  the `hir` phase alone takes ~490 s (`phase=hir ... done=433 elapsed_ms=489911`)
  before `main` runs; the render then fails with
  `unresolved method call: index_of (receiver kind text)` in the browser
  layout renderer — the two-arg `index_of(needle, start)` interpreter support
  landed in #16307 (`64f74b58b5d`) but is not in the deployed binary.
- Rust seed (`src/compiler_rust/target/release/simple`, Nov 14) cannot parse
  current stdlib (`src/lib/common/types.spl:23: expected As, found Newline`).
So no binary on this host can execute the browser engine today; the 400-900 s
"timeouts" are the HIR-phase cost plus this runtime error, not a layout hang.
Verification needs a redeployed compiler carrying #16307 (bootstrap — not run
here by instruction) and the ~490 s HIR cost for a 433-module closure is a
compiler-perf defect outside the browser layer. Status unchanged: open/blocked.
