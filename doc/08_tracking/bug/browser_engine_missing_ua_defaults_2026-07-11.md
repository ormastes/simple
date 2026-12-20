# browser_engine: missing UA defaults (h4/h5/h6, blockquote, pre, form/fieldset/dl/etc.)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: open
- Area: `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer.spl`
- Found: 2026-07-11 (senior code review)

## Summary
`tag_defaults` provides UA (user-agent) stylesheet defaults for h1–h3, p, body,
input, button, a, ul/ol, and a generic block list. Missing: h4/h5/h6 render at
inherited 16px, non-bold, no margins (should be 16px/13px/11px bold with 0.67em
margins per HTML standard). Blockquote lacks 40px inline-margins. Pre lacks
monospace/white-space:pre defaults. Form, fieldset, dl/dt/dd, figure/figcaption,
address, details/summary, article/aside/main, caption/thead/tbody/tfoot are
unlisted (block display works via inheritance, but no spacing/typography
defaults).

This is NOT the background-collapse bug (which affects only children of
genuinely inline parents). This is missing spacing/typography defaults vs the
HTML standard UA stylesheet.

## Repro (minimal)
```html
<html><body style="margin:0">
  <h4>x</h4>
</body></html>
```
Render at 200x120 via `simple_web_layout_render_html_software_pixels`. Chrome
renders `<h4>` bold at 1em (16px) with 0.67em top/bottom margins. The Simple
engine renders it as plain text, identical to `<div>x</div>`, because tag_defaults
skips h4 (no is_heading call).

## Root cause
`tag_defaults` has hardcoded branches for h1, h2, h3 but no h4–h6 handling.
A helper `is_heading(tag)` exists (~line 1807) but is never called. Missing
tags fall through to the generic block-list branch (line 3951), which sets
only display:block, leaving font-size, bold, and margins at inherited defaults
(0, false). Similar gaps for blockquote (no 40px margin-inline), pre (no
monospace or white-space:pre), and semantic block tags (form, fieldset, etc.)
that need only display:block but are missing anyway.

## Suggested fix
Extend `tag_defaults` branches:
- h4–h6: wire `is_heading` check (sizes 16/13/11, bold=true, margins 0.67em ≈ 10/8/7px).
- blockquote: add margin-inline 40.
- pre: set white_space_nowrap=true (if pre currently gets default white-space behavior, note it; verify against white_space_nowrap field in Style).
- form, fieldset, dl/dt/dd, figure/figcaption, address, details/summary, article/aside/main, caption, thead/tbody/tfoot: optionally add to generic block list if spacing defaults are needed; skip if display:block inheritance is sufficient.

## Related, already fixed
None in this session.

## Resolution (2026-07-17)

PARTIALLY FIXED (haiku fix lane F2, opus-reviewed APPROVE): h4/h5/h6 UA default branches added to tag_defaults (16/13/11px, bold, symmetric margins). The doc's remaining wishlist items are NOT covered by this change.

## Resolution (2026-11-09, p3-browser sweep)

FIXED with executed evidence. `tag_defaults` carries h4/h5/h6 (16/13/11px,
bold, margins), blockquote/figure (40px inline), pre (monospace +
white-space:pre), fieldset, dl/dd etc. — re-verified by c0a0ce86b5c and
confirmed again this sweep via computed-style probes (h4 font_size=16,
h5=13, pre white_space_nowrap=true). The one live defect was downstream:
Draw-IR text emission used `text_trimmed` for pre/nowrap runs, so `<pre>`
drew its text at the left edge of a box sized for the preserved whitespace;
fixed in simple_web_html_layout_renderer_paint_layout.spl (emit
`text_data` when white_space_nowrap). `browser_renderer_ua_defaults_spec`
2/2 PASS on the seed interpreter. Adjacent finding: bold is computed but
not rasterized engine-wide (inline font-weight:bold is pixel-identical to
normal in both lanes) — needs the font/text raster lane, separate row.


## Triage 2026-12-12 (browser layout group, origin/main d8ca16bcbed)
Code inspection: `tag_defaults` in `simple_web_html_layout_renderer_declarations.spl`
now has explicit h4/h5/h6 (bold, 1em/0.83em/0.67em, Chrome margins), dl/dd,
blockquote/figure, pre (monospace + white-space:pre), fieldset and address
branches, so the reported root cause is addressed in source. Runtime
verification is NOT done: `bin/simple test .../browser_renderer_ua_defaults_spec.spl`
produced no verdict within a 600 s timeout on the macOS host (interpreter route).
Status stays open (fix present, unverified) until that spec reports PASS.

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
