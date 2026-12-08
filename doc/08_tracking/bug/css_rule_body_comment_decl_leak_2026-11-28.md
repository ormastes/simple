# CSS declarations inside `/* */` rule-body comments leak into the cascade
## Registered 2026-11-28 by p3sweep5 lane (found while closing html_css_rendering_inventory_lexical_false_pass_2026-09-05)

**Status:** FIXED (2026-12-08 ARM64 — shared `css_strip_comments` extracted to `simple_web_html_layout_renderer_foundation_values.spl` and wired into `style_block_parse.spl` and `dom_bridge.spl`; pinned by `css_style_block_cascade_spec.spl` 34/34 and `style_block_parse_malformed_spec.spl` 42/42)
**Severity:** P3
**Lane observed:** Windows x86_64, tree-built seed

## Symptom

Declarations inside a `/* */` comment leak into the cascade when they
follow a `;` inside a rule body:

```css
.box{/* background-color:#d04060;width:40px;height:20px */}
```

applies `width:40px; height:20px` but NOT `background-color` — a naive `;`
split means only the first token of the commented run carries the `/*`
prefix, so the rest parse as live declarations. Top-level commented-out
rules (whole rule inside the comment) are correctly inert.

## Impact

Any stylesheet that comments out a declaration run mid-rule silently keeps
part of the commented declarations active — a real-page styling corruption
that no lexical check catches (the parent bug's oracle caught it
behaviorally).

## Root cause direction

The CSS rule-body parser splits declarations on `;` before (or without)
stripping `/* ... */` spans; comment stripping must happen on the raw rule
body before any `;` tokenization.

## Acceptance

The example rule applies NONE of the three commented declarations; a
regression spec pins the shape (commented declaration runs at rule-body
start and mid-body, plus top-level commented rules staying inert).

## Verification 2026-12-03 (p3-fix-pending-verify) — reopened

On seed `simple-local-20261203-lazyjit.exe`, sha256 `cf0d2f04421ae6088d54378551e643f22d52d13f455df31e9601652521557c03` (seed-rev `ba442333446`), release/1.0.0 `db894161b67`, Windows x86_64:

- `test/01_unit/browser_engine/css_rule_body_comment_chrome159_spec.spl`:
  `outcome=OK executed=9 passed=9 failed=0`. The renderer-core path
  (`_css_strip_comments` in `simple_web_html_layout_renderer_core_css_rules.spl`) is fixed.
- The second rule-body path still leaks. A probe that calls
  `std.gc_async_mut.gpu.browser_engine.style_block_parse.parse_css_rules` on the
  example above (`<seed> run`, `SIMPLE_LIB=src`) prints:

  ```
  rules=1
  selector=.box decls=3
    decl /* background-color=#d04060
    decl width=40px
    decl height=20px */
  ```

  `parse_css_rules` (`style_block_parse.spl:366-368`, reached from
  `style_block.process_style_blocks`) passes the raw rule body to
  `parse_declarations`, which splits on `;` without stripping comments. The
  `sb_strip_comments` from the reverted first fix is not at tip, and
  `src/app/ui.browser/dom_bridge.spl` has its own `parse_declarations`.
- The acceptance criterion is not met on this path, so the status is back to `open`.
  There is still no distinct prevention spec for `check-bug-close-evidence.shs`.

## Fix and Verification 2026-12-08 (ARM64)

- Extracted `css_strip_comments` into `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation_values.spl` (re-exported via `simple_web_html_layout_renderer_foundation.spl`, reused by `simple_web_html_layout_renderer_core_css_rules.spl` without duplication).
- Wired `css_strip_comments` into `src/lib/gc_async_mut/gpu/browser_engine/style_block_parse.spl` (`extract_keyframes`, `parse_css_rules`, `parse_declarations`) and `src/app/ui.browser/dom_bridge.spl` (`DomBridge.parse_css_rules`, `parse_declarations`).
- Verified post-edit on ARM64 (`bin/local/simple --mode=interpreter`):
  - `test/01_unit/browser_engine/css_style_block_cascade_spec.spl`: `34 total, 34 passed, 0 failed` (`AC-33` covers `.box{/* background-color:#d04060;width:40px;height:20px */}`, mid-body comments, and inline `style` comments).
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/style_block_parse_malformed_spec.spl`: `42 total, 42 passed, 0 failed` (covers `parse_css_rules` / `parse_declarations` comment stripping, braces inside comments, strings, escaped quotes, `url(...)`).
  - `test/01_unit/browser_engine/css_rule_body_comment_chrome159_spec.spl`: `9 total, 9 passed, 0 failed`.
- `close_evidence reproducer=test/01_unit/browser_engine/css_style_block_cascade_spec.spl prevention=test/01_unit/lib/gc_async_mut/gpu/browser_engine/style_block_parse_malformed_spec.spl`
