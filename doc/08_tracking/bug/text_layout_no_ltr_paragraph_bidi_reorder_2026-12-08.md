# text_layout has no UAX #9 reorder for RTL runs inside an LTR paragraph (2026-12-08)

- **Status:** OPEN (spec intentionally RED)
- **Plan:** WP-06 / UAK-UI §5, §7.1 of
  `doc/03_plan/app/universal_platform/simple_universal_software_infrastructure_plan_2026-12-08.md`
- **Owner (ADR-008):** `src/lib/nogc_sync_mut/text_layout`

## Symptom

An English (LTR) paragraph containing a Hebrew word is shown in logical order:
`abc אבג def` stays `a b c ␠ א ב ג ␠ d e f`; UAX #9 (P2/P3 level 0, I1 level 1
for R, N2 level 0 for the spaces, L2 reversal) requires `abc` + `ג ב א` + `def`.

Reproducing spec (RED):
`test/01_unit/lib/nogc_sync_mut/text_layout/text_intl_layout_spec.spl:129`
("shows a Hebrew word inside English in right-to-left order") —
`expected abc אבג def to equal abc גבא def`.

## Cause

- The text_layout owner has no bidi resolver at all (no file under
  `src/lib/nogc_sync_mut/text_layout/` classifies bidi or reorders).
- The only reorder in the tree is the non-owner tier copy
  `src/lib/gc_async_mut/gpu/browser_engine/simple_web_bidi_text.spl:110`
  (`bidi_visual_text_for_style`), which returns the input unchanged whenever
  `direction_rtl` is false (line 111-112) and handles only RTL paragraphs
  (`bidi_visual_text_for_rtl`, line 125: one level, no explicit controls, no
  mirroring). ADR-008 forbids growing that tier, so it cannot be the fix.

## Unblock condition

A paragraph-level UAX #9 resolver lands in the owner
(`src/lib/nogc_sync_mut/text_layout/`), covering at least P2/P3, I1/I2, W1-W7,
N1/N2 and L2 over levels 0-2, with bidi classes reusing the R/AL/neutral
predicates now in `simple_web_bidi_text.spl:11-26` (moved down, not copied);
the browser engine then delegates to it. The spec scenario at line 129 is
repointed to the owner API and must go green with the same oracle. Do not
weaken the expected visual order.
