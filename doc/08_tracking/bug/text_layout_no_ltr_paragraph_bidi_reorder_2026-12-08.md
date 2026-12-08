# text_layout has no UAX #9 reorder for RTL runs inside an LTR paragraph (2026-12-08)

- **Status:** RESOLVED 2026-12-08 (branch `work/wp06-bidi-resolver-20261208`, stacked on #15535)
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

## Resolution (2026-12-08)

- New owner module `src/lib/nogc_sync_mut/text_layout/text_bidi.spl`: range-table
  bidi classes (L R AL EN ES ET AN CS NSM BN B S WS ON; limits in its header),
  P2/P3 or explicit paragraph level, W1-W7, N1-N2, I1-I2, L1 per line, L2 over
  grapheme clusters (marks stay after their base). No X1-X10, N0 or L4.
  Visual order API: `text_bidi_line_visual_order` / `text_bidi_visual_order`
  (logical indices per line), `text_bidi_visual_text`.
- `bidi_cp_is_rtl` moved down (`text_bidi_cp_is_rtl`; the browser predicate
  delegates). `bidi_visual_text_for_style` now reorders LTR paragraphs through
  the owner (an LTR override keeps logical order) and `bidi_visual_text_for_rtl`
  delegates at level 1 — the browser tier no longer has its own resolver.
- Reproducing scenario (`text_intl_layout_spec.spl`, "shows a Hebrew word
  inside English in right-to-left order") is green with the unchanged oracle,
  both through the browser entry and through `text_bidi_visual_text`.
  Generalisation scenarios in the same file: RTL paragraph with English,
  digits inside Hebrew, neutral between opposite strong types (both
  paragraph levels), NSM takes the previous class.

Evidence (seed `src/compiler_rust/target/bootstrap/simple run`):

- `text_intl_layout_spec.spl`: `outcome=OK executed=13 passed=13 failed=0`.
- Sabotage (L2 loop disabled): `outcome=ERROR passed=9 failed=4`; restored.
- Browser: `direction_rtl_bidi_order_chrome159` 7/7, `rtl_dir_attr_align_start_chrome159`
  8/8, `rtl_run_pen_phase_chrome159` 5/5, `non_ascii_byte_index_helpers` 11/11,
  `lib/blink/inline_text_spec` 41/41. `bdo_bidi_override_chrome159` 11/13 —
  the same two failures (AC-4 `expected 1 to equal 0`, AC-13 `expected 3247 to
  equal 0`) reproduce with the pre-change browser file, so they are pre-existing.
