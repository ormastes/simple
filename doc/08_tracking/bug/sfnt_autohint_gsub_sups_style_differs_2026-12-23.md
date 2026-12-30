# Autohinter: glyphs reached only through `sups` get another style than in FreeType

- **Status:** OPEN (found 2026-12-23, SimpleOS theme lane)
- **Severity:** P3. Only glyphs without a code point, selected by glyph index, in LCD (light) hinting.
- **Component:** `src/lib/common/encoding/sfnt_glyf.spl`, `_af_gsub_claim_style_coverage`
- **Not caused by** the missing imports of `AF_STYLE_LATB` and `AF_STYLE_LATP`: the
  values are the same with and without them.

## What happens

Lowest and highest outline point in 1/64 px, Bungee-Regular, by glyph index,
FT_LOAD_TARGET_LIGHT, FreeType 2.13.2 (built with HarfBuzz):

| Glyph | Size | FreeType | Ours |
|---|---|---|---|
| 1050 `one.sups` | 16 | 239 768 | 192 768 |
| 1050 `one.sups` | 24 | 359 1152 | 320 1088 |
| 1053 `four.sups` | 16 | 227 768 | 192 768 |
| 1053 `four.sups` | 24 | 341 1152 | 320 1088 |

For `onesuperior` (U+00B9), whose outline `one.sups` reuses, FreeType gives
192 768 and 320 1088. Ours are therefore FreeType's values for style `latp`.

## Cause

- FreeType gives `latb` and `latp` only through their code point ranges
  (`af_face_globals_compute_style_coverage`).
- Glyphs reached through `subs` or `sups` get the styles `latn_subs` and
  `latn_sups`, but only if the feature substitutes at least one character of the
  blue strings of `latn` (`af_shaper_get_coverage`). Otherwise that style is
  skipped and the glyphs end up in plain `latn`.
- Bungee's `sups` substitutes no such character, so FreeType uses `latn`. Our
  claim step always uses `latb` and `latp`.

Measured with rc.71 (native, local compiler patches): with `latn` in place of
`latb` and `latp` in the claim list, all four rows above equal FreeType, and so
do eight values of Nunito-Medium.

## Reach

Fonts under `assets/fonts` with such glyphs and no code point for them:

| Font | Blue characters substituted | Style in FreeType |
|---|---|---|
| Bungee-Regular (`sups`) | none | `latn` |
| Nunito-Medium (`subs`, `sups`) | none | `latn`; our values are equal in either style |
| NotoSansMono-Regular (`subs`, `sups`) | h k n p s; n | `latn_subs`, `latn_sups`; not compared |

The themes' variable Nunito has every subscript and superscript glyph in its cmap
and is not affected. Whether the browsers we compare with build FreeType with
HarfBuzz was not checked.

## Fix and test

Use `latn` when the feature substitutes no blue character. When it does, the two
feature styles need zones of their own. Failing test first: the four Bungee rows,
and FreeType values for Noto Sans Mono, next to
`test/01_unit/lib/common/encoding/sfnt_af_gsub_sub_super_style_spec.spl`.
