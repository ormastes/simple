# Bundled variable fonts other than Nunito draw one weight only

**Bug ID:** `text_bundled_variable_fonts_default_weight_only_2026-12-23`
**Status:** closed (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-27
**File:** `src/lib/common/encoding/font_registry.spl`
**Reproducible by:** html text in Caveat, Roboto Slab or Noto Sans SC at font-weight 400 and 700
**Shard:** `doc/08_tracking/bug/db/text_bundled_variable_fonts_default_weight_only_2026-12-23.sdn`

## Description

A variable font file holds all weights, but we draw its default instance for every CSS weight. For Nunito this is
fixed by `sfnt_weight_instance`; `_selected_font_weight_applies` in the registry switches it on for Nunito only.
Asked for by name, the others still draw this weight, for normal and bold alike:

| Family | Axis (min, default, max) | Drawn |
|---|---|---|
| Noto Sans SC | 100, 100, 900 | 100, Thin: wrong for normal text too |
| Noto Serif SC | default 200 (from the registry; the file is not in this tree) | 200, ExtraLight: wrong for normal text too |
| Noto Sans Devanagari, Arabic, Bengali, Mono | 100, 400, 900 | 400, also for bold |
| Noto Serif Devanagari, Bengali | 100, 400, 900 | 400, also for bold |
| Noto Naskh Arabic, Caveat, Pixelify Sans | 400, 400, 700 | 400, also for bold |
| Roboto Slab | 100, 400, 900 | 400, also for bold |
| Noto Emoji | 300, 400, 700 | 400, also for bold |

Bungee and UnifrakturCook are static. Axis values were read from the files, the drawn weight from the code; no page
was rendered for this record. A family list that reaches an installed system font takes that font's own bold file and
is not affected.

## Why it is not simply switched on

- One instance of Noto Sans SC would be about the size of its file, 17.8 MB, per weight, and nothing on SimpleOS is
  freed. It needs glyphs instanced on demand instead of the whole font.
- Every family needs its own check against FreeType. The instancer matched FreeType for all of Noto Sans Mono in the
  Python model, the other files were not tried.
- Complex-script runs are shaped from the file by path (`_resolve_selected_shaped_glyph_run`); the shaper and the
  painter would have to use the same instance.
