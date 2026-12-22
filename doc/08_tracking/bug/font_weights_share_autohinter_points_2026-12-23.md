# Two weights of one variable font mixed inside a word

**Status:** change committed, not proven in the guest. Seen in a rehearsal of the
SimpleOS desktop, 2026-12-23. The code is shared, so host text is affected too.

## What happened

Text in Nunito at weight 400 had single bold letters, and headings at 700 had
single light ones. For each letter, the weight that drew it first won.

## Cause

`_af_active_font_map` in `src/lib/common/encoding/sfnt_glyf.spl` names a font by
its length, `head.checkSumAdjustment` and units per em, and keeps the prepared
points of each glyph under that name. `sfnt_weight_instance` copied the `head`
table unchanged, and all its fonts from one file are equally long. So all weights
had one name and shared the points.

## Change

`sfnt_weight_instance` writes the table checksums and `head.checkSumAdjustment`.
The examples "writes the checksums that tell two weights apart" and "draws each
weight as itself when two take turns" in `sfnt_weight_instance_spec.spl` guard it.

## Still open

- The name is still made of three numbers. Two different fonts with equal length,
  units per em and checksum field (for example 0 in both) would share it as well.
