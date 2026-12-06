# Tiny GUI useful offscreen content — manual scenario companion

Executable specification: `test/01_unit/lib/tiny/gui_offscreen_useful_content_spec.spl`.

| Step | Observable oracle |
|---|---|
| Construct one button and manually write matching bounded commands | Background, button rectangle, monochrome glyph, END succeed |
| Rasterize 8 x 6 ARGB and transfer into memory presentation adapter | Begin/finish success; one frame; frame ID 1; 48 pixels; matching checksum |
| Inspect pixels | Background -16777216, button -65536, glyph -1, intervening button -65536 |
| Dispatch a synthetic click inside the button bounds | Success, target 0, changed true |

These commands are explicitly authored by the fixture; this does not verify automatic
widget-to-draw conversion, a desktop compositor, display scanout or OS input delivery.
The historical native equivalent passes. Integrated SSpec remains pending.
