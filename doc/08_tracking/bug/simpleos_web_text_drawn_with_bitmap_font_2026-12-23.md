# SimpleOS: page text is drawn with the block font

Status: open. Seen in frames of the x86_64 desktop code run as a host process
on 2026-12-23. Not seen in the guest yet, because window content was rejected
in all earlier boots.

## What happens

Window titles use Noto Sans Mono. Page text inside the windows is drawn with the
5x7 block font, also at heading size.

## Cause

`_pgt_read_blob` in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_gradients_text.spl`
reads the font from its asset path with `browser_file_read_bytes`. SimpleOS has
no file at that path. `ttf_available` is then false and the painter uses the
block font. `simple_web_html_layout_renderer_paint_primitives.spl` has a second
copy of this loader.

The desktop has registered the same fonts as bytes
(`font_renderer_register_selected_bytes`), and text measurement uses them. So
text is measured with one font and painted with another.

## Fix

When `font_renderer_registered_selected_bytes_only()` is true, the painter takes
the bytes from the font registry.

## Test

With only registered bytes allowed and no font file readable, `ttf_available`
is true for a registered font, and the painted text differs from the block font.
