# Pixels of an evicted SVG picture are never given back

**Bug ID:** `web_svg_picture_cache_keeps_evicted_pixels_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/svg_data_image.spl`
**Reproducible by:** resize an element with an SVG background through more sizes than the cache holds
**Shard:** `doc/08_tracking/bug/db/web_svg_picture_cache_keeps_evicted_pixels_2026-12-23.sdn`

## Description

`_svg_cache_store` drops the oldest pictures when 64 pictures or 4194304 pixels are exceeded. It only forgets them: a
compiled program has no garbage collection, and nothing releases the pixel array. A page that shows the same icon in
ever new sizes, for example while a window is resized, therefore grows by one array per size. Read from the code; the
growth was not measured.

The working memory of drawing itself is released (see `svg_render_memory_spec`).

## Open

Release the pixels when a picture is dropped. That is only safe when no painter still holds the picture that
`svg_data_image_resolve` returned, so the rule who may hold it, and for how long, has to be written down first. On
SimpleOS, with its fixed heap, this matters more than on a desktop.

## Also open: a smaller rest per draw

After the working arrays are released, private memory still grows per uncached draw by about 12 MB at 1400 px, 8 MB at
512 px and 0.3 MB for a 48 px icon (20 draws, rc.71 native, Windows; before the release 164, 33 and 0.7 MB). Array
buffers account for 3680 bytes of it. The likely rest is the small objects made per edge, which the array counter does
not see; that was not proven. A picture drawn again at the same size comes from the cache and costs nothing.
