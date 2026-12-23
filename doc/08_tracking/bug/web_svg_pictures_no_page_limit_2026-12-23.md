# No limit over all SVG pictures of a page

**Bug ID:** `web_svg_pictures_no_page_limit_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/svg_data_image.spl`
**Reproducible by:** a page with dozens of different `data:image/svg+xml` pictures, each just under the limits
**Shard:** `doc/08_tracking/bug/db/web_svg_pictures_no_page_limit_2026-12-23.sdn`

## Description

One picture is limited in source length, pixels to fill and edge rows (`SVG_MAX_SIZED_*` in
`src/lib/skia/feature/codec/svg_render.spl`). A refused or drawn picture is remembered, so it costs its time once.
Nothing limits the sum: a page with many different pictures just under the limits holds the first frame for the time
of all of them together. When they do not all fit into the cache (64 pictures, 4194304 pixels), they are drawn again on the
next frame.

## Open

A budget of work per frame over all pictures, with a defined end: the same pictures left out on every run and one
warning. No spec covers this yet.
