# The widget hit test does not know the scroll offset

Status: OPEN. P2.

`widget_hit_test` (`src/lib/common/ui/widget_hit.spl`) picks the widget under
a point from the rectangles of `compute_pixel_layout`
(`src/lib/common/ui/layout.spl`). The layout has no scroll offset in it: the
offset of a `scroll` widget is state of the widget store
(`widget_store_ops.spl`, `scroll_surface.spl`) and is applied when the
content is drawn. So after a scroll, a press goes to the widget that was at
that place before the scroll, not to the one drawn there.

Not run as a case here: read from the two files above. The case that shows
it: a `scroll` with more rows than fit, scrolled by one row, a press on the
first row drawn; expected the second row's action, got the first row's.

Met by the SimpleOS file window (ormastes/simple-os,
`apps/file_explorer/_FileExplorer/window_form.spl`), which for this reason
shows its entries in pages of eight with Earlier / Later instead of a
scrolling list.
