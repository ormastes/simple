# cs live mouse layout: composer rect overlaps the last painted pane row

- **Id:** cs_composer_rect_overlaps_last_painted_row_2026-12-16
- **Severity:** P3
- **Status:** open
- **Found by:** lane T3 (cs header/remote rows), 2026-12-16

## Symptom

`_cs_live_layout_snapshot` (`src/app/llm_caret/cs_main.spl`) sets
`composer_h = 3`, but the frame paints only a help bar and the input line below
the body (2 rows). The composer rect therefore covers the last body row, and
the router lets the composer win a Press (`workbench/mouse_router.spl`), so a
click on that last pane/roster row never reaches the terminal or roster.

## Fix direction

Size the composer rect from the renderer's chrome rows (help bar is not
composer) or derive it from `CS_CHROME_ROWS`; pin with a cs_main_spec example
clicking the last painted body row.
