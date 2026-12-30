# Terminal emulator (std.common.term)

One terminal screen for every program that shows a terminal: the SimpleOS
terminal, smux, and anything that replays or captures terminal output.

## Where

- `src/lib/common/term/cell.spl`: one cell as two integers (glyph, style); colours, attributes, widths.
- `src/lib/common/term/grid.spl`: `CellGrid`, rows as slots in a ring, alternate screen, scrollback, dirty ranges.
- `src/lib/common/term/screen.spl`: `TerminalScreen`, the parser and the cursor: `feed(bytes, from, n)`, `resize`, `title()`, `reply`.
- `src/lib/common/term/keys.spl`: keys and pasted text as the bytes a program expects.
- `src/lib/common/term/painter.spl`: runs of cells that changed since the last frame.
- `src/lib/common/term/emulator.spl`: the older, smaller emulator (`term_feed`, `TermScreen`). It stays as it is and is deprecated: no new user, no change of behaviour. Its `ATTR_*` numbers differ from the screen's, which is why the screen's are named `CELL_ATTR_*`.
- Unit: `ui-toolkit` (`scripts/check/lib_unit_graph/unit_map.txt`, `dir any term`), because cell widths come from `common/layout/text_metrics`.

## Proof

- `test/01_unit/lib/common/term/term_replay_spec.spl` feeds what bash, vim, less, top, htop and tmux wrote to an 80x24 terminal (`test/fixtures/terminal/*.raw`) in small uneven pieces and compares rows, cursor and colours with what tmux drew (`.txt`, `.sgr`). `record.shs` there makes the recordings.
- `term_hostile_spec.spl`: limits on parameters, titles, replies; broken UTF-8.
- `term_join_spec.spl`: rows the terminal broke itself, scrollback as cells.

## Traps

- The recordings are bytes, CR LF included (`top.raw`). `.gitattributes` marks the folder `-text`; without that line git changes them on commit and the replay fails.
- `TerminalScreen` holds arrays: keep one and feed it; do not copy it per call.
- Answers to the host wait in the screen until the owner takes them with `take_reply()` (or, to make no list, reads `reply[0 .. reply_len]` and sets `reply_len` to 0). They are bounded (`SCREEN_MAX_REPLY`), so a flood of questions costs nothing.
- `row_joined` is not re-flowed by a resize: the mark stays where the line was broken.
- A new import in these files can make a back edge in the unit graph: run `sh scripts/check/check-lib-unit-graph.shs` and look for `term/`.

## Rules found in review (2026-12-24)

- `row_joined` holds only while the row still ends where the terminal broke it: an erase or delete at the row's end, an insert, and a line feed of the program end it. A change of the grid that moves a row's last cell must clear `slot_joined`.
- A restored cursor (ESC 8) with origin mode is clamped to the scroll region; a report counts from the region's top and must never go below 1.
- `glyph_at`, `style_at`, `row_text` and the `history_*` reads answer a blank, the default style or "" outside the screen.
- The parser state names (`PARSE_*`) are private; `mid_sequence()` says whether a sequence is still open. The server controls it: an unterminated `ESC P` keeps it true for ever, so nobody may wait for it to become false.
- `row_joined` and moving lines: `grid.scroll_up` and `scroll_down` clear the mark of the row above the part that moves, `scroll_down` also of the row that ends up last; the screen clears the mark of the region's last row before a scroll the program asked for (`CSI S`, `CSI M`). The wrap's own scroll keeps it: there the next row IS the continuation. A line feed clears a mark only on the region's last row, where it scrolls that row away from its continuation; writing a row's last cell does, and the wrap that may follow sets it again. Known limits: the newest scrollback line keeps its mark when screen row 0 is replaced by insert or delete line, and a wrap on the last row below a scroll region marks a row that nothing follows.
- Scrollback is at most `GRID_MAX_SCROLLBACK` = 10,000 lines: 16 bytes per column and line, 41 MB at 256 columns.
- Anything a few bytes can ask for the whole screen (ESC # 8, erase) goes through a span fill per row, never a loop per cell.
- Unit manifests: `gen-lib-unit-manifests.shs` cannot run on release today (unmapped files of other changes), so `common/term` was moved from `core/simple.sdn` to `ui-toolkit/simple.sdn` by hand, at its sorted place.
