# svim PieceTable splits multibyte UTF-8 code points (2026-12-08)

Status: FIXED in the same change that registers `text_rope` as owned.

## Defect
`src/app/svim/_SvimCore/model.spl` `PieceTable` measures pieces with
`text.len()` (character count) but `_svim_piece_slice`
(`src/app/svim/_SvimCore/text_ops.spl:70`) cut them with `text.slice(a, b)`,
which is byte-indexed. Any non-ASCII content was truncated or split mid code
point. Observed on the seed (`src/compiler_rust/target/bootstrap/simple run`):

- `PieceTable.from_text("añb").to_text()` -> `"añ"` (expected `"añb"`)
- insert " ✓" at 5 into "héllo wörld" -> `"héll �o wör"`

Probe: `"añb".len() == 3`, `byte_len() == 4`, `slice(0,3) == "añ"`,
`"añb日c"[1:4] == "ñb日"`.

## Fix
`_svim_piece_slice` slices with `[a:b]` (character-indexed), matching the
character offsets used by `len()`, `insert`, `delete` and
`_svim_compute_line_starts` (`char_at`).

## Specs
- Reproducing: `test/01_unit/app/svim/text_rope_piece_table_spec.spl`
  "leaves text unchanged when a delete lies entirely out of range"
  (fails on the unfixed code with `expected añ to equal añb`).
- Generalization (insert, cross-piece delete, line index on multibyte text):
  the other three cases of the same spec; all four failed before the fix.

## Adjacent, not fixed here
`src/lib/editor/buffer/piece_table.spl` (flat-text "PieceTable", line/col API)
mixes `.len()` with `.slice(col, byte_len())` in `insert`/`delete`, the same
unit mix for multibyte columns.
