# SCV: invalid-UTF-8 fast-import/pack path lines collapse to "?" (possible silent file loss)

Date: 2026-12-19
Status: CLOSED (P3)
Found by: review of PR #18440 (src/compiler/80.driver/scv/core.spl scv_line_bytes_to_text)

Valid UTF-8 lines now decode exactly (#18440). When a line is NOT valid UTF-8,
the fallback maps every byte >= 0x80 on that line to "?". Two distinct
invalid-UTF-8 path names in one fast-import stream can therefore map to the
same path and one file is silently lost (the class #18440 fixed, now limited to
invalid input).

Fix direction: reject a path/command line that is not valid UTF-8 with an
ERROR instead of decoding it lossily (keep "?" only for diagnostic text), and
add a spec with two invalid-UTF-8 names. Related, pre-existing: git C-style
octal quoting (`"\303\251.txt"`, core.quotePath) is not decoded on import.

## Closure Evidence (2026-12-19)

- `src/compiler/80.driver/scv/core.spl`: added `scv_line_bytes_is_valid_utf8` and
  `scv_line_bytes_to_text_strict`, retaining `scv_line_bytes_to_text` only for
  diagnostic/display helpers.
- `src/compiler/80.driver/scv/fast_import_format.spl`: added `scv_fast_import_line_bytes`
  and `scv_fast_import_validate_stream_bytes`, and enforced strict UTF-8 rejection
  (`ERROR invalid UTF-8 in SCV path/command line`) on non-payload lines in
  `scv_fast_import_verify_commands_bytes` while skipping binary `data <n>` payloads.
- `src/compiler/80.driver/scv/pack.spl`: enforced strict UTF-8 validation on pack
  manifest, entry headers, and `trees` object payloads.
- `src/compiler/80.driver/scv/fast_import.spl` and `src/compiler/80.driver/scv/network_remote.spl`:
  validate fast-import streams via `scv_fast_import_validate_stream_bytes` before
  parsing/importing in `scv_import_git_fast_import` and `scv_network_pull` (without modifying frozen `src/app/scv/main.spl`).
- Verified on `SEED_TIP` (`--mode=interpreter`):
  - `test/01_unit/lib/scv/fast_import_invalid_utf8_reject_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/scv/fast_import_utf8_roundtrip_spec.spl`: 1/1 PASS
  - `test/01_unit/lib/scv/fast_import_format_byte_text_spec.spl`: 1/1 PASS
  - `test/01_unit/lib/scv/pack_byte_text_spec.spl`: 1/1 PASS
