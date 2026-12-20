# LSP publishDiagnostics dropped for a non-ASCII file path (2026-12-09)

**Status:** FIXED 2026-12-09 (WP-09 marker-shift lane). **Found by:** WP-09
review fixes (PR #15682).

## Symptom
`DiagnosticStore.replace_from_publish` / `diagnostics_store_with_publish`
stored zero diagnostics when the published URI's path contained non-ASCII
characters (`/tmp/wp09_dé/b_漢.spl`); the same publish for an ASCII path
stored one. The user saw no LSP problems for such files, silently.

## Cause (confirmed)
`src/lib/editor/services/diagnostics.spl` scanners looped `i < json.len()`
(code points) and indexed with `json[j:j + 1]` (code points, measured on the
seed: `"aé漢b"[1:3] == "é漢"`) but matched field markers with
`json.slice(i, json.byte_len())` and cut entries with `json.slice(a, b)` —
`slice()` is a BYTE slice (`"aé漢b".slice(1, 3) == "é"`). Any multi-byte
character before a field shifted the two units apart.

## Fix
One unit, code points, throughout: `_diag_at(json, i, marker)` compares
`json[i:i + marker.len()]`; entry/balanced extraction use `json[a:b]`.

## Specs
- Reproducer: `test/01_unit/lib/editor/services/lsp_publish_non_ascii_path_spec.spl`
  "stores the published diagnostic for a path holding é and 漢" (red before:
  `expected 0 to equal 1`).
- Generalization (same file): non-ASCII message before later fields, and
  code actions with non-ASCII titles. Byte-slice sabotage turns 3 of 4 red.
