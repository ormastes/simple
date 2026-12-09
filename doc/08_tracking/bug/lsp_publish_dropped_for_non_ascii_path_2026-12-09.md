# LSP publishDiagnostics dropped for a non-ASCII file path (2026-12-09)

**Status:** open. **Found by:** WP-09 review fixes (PR #15682).

## Symptom
`DiagnosticStore.replace_from_publish` / `diagnostics_store_with_publish`
store zero diagnostics when the published URI's path contains non-ASCII
characters (`/tmp/wp09_dé/b_漢.spl`); the same publish for an ASCII path
stores one. The user sees no LSP problems for such files, silently.

## Cause
`src/lib/editor/services/diagnostics.spl` `_diag_find_diagnostics_array`
(~line 217) and the sibling scanners (`_diag_find_array_start`,
`_diag_split_array_entries`, `_diag_extract_balanced`) loop `i < json.len()`
(code points) while indexing with `json.slice(i, json.byte_len())` /
`json[j:j + 1]` (byte offsets). Any multi-byte character before the
`"diagnostics"` key shifts the two units apart.

## Reproducer
`test/01_unit/lib/editor/services/lsp_publish_non_ascii_path_spec.spl`
(`@tag:in-development`; the ASCII control passes, the non-ASCII case fails).

## Unblock condition
Rewrite the scanners in one offset unit (bytes throughout, or `chars()`
iteration throughout); then drop the in-development tag.
