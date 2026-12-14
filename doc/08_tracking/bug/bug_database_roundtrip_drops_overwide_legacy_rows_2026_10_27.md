# Bug database full save truncates opaque legacy row payloads

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

Canonical ID: `bug_database_roundtrip_drops_overwide_legacy_rows_2026_10_27`. Status: open. Owner: canonical BugDatabase. Created: 2026-10-27.

The canonical registry contains legacy rows with more fields than their declared table schema. The generic table parser and full save do not preserve every overwide legacy row payload, so a complete BugDatabase.save round trip can discard untouched records or fields. The domain append-only API serializes only new records and preserves the complete original body byte for byte apart from inserted canonical rows.

## Evidence

Read-only baseline audit found eleven versus ten fields at lines2452,2453,2463 and additional overwide rows. No real registry write or generic regeneration was performed. Append-only native copy qualification and independent byte preservation must pass before actual registration.

## Removal condition

Retire the legacy append compatibility path only after all legacy rows are repaired by their owners or the canonical serializer losslessly retains opaque fields, and a complete scratch round trip preserves every original payload byte and record. Never normalize or truncate records merely to enable registration.

**Revalidated 2026-11-02: still plausible because Canonical ID: bug_database_roundtrip_drops_overwide_legacy_rows_2026_10_27. Status: open. Owner: canonical BugDatabase. Created: 2026-10-27; no merged fix commit with a passing regression is cited in this doc.**

## Fix (2026-11-13) — in-place updates keep the opaque tail

`e50b9de79e2` (on release/1.0.0) already keeps an overwide row's extra raw fields
as a hidden `__opaque_tail` on parse and writes them back in `SdnTable.to_sdn`, so
untouched rows round-trip. Remaining loss: `BugDatabase.update_bug` rebuilds the
row from typed fields (`bug_to_row_for_table`) and `SdnTable.update_row_checked` /
`update_row_if` replaced the row wholesale, dropping the tail of every updated
legacy row. Both now go through `sdn_row_keep_opaque_tail` (core.spl), which keeps
the current tail unless the replacement sets one. Not covered (by design): a status
move to a different table (`mark_deleted` + new row) — the tail is positional to the
old table's schema. Spec: `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`
case 4. `bug_db.sdn` data untouched.

## 2026-11-26 — WA-S7 Root-Fixed & Retired (`ROOT-FIXED+RETIRED`)

- Extended `sdn_row_keep_opaque_tail` / `sdn_opaque_tail_key` / `SdnTable.to_sdn`
  in `src/lib/nogc_sync_mut/database/core.spl` to preserve empty trailing opaque
  fields via `has_column`, and normalized `\r\n` -> `\n` in `SdnDatabase.load`.
- Updated `BugDatabase.update_bug` in `src/lib/nogc_sync_mut/database/bug.spl`
  via `_bug_preserve_opaque_fields` so same-table updates and same-schema
  cross-table moves (`bugs_active` <-> `bugs`) keep both `__opaque_tail` and
  extra declared legacy columns.
- Retired `# @workaround bug=bug_database_roundtrip_drops_overwide_legacy_rows_2026_10_27`
  from `append_open_bugs_preserving_legacy` (kept the method intact for existing
  callers/specs).
- Verified with `test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`
  and `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`.
