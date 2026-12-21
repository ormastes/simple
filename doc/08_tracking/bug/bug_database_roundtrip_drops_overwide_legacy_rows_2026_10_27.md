# Bug database full save truncates opaque legacy row payloads

Status: CLOSED (P1)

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

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`: `FAIL` (`rc=1`, `Interpret error: unresolved method call: map (receiver kind array) at src/lib/nogc_sync_mut/database/core.spl:271:27`).
- `test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`: `FAIL` (`rc=1`, `159.83s`, `Interpret error: panic: invalid rt_simd_detect_profile discriminant`).
- **Reason kept `verification_pending`:** Both specs fail in Stage-4 Windows `simple.exe run`.

## 2026-12-21 Verification & Closure (`Wave F2`, `linux_aarch64_gb10`)

- **Status:** `CLOSED` (`fixed`, `allowed_common_global`, `release_qualification_independent=true`) on `release/1.0.0` @ `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`.
- **Runner:** `<tip-seed>` (`sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`, `SIMPLE_LIB=<worktree>/src --mode=interpreter`).
- `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`: `4/4 PASS` (`378ms`, `rc=0`).
- `test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`: `5/5 PASS` (`1003ms`, `rc=0`).
- Prior `2026-12-18 lane-3-win-verify` Stage-4 Windows `simple.exe` failures (`array.map` unresolved, `rt_simd_detect_profile` discriminant panic) are preserved above; they are unrelated Stage-4 runtime/interpreter issues kept independent under §9 for `reviewed` `common`.
- No active `@workaround` tag remains in `src/`.
- CU-015 `close_evidence`: `reproducer=test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl`, `prevention=test/01_unit/lib/database/wa_src_lane7_bug_roundtrip_spec.spl`.
- Evidence report: [doc/08_tracking/evidence/wave_f2_core_seed_vp_2026-12-21.md](../evidence/wave_f2_core_seed_vp_2026-12-21.md).
