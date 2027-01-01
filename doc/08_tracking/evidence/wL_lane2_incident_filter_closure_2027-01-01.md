# Wave L Lane 2 Evidence — Incident Worker Text Filter Gaps Closure (`2027-01-01`)

- **Bug ID:** `incident_worker_text_filter_gaps_2026-12-31` (`P3`)
- **Transition:** `open -> closed` (`allowed_common_global`, `applicability=common`, `confidence=reviewed`)
- **Base commit:** `18c5014760` (`origin/release/1.0.0`)
- **Admitted Stage-2 LLVM binary:** `build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple` (`source_sha=6082bb045e`, `sha256=8174f449...`)
- **Reproducer spec:** `test/01_unit/lib/common/visible_text_mask_spec.spl` (11/11 PASS)
- **Prevention spec:** `test/01_unit/lib/common/incident_outbox_github_spec.spl` (8/8 PASS; plus `test/01_unit/app/incident_report/github_worker_spec.spl` 19/19 PASS and `test/01_unit/lib/common/redaction_secret_mask_spec.spl` 4/4 PASS)

## Verification of All Three Reported Gaps

1. **`U+1BCA0`..`U+1BCA3` stripped from published text:**
   - Implemented in `src/lib/common/redaction/visible_text_v1.spl:37` (`_is_hidden`: `(code >= 0x1BCA0 and code <= 0x1BCA3)`).
   - Verified in `visible_text_mask_spec.spl:20` and live Stage-2 LLVM native probe (`visible_mask_v1("a\u{1BCA0}b\u{1BCA1}c\u{1BCA2}d\u{1BCA3}e") == "abcde"` and stripped from `github_plan_publication_v1` `title` and `normalized_frames`).
2. **Secret split over two summary or evidence lines withheld:**
   - Implemented in `src/lib/common/redaction/visible_text_v1.spl` (`_mask_pieces` + `secret_over_members_cuts_v1`) and wired into `src/lib/common/incident/github_adapter_v1.spl` (`visible_mask_v1` for summary, `visible_mask_fields_v1` for normalized frames and evidence lines).
   - Verified in `visible_text_mask_spec.spl:24-40`, `incident_outbox_github_spec.spl:358-368`, `github_worker_spec.spl:504-520`, and live Stage-2 LLVM native probe (`env ghp_...\n...` -> `[REDACTED LINE]`; `["Build: ghp_...", "Target: ..."]` -> `["[REDACTED LINE]", "[REDACTED LINE]"]`; end-to-end `github_plan_publication_v1` draft contains zero leaked halves).
3. **Text split into >16 pieces not over-redacted:**
   - Implemented in `src/lib/common/redaction/secret_mask_v1.spl:534` (`secret_over_joins_v1`) and `visible_text_v1.spl` (constant scan count independent of piece count).
   - Verified in `visible_text_mask_spec.spl:48-57` (40 and 400 pieces preserved intact while hidden secrets across pieces are still redacted) and live Stage-2 LLVM native probe (`"ok\u{FE0F} go ".repeat(40)` -> `"ok go ".repeat(40)` while appending a split token returns `[REDACTED LINE]`).

## Verification Matrix (`2027-01-01`, `linux_x86_64`)

| Check | Result |
|---|---|
| `test/01_unit/lib/common/visible_text_mask_spec.spl` | PASS 11/11 |
| `test/01_unit/lib/common/incident_outbox_github_spec.spl` | PASS 8/8 |
| `test/01_unit/app/incident_report/github_worker_spec.spl` | PASS 19/19 |
| `test/01_unit/lib/common/redaction_secret_mask_spec.spl` | PASS 4/4 |
| Stage-2 `check` (`visible_text_v1.spl`, `github_adapter_v1.spl`, `github_worker.spl`) | PASS (`INCIDENT_S2_CHECK_RC=0`, 3 file(s)) |
| Stage-2 LLVM `native-build` + run (`probe_incident_filter.spl`, 6 modules) | PASS (`INCIDENT_S2_PROBE_DONE checks=6 fails=0`) |
