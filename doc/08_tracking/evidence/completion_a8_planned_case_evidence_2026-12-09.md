# Frozen planned-case evidence: scoped native receipt

Completion plan A8/C5, `REQ-TRC-021`. Production projection previously skipped rows with missing attempt identity. The TestDB reader also emitted nothing for a frozen planned case without any recorded rows. A passing observed sibling could therefore incorrectly qualify the entire verifying spec. The repair records a nonpassing Pending marker with its exact frozen case identity, and orders it before real attempts within the same run but after older runs. It does not fabricate an attempt identity.

## Executed scope

- Source `4f2ad2c81223aec18fe2d07b9a2fb2db9dd43698`, `test/fixtures/traceability/planned_case_evidence/main.spl`; actual production `trace_passing_evidence_from_attempts_v1`.
- Producer: admitted attempt-six Stage 2 SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`. This is not a qualified installed SDK.
- Command: `native-build --source src/lib --entry test/fixtures/traceability/planned_case_evidence/main.spl --entry-closure --runtime-bundle core-c-bootstrap --threads 2`, then execute the published diagnostic. Build and execution exit 0.
- Executable SHA-256 `a37f0faba790cd9d38a1c048545132229ca64b7983c4af9b757a566a5f480b2a`; build log `a47bde7564a06593f237a43e555c05037925087f9a594330e8c7ebde2da25324`; run log `923e4f052163796341f1bcef7432bf407036deade3daf96f82f1322162bfdd7b`.
- Actual assertions: unstarted sibling does not qualify; later recovery qualifies; later planned-only case supersedes old pass; actual same-run attempt wins independent of input order; stale snapshot does not affect current evidence. Output: `PASS frozen planned case evidence: sibling, recovery, later pending, same-run attempt, stale snapshot`.

The source and these fixture bytes were identical in rebased tree `e21bee139ea` (release base `2e30f2d61443cffeeb063589a743db0cbb736624`). The direct projection fixture constructs rows in memory; it does **not** certify TestDB ingestion, browser Caret, or full SSpec execution. The persisted loader regression in `test/01_unit/app/traceability/query_evidence_testdb_spec.spl` and standalone `test/fixtures/traceability/planned_case_testdb/main.spl` retain the separate exact identity checks. No runtime verdict for those is claimed by this receipt.

## Persisted loader diagnostic (first run, not qualified)

Source `4919319f88dbed39f6a12aa75d288386df773c25`, same producer, entry `test/fixtures/traceability/planned_case_testdb/main.spl`. Native build exit 0, execution exit **9** (`FAIL real attempt identity or outcome`), after checking that two observations existed and that the row named `adds` passed common-field checks. The early return does not establish the second row’s case name or the execution of pending-field assertions. Binary SHA-256 `89bd5f52fd29117fbba1738fafec4eda6ea6a5b5c661802ad643e90d4a356f20`; build log `d9105aab49508637df03d6ea23cde08f6f613041a73bb3427098725bdaa824c8`; run log `335483d76f24cb7ecf422cb70efd2312b7dd350cd69f1f1619338885a8c5340e`. This grouped assertion does not identify which actual field or comparison failed. A subsequent diagnostic separates recorded case ID, attempt ordinal, status, qualification and enum comparison, and includes Astra's reviewed fixture-owned seal-sidecar cleanup. Retain the failure, do not promote the persisted path to PASS.
