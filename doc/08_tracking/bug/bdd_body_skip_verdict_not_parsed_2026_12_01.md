# Explicit BDD body skips rejected by the parent result mapper

- **Status:** FIXED (P2)

The immutable8c campaign child for llvm_env_get_local_owner_native_spec exited0 with four skip-in-body events, an anchored zero-example/zero-failure BDD summary, and a terminal same-file verdict declaring at least4, executed4, skipped4, passed0, failed0, blocked0, dropped0. The parent recorded ERROR/failed1/no parseable summary. The original raw ERROR record is preserved, including in test fixture original-result.sdn; it is not rewritten or promoted to PASS.

## Cause and narrow repair

The existing parser excluded SPEC FILE VERDICT fields from loose count scraping, correctly preventing key/value digits being mistaken for summary counts. Its supported skipped-only helper recognized only canonical Results-family lines, leaving this actual BDD format unrecognized. The new private helper activates only for a claimed all-skipped BDD verdict and requires one same-file record, whole unsigned decimal fields with overflow rejection, one anchored BDD0/0 summary, positiveN skip events, executed=skipped=N, and a positive declared lower bound<=N. Unknown, duplicated, missing, malformed and contradictory fields/events are refused. Existing canonical/direct summary precedence remains unchanged; mixed passed/skipped files retain their normal parser path.

Transport, assert-ran, truncation, omission, semantic/crash and real failure/debt guards retain precedence. A result has zero passed andN skipped. Central classification and default/document presentation say SKIP, not PASS, without fabricating a feature gate, platform waiver or development tag. Skipped body examples are not added to the feature-gated file counter.

## Actual focused verification

Thirteen new criteria executed against the actual production mapper and outcome/presentation APIs on P1lazy5 build156d68b87ed07d900f0ee4b354a390bd026bf5f0, SHA2566a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b:13passed0failed, exit0,34.5seconds, peak279.9MiB process-tree RSS, minimum host free36275.9MiB, no guard termination. The physical executable fixture was inside the rebased checkout .simple/test; actual provider warnings resolve its src tree. No native/capability child or old skipped test case was replayed.

Controls cover the exact immutable4skip capture, declared1/executed4 dynamic expansion, nonzero/transport exits, truncation/error/crash evidence, empty/zero/no-verdict/no-BDD/no-events, malformed/overflow/unknown/duplicate/missing fields, mismatches, wrong path/multiple/later contradictory records, debt flags, canonical summary precedence and one-skip ANSI/CRLF. Actual presentation emits SKIP with0passes. Matching canonical generated manual and final blocker scan are recorded separately; no native production qualification is claimed.

Read-only snapshot classification remains2timeouts,7all-skip files carrying12skip examples,5failed-expectation files and1actual passing file among15available receipts of a requested maximum24. It is derived triage, not mutation of old execution receipts. The live8c parent/source were untouched. Source and raw provenance artifacts reside under common build/verify/windows-whole-tests-20261130/whole-policy-ready/all-skip-parser-triage. Fixing claim codex-windows-all-skip-parser-20261201 remains until root integration. Per-bug provider token telemetry is unavailable.

## Pre-commit review corrections and two added criteria

Root review identified two additional defects before commit: prefix.len used code-point units for a byte-indexed substring, and an unanchored examples/failures word search treated ordinary describe headings as summaries. The prefix now uses byte_len. A private anchored decimal-token BDD grammar recognizes singular/plural numeric example/failure summaries, ignoring ordinary prose while refusing actual nonzero, duplicate or contradictory summaries. Canonical Results precedence and the original strict guards remain intact.

Only two newly added criteria ran after this source repair:2passed0failed,exit0,35.1s,peak277.3MiB. The heading criterion includes nonzero/duplicate-summary negatives and remains preserved. The Unicode criterion was then strengthened to a three-byte UTF8 CJK path and an explicit byte_len-minus-len==2 assertion: only this changed criterion ran,1passed0failed,exit0,32.5s,peak268.9MiB. This closes the separator-tolerance gap in the initial single-accent fixture. No unchanged thirteen or heading criterion was replayed. The fifteen logical criteria are covered by retained initial13, retained new heading and strengthened Unicode receipts; no final full15file rerun is claimed. Focused cycles used3of6, without reset.

Final matching15scenario manual and metadata scan supersede the old13-source manual/hash; old runtime/manual logs remain immutable. Three byte-pinned raw fixture files require explicit git add -f of the owned paths; they were not omitted from the11file manifest. Agent did not stage or commit.

## 2026-12-07: Verified and closed (goal-a2-a2-5)

Verified landed all-skipped BDD verdict parsing and SKIP presentation in
`src/lib/nogc_sync_mut/test_runner/test_executor_parsing.spl` on ARM64 Linux
(seed T0/SSpec `--mode=interpreter`):
- `test/01_unit/lib/test_runner/bdd_all_skipped_result_spec.spl`: 15 total, 15 passed, 0 failed
- `test/01_unit/app/test_runner_new/child_result_mapping_spec.spl`: 39 total, 39 passed, 0 failed
