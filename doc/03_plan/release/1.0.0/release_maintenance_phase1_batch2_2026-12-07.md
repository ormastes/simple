# Release maintenance phase 1 — explicit P1 document registration (batch 2)

The canonical registration audit identified 689 unregistered bug documents at the recorded phase-1 baseline. Sol independently found 36 documents with explicit P0/P1 or High metadata. Review distinguished 23 explicit P1 new-record candidates, seven literal High labels (priority mapping unresolved), and six exact existing-reference candidates (identity/lifecycle conflict review). No P0 new-record candidate was inferred.

This batch registers 23 explicit P1 documents as open canonical bug shards, without modifying the frozen aggregate or existing bug lifecycle records. Each exact document path and status line is retained; report metadata is not an executable reproducer, so the new primary rows use `NONE` for reproducer. Creation/update dates denote registration on 2026-12-07, not the original report date. No duplicate exact IDs, normalized IDs, direct document references or title matches above the conservative duplicate-review threshold were found at the pinned baseline. The six existing-reference candidates are not duplicated or silently reconciled, and the seven High labels remain untriaged rather than automatically mapped to P1.

The per-record list is `inputs_2026-12-07/phase1_batch2_dispositions.sdn`. All 23 entries remain open pending phase-2 repair and verification. This is tracking registration only, not bug implementation closure. The final current-base registration audit is recorded in the batch verification evidence.

## Current-base verification

Release base `bc73bda3ef2d13fe928b755b7d262e2f54ae0757` and staged tracking tree `9b278e10c0abb066648490ab9c87c5085310a163` were independently archived and scanned with the canonical registration owner. Base: 4,036 rows, 8,344 documents, 1,762 explicit unresolved, 1,101 findings. Tip: 4,082 rows, 8,344 documents, 1,762 explicit unresolved, 1,036 findings. Exact semantic finding-set comparison removed 65 findings (18 malformed primary rows, 21 missing TODO registrations, three TODO status mismatches, 23 unregistered bug documents) and added zero. Both scans exit 1 due to inherited remaining findings; no full registration PASS is claimed. All 41 changed/new bug shards and TODO DB are sealed; no existing bug lifecycle changed. The tracking tree did not change when this evidence was appended.

Base log SHA-256: `4612c1e8156b653b8185e2525a4743cf15817ad635e6b0cc9cb2244d4bc75c39`. Tip log SHA-256: `e82ba12e8313713eaa266304befdfa12f67650f076689e171dd8946564ad073b`.
