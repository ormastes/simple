# Release maintenance — distinct issue index notes and remaining owner verification

Twelve distinct canonical bug IDs have their own exact index notes linking the existing shared report's explicit structured references. This is documentation ownership reconciliation, not aliasing, reopening or verification. Canonical tracker rows and lifecycle are unchanged. Pinned dcf9d3a9d97fbc75281a1d6675655ef060329b2c before/after audit: 909 → 897, precisely 12 bug-row-without-exact-document findings removed, zero added. At release e448b2cd3419 all twelve canonical IDs, statuses, source fields and shared report references are still current and their exact notes absent before this candidate. Eight other associated references remain held, two already have exact own docs.

Pinned audit SHA-256 baseline 40785719550f31d1626c4cc0b3f719e85ee608eb667e8c3f858009b298e75893, candidate 7cd4f8252d564a0dbfa5e47e64bec42745a4aa07d8def4e3cd8ccd66279b274f. Exact current-snapshot queue: 603 unmatched bug documents + 294 unmatched bug rows. Prior disposition fields are routing hints, not lifecycle authority.

Phase 3 pinned dcf9d3a9: 1,122 valid nonterminal nonurgent identities (760 bugs, 362 TODO), including 74 blocked; preserve Important and N2 priorities. Primary routes: 723 remaining bug/TODO, 213 platform, 160 other debt, 14 warning, 12 test. Every source/owner route and existing evidence or missing prerequisite is retained.

Phase 2 shell preflight: 49 distinct pinned guard scripts passed syntax (48 new, one prior exact preflight). No guard code executed or product defect qualified by syntax.

## Platform update

macOS run 47740854829 on c423b3c7aa21 terminated during RC76 producer admission (version true, runtime false; required full runtime/backfill absent; hosted Clang probe also failed). P3/P4 jobs skipped. Earlier run 47639574794 selected RC63 with runtime true but skipped P4; historical success is not qualification. A new run 47753395259 explicitly selects RC63 and build_p3_first=true with canonical admission retained. No publication or tags. Parent TODO 960 remains blocked; no per-item TODO allocation until actual source-bound native receipts. FreeBSD remains blocked by its recorded offline fixture issue; cross-platform run 47740905221 is still pending.

## Additional owner evidence (not runtime qualification)

- Sol reviewed 40 explicitly open documents against release `e448b2cd3419a34bc0a9997bd8515adcf991ce88`; 24 reference existing focused specs. Two tentative P2 recommendations concern historical summary-store paging timeout and frozen phase-2 parity failures; 38 remain unprioritized. The deployed-seed identity candidate requires owner confirmation. No severity, lifecycle, or identity changes were adopted. See `inputs_2026-12-07/phase1_owner_triage_40_sol.sdn`.
- Linux workflow wiring fixture at `c423b3c7aa21e23c8d9cf94a6a4885325461dcb5` exited 1 on Windows: LLVM authority requires Linux or macOS. Log SHA256 `62bec00f6ff1bd2ca430c1800da64867792b66d9eba9bcf4d79fe9c478601e40`. This is an environment restriction, not a reproduced Linux product defect or an admission receipt; rerun on the qualifying host.
