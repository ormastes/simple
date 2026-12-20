# Maintenance completion audit — 2026-12-20 (lane ma-c)

Audits TODO #963: completion/evidence claims in
`doc/03_plan/release/1.0.0/release_maintenance_debt_2026-12-07.md`.
Capped sample: 15 claims. Method: open the referenced receipt/doc/PR or re-run the
referenced check at the current worktree HEAD (branch base `origin/release/1.0.0`,
HEAD `470c9e598b9`). Historical pinned-revision states that cannot be re-executed on
this Windows lane are marked UNVERIFIABLE, not verified. The plan doc itself was not
edited.

## Verdict summary

- VERIFIED: 13
- DISCREPANCY: 0
- UNVERIFIABLE: 2

## Claim-by-claim results

1. **VERIFIED** — "Batches 1–7 and the distinct issue-note batch record 205 exact
   tracking finding removals." Summing the per-batch removal counts stated in the
   referenced batch docs: batch2=65, batch3=18, batch4=38, batch5=38 (12 docs + 26
   rows), batch6=33 (943→910), batch7=1 (910→909), distinct-note batch=12 (909→897)
   → 205. Batch 1's "42 accepted tracking repair dispositions" are disposition
   records, not finding removals, so they are correctly excluded from the sum.
2. **VERIFIED** — "the newly pinned distinct-note audit retains 897 findings."
   `release_maintenance_associated_notes_and_nonurgent_2026-12-07.md` records the
   pinned before/after audit 909 → 897, "precisely 12 bug-row-without-exact-document
   findings removed, zero added."
3. **VERIFIED** — "Phase 1 source-only notes: 32 exact additional removals (237
   cumulative pinned removals, 865 remaining)." The source-only report records
   897 → 865 with "32 exact expected IDs removed, zero additions." Cumulative 237 is
   arithmetically consistent with claim 1 (205 + 32).
4. **VERIFIED** — "Phase 1 source-only batch 80: 80 exact further removals (317
   cumulative pinned removals; 785 remaining)." The batch-80 report records
   865 → 785, "exact 80 expected row identities removed, zero additions." Cumulative
   317 = 237 + 80, consistent with claims 1 and 3.
5. **VERIFIED** — "test database identity repair restores 486 conflicting ordinal
   associations while preserving all 1,345 recorded test outcomes."
   `release_maintenance_test_db_reindex_2026-12-07.md` documents 486 excess ordinal
   occurrences across 1,345 physical test rows, a 486-row reindex map, and
   independent structural verification with unchanged outcome counts (484 failed,
   830 unknown, 31 passed).
6. **VERIFIED** — "Phase 6 profiler clock-origin fix landed #15206 with 3 passing
   focused tests." `gh pr view 15206`: MERGED 2026-12-07 ("Validate markerless build
   profile clock origins"); PR body states all 3 tests in
   `scripts/check/tests/test_profile_build_process.py` passed after the fix, with
   the pre-fix regression named (origins 99/201).
7. **VERIFIED** — Wave N+9 "#15953 … merge `c4edbbde89b15b60078c97d8ede59e866d7a3b17`."
   `gh pr view 15953 --json mergeCommit` returns exactly that OID.
8. **VERIFIED** — Wave N+9 "`compiler-sync-io-audit.shs --check` returns `PASS — 5
   pure async/Carbon core(s) clean, 12 compiler/interpreter/CLI layer(s) within
   sync-IO ratchet (10 improved)`." Re-ran the script at this worktree HEAD; output
   matches the claimed PASS line verbatim.
9. **VERIFIED** — Wave N+9 landed/disposed PRs #15954, #15955, #15956, #15957 and
   superseding PR #15294. `gh pr view` reports all five MERGED (2026-12-07/10),
   titles matching the claimed artifacts (handover doc, owner/platform checkpoint,
   owner-12 nine shards, owner16 sixteen shards, fifteen metadata index notes).
10. **VERIFIED** — Wave N+8 "Newly closed after verification: #338 (PR #15775) and
    #499 (PR #15779)." Both PRs MERGED 2026-12-09 (titles reference #338 and the
    semantic cache); current `todo_db.sdn` rows 338 and 499 are `closed`. Caveat:
    the per-spec PASS counts quoted in the checkpoint (52/52 + 3/3 + 7/7, 31/31 +
    4/4) were not re-executed.
11. **VERIFIED** (current-state corroboration) — Wave N+8 "`check-tracking-db-unique-ids.shs`:
    PASS, 0 duplicate ids." Re-ran at HEAD: `PASS — 5039 row(s) checked across 2
    table(s), 0 duplicate ids`. Historical claim was 4,226 rows at `4c8ed200958`;
    growth to 5,039 is consistent with later batch registrations, no duplicates.
12. **VERIFIED** (current-state corroboration) — Wave N+8 "`bug-db-shard.shs check`:
    PASS, 0 offenders." Re-ran at HEAD: `PASS — 3069 shard(s) checked, 0 offenders`.
    Historical claim was 1,262 shards at `4c8ed200958`; growth consistent.
13. **VERIFIED** (with caveat) — Wave N+6 "#15763 `88220437ce3` repaired the PR
    #15744 stem mismatch"; Wave N+8 confirms the same script PASSes. `gh pr view
    15763`: MERGED 2026-12-09, title "fix(bugdb): align
    browser_layout_readback_and_shar…" matches the described repair. Caveat: the
    historical FAIL at pinned rev `ad8a6ed4c56` was not re-executed; only the
    repair's landed state is verified.
14. **UNVERIFIABLE** — SimpleOS QEMU qualification (TODO #962 section): the four
    harness self-check PASSes (`check-sosix-qemu-matrix.shs --self-test`,
    `check-simpleos-three-arch-qemu-bundle.shs --self-test`,
    `build-simpleos-riscv64-hello-kernel.shs --selftest`,
    `build_simpleos_fs_exec_probe.shs`) and the exact live blockers
    (`ready_count=0/blocked_count=6`, `missing_web_artifact`, missing `socat`,
    spec 0/6) were executed on an ARM64 Linux host with QEMU 8.2.2. The four scripts
    exist in-tree, but they cannot be re-executed faithfully on this Windows lane,
    and the plan's own receipt text is the only in-repo evidence for this lane.
15. **UNVERIFIABLE** — Wave N+6 historical pin counts at `ad8a6ed4c56` ("todo_db
    887 rows", "1230 sealed .sdn files", bug shard census 1,219/1,214 valid, TODO
    baseline "791 rows"). These are pinned-revision census snapshots; this lane can
    only observe the current HEAD state, which has since grown (todo_db now has
    thousands of rows across all tables; sealed-file count differs). No discrepancy
    is asserted — the claims are simply not re-runnable here.

## Notes

- No claim in the sampled set was found to contradict its evidence; the two
  UNVERIFIABLE items are host/pin limitations of this audit lane, not evidence of
  false completion.
- Live-check corroborations (claims 8, 11, 12) were run once each at HEAD
  `470c9e598b9` and are not historical re-executions.
