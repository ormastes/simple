# Phase 1 owner-impact registration batch — 2026-12-07

Sol proposed 20 severity classifications from explicit documented impacts and repository severity rubric. Independent review accepted 16 (13 P2, 3 P3) and held four due to later contradictory resolution or scope evidence. The accepted reports were explicitly open, exact unique identities, and unchanged at current source. Canonical shard owner created 16 new OPEN records with seals; original Markdown and prior lifecycle records unchanged. Priority is an owner triage assignment, not an original documented priority or a fix claim.

- Revalidated on `dce36aacffef2fc602e8a20fcb75c04fecd620ba` and target base `b6cd5dc553bbcf16f8de2ef6ae54a5bdb6aa4ead`.
- Exact pinned registration checker 785 → 769, 16 expected unregistered-document findings removed, zero additions; 587 unmatched docs and 182 unmatched rows remain. Exit 1 expected for remaining debt. Candidate log SHA256 `19d4b272b092a785e726c58bd6fb658bae43978197008be387cffc810962d9b9`.
- See `inputs_2026-12-07/phase1_owner_impact_accepted16_manifest_sol.sdn` and the corresponding holds and remaining queue. No tests or fix lifecycle claims are made.

Runtime and platform blockers are recorded separately in [runtime checkpoint](release_maintenance_runtime_checkpoint_2026-12-07.md).

## Current pinned worklist lifecycle reconciliation

At release `09b6f3a9a50586ce62c3deac6cfb245ca58a9dc5`, exact canonical identity comparison of the original 394 urgent records found 346 unchanged, 48 lifecycle changed, 31 tracker-terminal (12 fixed bugs and 19 closed TODOs), 363 nonterminal, zero missing/ambiguous. The 1,122 nonurgent original records have 1,120 unchanged, two lifecycle changed, all 1,122 nonterminal, zero missing/ambiguous. No priorities or validity flags changed. The phase queues have no identity overlap. Sensitive routes retain owner-only metadata review. This is tracker lifecycle evidence, not a claim of source-matched runtime verification. Artifact SHA256 `555d398fbbe941bccf9ebe4a88119e2c5852dbf22fc94707c17105ad208b39d5`: `inputs_2026-12-07/phase23_lifecycle_reconciliation_09b6f3a9.sdn`.

## Canonical owner validation — checked local candidate

The first full owner check failed on one pre-existing tracked foreign-row shard, not on the 16 new registrations. All 16 new seals passed canonical `csm_judge`; the original baseline shard was byte-identical to HEAD (`eefc98549893d2fc6ac0f402e0d95fb6d9f6a19c`). Its two distinct P1 `verification-pending` primary rows were split using the canonical shard owner from the same immutable merged view. Exact original primary-row bytes (including LF) are preserved and recorded in [checked split-row evidence](inputs_2026-12-07/foreign_shard_split_checked_rows_sol.sdn). The merged changed-ID set was empty for the split, and the 16 candidate shard hashes and seal names were unchanged. No issue was closed or aliased; no additional registration finding was removed by the split.

Full canonical owner check on the exact local working tree based on `b6cd5dc553bbcf16f8de2ef6ae54a5bdb6aa4ead`, subsequently preserved as immutable local archival commit `626b6dc4be635c40813b2a693718badd58daf3d1`, completed 2026-12-08 02:10:42 KST (session 26431, exit 0): `PASS — 1177 shard(s) checked, 0 offenders (merged view has no duplicate bug id)`. The raw audit log has 103 bytes and SHA256 `fc9da7ddc53bccdf44e3eba52e85536ae3550702aeeb16ea380e43bba57b575d`; Git tracks its line-ending-normalized [101-byte LF copy](inputs_2026-12-07/foreign_shard_split_full_owner_check_sol.txt), SHA256 `d69b47e6f371df4b95055058d062985af820caada57560b57509a8f90863eedc`. The checked tracking delta is exactly 37 paths: 32 new registration paths and five split paths. The registration-checker result remains the separately pinned 785 → 769 (16 removals, zero additions); the split did not change merged identities.

After this check, the remote release `b2abf45d3d8a27b25dd6f8317c724eee1e48c950` independently contains both split IDs with newer P1 `fixed` lifecycle and different row/seal bytes. The 16 new registration IDs and source documents remain disjoint. **Do not overwrite the newer upstream lifecycle or claim this checked-tree PASS qualifies that different release tree.** Owner decision: preserve the checked 37-path tree in the local archival commit, then transfer only the disjoint 32 new registration shard/seal paths to the current release base; exclude the split entirely so upstream fixed rows remain authoritative.

### Evidence byte provenance

Raw working-copy archive and staged Git LF digests are listed separately; Git line-ending normalization is not a new verification result.

| Evidence input | Raw SHA256 | Staged Git SHA256 |
|---|---|---|
| `foreign_shard_split_checked_rows_sol.sdn` | `73b7d0cfe7b83373e2a7cf75edf94982a5a687d05b256a83de626ed373b0fc3f` | `73b7d0cfe7b83373e2a7cf75edf94982a5a687d05b256a83de626ed373b0fc3f` |
| `foreign_shard_split_full_owner_check_sol.txt` | `fc9da7ddc53bccdf44e3eba52e85536ae3550702aeeb16ea380e43bba57b575d` | `d69b47e6f371df4b95055058d062985af820caada57560b57509a8f90863eedc` |
| `phase1_owner_impact_accepted16_holds_sol.sdn` | `fe8c0323bfeba4e80f10a3dbaed92d5353ea2ef6b8619e432bfde78be3545f80` | `10154eab0c9c0933e757c53206323004da718918d5e6ad79e07c5c1af61a5bc1` |
| `phase1_owner_impact_accepted16_manifest_sol.sdn` | `bf1a1affadc8520a947effb8fa40efdd9e198d40066cbbf67a720a3f1da80dc3` | `a37a1ae8b518eb40b3fd66fc72465e752136fc8ef410fbbf8f90b512b6f12492` |
| `phase1_owner_impact_triage_after15219_sol.sdn` | `e5d583dc9d12eec5c8f8a402ec8aa958a10504e2965128fa72f5e21cd707041d` | `4499100d8eafbc0206a9f76f2d14d08bb939b53aae22590dd17ad43f2c7dea73` |
| `phase1_remaining_registration_queue_accepted16_candidate_sol.sdn` | `7a187356d160e0a0acb3d46417f1edec977aeb85060d7c52cde657ba7adf2339` | `966614f8e039b238f02caf951c78aa4759e4257605f77a8752aec791dfe218cb` |
| `phase23_lifecycle_reconciliation_09b6f3a9.sdn` | `555d398fbbe941bccf9ebe4a88119e2c5852dbf22fc94707c17105ad208b39d5` | `555d398fbbe941bccf9ebe4a88119e2c5852dbf22fc94707c17105ad208b39d5` |

The archival staged `git diff --check` reported 18 trailing blank-line notices solely in canonical owner-generated SDN shards. Their exact checked bytes and matching seals are intentionally retained, not trimmed or resealed.

## Selective current-release transfer — no new full-owner PASS claim

Current transfer base: `c12ecb744a8fc7325af41450996c73602618aa2a`. Exactly 32 new shard/seal paths are copied from the immutable archival commit, representing the 16 owner-reviewed OPEN registrations (13 P2, 3 P3). All 32 paths were absent from this base, the 16 normalized IDs were absent from its canonical legacy/shard identity inventory, and all 16 source-document Git blobs were unchanged. The A/B foreign-shard split is deliberately excluded: both newer upstream P1 `fixed` records and seals are untouched. The full 1177-shard PASS belongs only to the earlier checked archival tree; no full-owner check was rerun or claimed on this different current tree.

The historical registration audit remains pinned at 785 → 769 with 16 removals and zero additions. It is not the latest exact global queue count. The separately merged [final Phase 1 disposition and eight-phase status](release_maintenance_phase1_reconciliation_and_eight_phase_status_2026-12-08.md) is canonical for its own pinned 765-finding reconciliation and Phase 8 NOT READY status; no retrospective reduction or runtime qualification is asserted here. The 16 runtime-checkpoint/audit files already merged separately are not part of this transfer. Their prior untracked raw copies were preserved outside the worktree before switching branches.
