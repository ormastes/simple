# A1 — recover the seven unmapped November initiative source paths

The [prior current overlay](completion_initiative_disposition_2026-12-09.md) had 104 initiatives with changed-path inventory memberships and seven with none. This review resolves the historical source ambiguity without rewriting either inventory. The audit at `5942f0b5de97677e47caa25d7e311b9b42ab5ff6` explicitly lists eight `obsolete_delete` paths for these seven IDs. All eight existed in the first parent `b09740b38d3a9be85cbc08b6f64566ebbfe098ab` of [#14659](https://github.com/ormastes/simple/pull/14659), merge `7caf09141bb614323ea0774f6b67d12fcc2e2cfc`. The merge deletes all eight, and none of their exact blobs appears anywhere in review tree `90e506c2432d47f63122349c62faba6e91c89774`.

The [SDN recovery ledger](completion_initiative_deleted_source_recovery_2026-12-09.sdn) records the exact deleted paths and pre-deletion blob IDs, plus 25 source/test/requirement candidate links verified to exist at the review tree. SHA-256: `9aade7751b23140de66615b29d8e2235f46f0f7234c332fd56dc38b00ff3beb8`. The historical document can be read from its first-parent revision even though it is gone from the current tree.

| Initiative | Recovered source count | Current owner review and acceptance still required |
|---|---:|---|
| B2-07 | 2 | DevHub email/Jira owners; retain historical bounded repairs, rerun email contract and Data Center pagination with installed CLI and actual service policy. |
| B2-11 | 1 | MCP bridge owner; owned-child lifecycle, startup failure, EOF, bounded signal cleanup, installed self-hosted SSpec and no orphans. |
| B2-12 | 1 | Runner/daemon owner; actual child environment flags, rerouting and invalidation on environment/binary override in a live installed runner/daemon. |
| B4-05 | 1 | Compiler backend/optimizer plus aspect/SIMD/GPU owners; qualify each advertised backend and provider separately, not a source-name match. |
| B4-06 | 1 | Caret/smux owner; authenticated generation-checked pane binding/adoption, removal and real stream lifecycle with independent clients. |
| B4-07 | 1 | HIR/worker process owner; native retirement containment, deadline and subtree reaping on each advertised host. |
| B11-09 | 1 | SimpleOS WM owner; historical completion waves are not the current release verdict; actual desktop and compositor behavior at supported target is required. |

Reproduction: extract distinct `(initiative_id, historical_path)` from the audit's `obsolete_delete` rows for the seven previously zero-mapped IDs. Resolve each blob in the deletion merge's first parent, assert `D` in the exact parent-to-merge diff, then compare path and blob against the current Git tree. The separate current-candidate table is a manually reviewed list of owner paths with exact current blob IDs; it is not an automatic semantic join or proof of implementation.

All 111 initiatives now have either at least one prior inventory membership or a recovered exact historical source. The literal inventory still has 104 mapped initiatives, seven zero-membership rows and 202 memberships; this separate historical source relation does not change those denominators. Current dispositions remain seven partial and 104 unverified on the earlier overlay, pending further semantic owner review. Deletion as obsolete is not delivery, and no current scenario was executed in this recovery pass.
