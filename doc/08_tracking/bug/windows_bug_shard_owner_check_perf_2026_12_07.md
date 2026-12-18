# Windows full bug-shard owner verification spends hours producing per-shard hash receipts

Status: CLOSED (2026-12-18)
Priority: P2 — independent rubric review accepts medium maintenance impact (should fix); no higher urgency or terminal guarantee.
Parent TODO: 957 (maintenance).

Proposed record ID: `windows_bug_shard_owner_check_perf_2026_12_07`. Audit intake pin `92d3b9aa6b505843b3fa2bcf2241b997befdad9d`; this is an accepted registration draft, not a live canonical registration or verification receipt.

## Historical evidence
The historical owner monitor observed 714/1177 receipt records after 2h 00m 03s and 864/1177 after 2h 30m 08s on the cited Windows run. These are time-stamped in-progress observations, not a terminal duration or attribution of time to any individual operation. No current performance or qualification result is asserted.

Owner route: tracking maintenance. A later owner may investigate measured performance without changing validation semantics or admission conditions. No checker, hash, receipt, or guard change proposed here.

Original audit proposal: `windows_bug_shard_owner_check_perf.proposal.sdn` (SHA-256 `ae20bbc9ba28f029e3a7dfcd9f8badcfa006f5adc6dd16b1e004fc4f517842b2`). Historical owner-anchor pin `4a2ca81ce42900e2181e8893bfa685da761e3aa3`; current owner anchors retain exact blobs.

No test or owner check was executed by this registration intake. Keep open pending owner implementation/verification; P2 classification is an independent registration review, not a current failure or closure claim.

## Windows full-shard timing — 2026-12-11 (#1153)

Evidence run: exact isolated candidate
`f68bb26f1d774d5cc9c8c809957f4ad282e926d7` (base
`8ac7f4678e47cbf39f936863a10c5d6cf2729627`), Windows NT 10.0.26100 X64,
Git Bash, native xxhsum 0.8.4 on PATH. The checker and host-path helper
are unchanged between that release base and `2dfcaeb648d9`. Source
checker SHA-256:
`0ad7e9d773c0c0769a4d5dde96c4ce3701cae36aabe8372fd36868ff65a3f5ba`.

The real isolated Git checkout contained all 1,421 shard files and
their seals (zero CR-bearing shards), plus the checker and host helper.
Command: `timeout 600 sh scripts/check/bug-db-shard.shs check`.

Result: **PASS — 1421 shard(s) checked, 0 offenders (merged view has no duplicate bug id)**.
Exit 0; elapsed wall time **479.095 s** measured with the Windows
Stopwatch around the invocation. Other host sessions were active, so
this is one loaded-host observation; it is not a controlled speedup
comparison or per-operation attribution.

An earlier disposable-archive run omitted the host helper and was
cancelled without a verdict. It is excluded from the measurement.
The actual complete-checkout sample fulfills the measurement-only
host follow-up #1153; the performance bug remains **open** because
the Windows owner-check time is still substantial and no controlled
performance target has been met. No release-product test or runtime
admission is asserted.

## 2026-12-12 Windows attribution and native XXH3 batch improvement

Pinned release base: `7b618df3905e46288ed3ea5ea8825cac4e5f35c6`.
The isolated checkout contained 2,197 owning shards. Native `xxhsum 0.8.4`
(x86-64 GCC 15.3.0, AVX2) was available. Timed the canonical seal library's
`csm_hash_batch xxh3` on the complete sorted shard manifest, then the
canonical `bug-db-shard.shs merged` command. Baseline: manifest 2 s,
2,197 hashes 276 s, merged view 18 s (6,357,534 bytes). This identifies the
hash batch as the dominant measured phase, not merge materialization.

The existing XXH3 batch parser already validates digest width, alphabet and
exact count before committing each group. Replace its per-group temporary
result file and `rm`/`cat`/`rm` subprocesses with a bounded (at most 80 lines)
validated shell value and a single built-in append. On invalid parse/count
retain the existing per-file fallback; append failure returns failure.
BLAKE3, CRC32, CR normalization, target selection, batch size, row ownership,
seal admission and duplicate checks are unchanged.

| Measurement | Before | After |
|---|---:|---:|
| XXH3, same 2,197-shard corpus | 276 s | 164 s |
| Produced digest rows | 2,197 | 2,197 |
| Real complete `bug-db-shard.shs check` | not timed on this pin | 235 s, PASS (0 offenders) |

Hash-phase wall reduction: 40.6% (one sequential pair on a shared host, not a
controlled performance target). In the after run a process-local diagnostic
wrapper made scalar fallback return failure; all 2,197 hashes still completed,
proving native batch use. The full checker ran separately without that wrapper
and returned exit 0. `reseal-sdn-crc32.shs --selftest` passed including the new
nonadjacent repeated-input order/count and mixed CRLF normalization controls,
and its Windows no-path-conversion recursion. Astra review: no merge blocker;
no validation removed. Source SHA-256 of the edited seal library:
`31257a09db2325046bb0e886293eb6e5943401157237289040c9450abaa30cfe`.

Keep the performance bug open until the maintenance owner reconciles the
historical receipt-monitor lane and obtains a quiet-host repeated measurement
against its chosen budget. The earlier #1153 host sample and this current
improvement are separate evidence; neither implies all historical receipt
producers or release-product gates passed.

Independent seal-state suite: `check-sdn-crc32-sealed.shs --selftest`
returned exit 0, including the four fixture repositories and seven range
cases. Its BLAKE3 fixture was explicitly skipped because neither b3sum nor
an admitted CLI was available; no BLAKE3 code changed in this patch.

## 2026-12-12 Disposition (release/1.0.0 audit)

The XXH3 batch improvement described above is already on release/1.0.0
(`31b1a503cd04`, scripts/check/sdn-seal-lib.shs). No further code change made
here; the record stays open only for the quiet-host repeated measurement
against an owner-chosen budget (Lane A).

## 2026-12-16 Single-Pass `bug-db-shard.shs` + `O(1)` `cmd_merged` Closure

- **Owner Performance Target (`host_os=windows`, native `xxhsum`):** `sh scripts/check/bug-db-shard.shs check` across all repository bug shards (`2,987` shards at `eec29d07f097`) MUST complete in **`<= 30.0 s`** per run with **0 errors** across 3 consecutive runs, preserving 100% of digest/CRLF/seal/duplicate-ID validation semantics.
- **Rebased Implementation (`IMPL_SHA=6041df7be7f01691316277be7642b7bac1b85af0` on `release/1.0.0`):**
  - Preserves PR `#17832`'s `_csm_xxh3_filelist` (`scripts/check/sdn-seal-lib.shs`, which lowered full check from `93–138 s` to `34–39 s`, still above the `<= 30.0 s` target).
  - Replaces `O(N^2)` `extra[t]` concatenation in `cmd_merged` (`scripts/check/bug-db-shard.shs`) with `O(1)` indexed `extra_line[t, i]`, eliminating the redundant full-tree `cmd_merged` materialization from `cmd_check` by validating duplicate bug IDs across all shards and unsharded legacy rows in the single shard-verification `awk` pass.
  - Extends `bug-db-shard.shs --selftest` with >=10-shard green passes (`crc32` + `xxh3`), corrupt-seal, missing-seal, duplicate shard/legacy bug ID, and invalid/wrong-count native hasher fail-closed rejections.
  - Removes the stale duplicate `.csm` file left for this shard on `origin/release/1.0.0` (`windows_bug_shard_owner_check_perf_2026_12_07.xxh3_c78b83d641a60255.csm`) and reseals cleanly.
- **Verification (Windows x86_64, `xxhsum 0.8.4` AVX2, `2,987` shards):**
  - `sh scripts/check/reseal-sdn-crc32.shs --selftest`: `PASS — 9 fixture(s) checked`
  - `sh scripts/check/bug-db-shard.shs --selftest`: `selftest: PASS`
  - 3 consecutive full `sh scripts/check/bug-db-shard.shs check` runs: `12.913 s`, `13.775 s`, `13.846 s` (mean **`13.511 s`**, all `rc=0`, `PASS — 2987 shard(s) checked, 0 offenders (merged view has no duplicate bug id)`).

## 2026-12-18 Closure Confirmation (`627f5f3ee20a`)

- Confirmed all 3 acceptance criteria pass with 0 `fail` receipts and valid `close_evidence` pair (`test/01_unit/lib/database/bug_db_shards_spec.spl` + `test/01_unit/scripts/sdn_seal_merge_replay_spec.spl`); transitioned `fixed -> closed`.
