# SCV distributed textual DB production boundaries are missing

Date: 2026-09-13  
Status: OPEN (reopened 2026-12-16; gap list rewritten against `release/1.0.0` the
same day, lane R6). The L0–L10 program is PARTIAL, not design-only; the unblock
condition (owner scv-database-team) is unchanged.  
Class: feature-blocking correctness and performance gaps  
Owner: scv-database-team

## Symptom

The selected distributed textual-database design cannot yet be implemented or
verified through production owners. (Superseded 2026-12-16: the system spec no longer fails fast; see
"Gap list against the release tree" below.) No live path currently joins typed semantic patches, compact alias
settlement, Git/CI servers, configuration-aware immutable evidence, durable
provider delivery, and retention CAS through the SJ writer boundary.

## Current source evidence (2026-09-13 text; superseded by the gap list at the end)

Paths below moved: `src/lib/scv/` is now `src/compiler/80.driver/scv/`.

- `src/lib/scv/metadata_db.spl:117` records that insert performs a
  read-modify-write copy of the whole `SdnDatabase`; this does not meet the
  selected 10,000-observation import target.
- `src/lib/scv/metadata_db.spl:137` derives a new key from `tv.rows.len()`;
  this is unsafe for permanent shared allocation and must never allocate a
  settled alias.
- `src/lib/scv/network_remote.spl:7-13`, `:135-148`, and `:331-396` describe
  authentication/header/resumable/network behavior as stubs, simulation, or a
  future extension; this is not a production GitHub or generic Git-server
  settlement transport.
- `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl` exposes mutable
  cohort/result compatibility but no immutable config/reproduction/observation/
  expectation/evaluation revision model required by REQ-016 through REQ-021.

## Unblock condition

Implement lanes L0–L10 in
`doc/03_plan/agent_tasks/simple_distributed_textual_databases.md`, replace every
fail-fast checker in
`test/03_system/app/scv/feature/simple_distributed_textual_databases_spec.spl`
with production-owner fixtures, satisfy REQ-001..REQ-036 and NFR-001..NFR-015,
and obtain final verification `STATUS: PASS`. Until then, documentation must
say design-only and no Git/CI/provider round-trip is claimed.


## 2026-11-11 P3-boot22 triage — LIVE (header flip)

Row 3 of lane boot22 (bootstrap table, after #40). Source evidence re-verified
FRESH at this lane's base (`79d5af6723f6`):

- `src/lib/scv/metadata_db.spl` insert still carries the TODO(perf)
  read-modify-write-whole-`SdnDatabase`-per-insert comment (the `me insert`
  arm, :115-135 region) — the 10,000-observation import target is still unmet.
- `src/lib/scv/network_remote.spl:7-13` still describes Token/OAuth2/SigV4
  auth and resumable transfer as stubs with HTTP(S) settlement as a "future
  network-layer extension".

Disposition: LIVE, not fixable in a P3 bug-fix lane. This record tracks a
deliberately design-only system spec whose unblock condition is the full
L0–L10 implementation program in
`doc/03_plan/agent_tasks/simple_distributed_textual_databases.md` plus
REQ-001..REQ-036 / NFR-001..NFR-015 verification — feature-program work owned
by scv-database-team, not a root-cause bug fix. No workaround applied, no
fail-fast checker weakened.


---

## Lane disposition 2026-11-13 (p3-misc-b)

Not pursued in this lane: LIVE design-only gap confirmed 2026-11-11 (lane boot22); not fixable in a P3 bug-fix lane. Owner: design + SCV lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with boot22 (2026-11-11 header flip): still LIVE — `src/lib/scv/metadata_db.spl` insert still carries the read-modify-write-whole-`SdnDatabase` TODO(perf) comment, and `src/lib/scv/network_remote.spl:7-13` still describes Token/OAuth2/SigV4 auth and resumable transfer as stubs/future work. The unblock condition is the full L0-L10 implementation program plus REQ-001..REQ-036 / NFR-001..NFR-015 verification with production-owner fixtures — a feature program for scv-database-team, not a root-cause P3 fix; the lane deliberately left every fail-fast checker intact. No in-lane change. Owner: scv-database-team.

---
## Assessment 2026-12-12 (lane goal-scv): still LIVE, not a small change

Re-checked at the moved paths (`src/compiler/80.driver/scv/`):
`metadata_db.spl` (TODO(perf) whole-database rewrite per insert, key derived from
`tv.rows.len()`), `network_remote.spl` (auth and resumable transfer still stubs).
Missing: production transport for Git/CI settlement; append-without-rewrite import
path meeting the 10,000-observation target; permanent alias allocation; immutable
config/reproduction/observation/expectation/evaluation revision model
(REQ-016..021); provider delivery and retention CAS joined through the SJ writer.

## Triage 2026-12-16 (Linux x86_64, lane BF): shard REOPENED, gap still LIVE

The shard (`db/<id>.sdn`) has been `closed` since 2026-11-27 ("stale: FIXED by
p3sweep2"). That closure covers only the fail-closed insert admission and the
`next_key` skip over settled aliases, which are present at
`src/compiler/80.driver/scv/metadata_db.spl:317,377,408-417`. The production
boundaries this record names (Git/CI settlement transport, append-only import
meeting the 10,000-observation target, immutable revision model REQ-016..021,
provider delivery and retention CAS through the SJ writer) are still missing, as
the 2026-12-12 assessment says. This is the L0-L10 feature plan, not a bounded fix.

Executed on Rust seed `bin/local/simple` (sha256 `8fa24ec3f70f7103…`):
`scv_metadata_db_spec` 6/6; `scv_metadata_batch_spec` 7/8 on base `33153051d06`.
The failing example ("preserves checkpoint counters and pending entries when
replacement fails") was a regression from `2fee3f0c38d` (2026-12-15):
`WriteAheadLog.checkpoint() -> bool` returned `write_checkpoint(false).?`, a
`text?`. Fixed in the same lane with `.is_some()`; it is now 8/8.

The shard is reopened (status `open`, 2026-12-16, Fable ruling D2) and its
"stale: FIXED by p3sweep2" title prefix is dropped. The 2026-11-27 partial fix
stays recorded as an investigation-log row.

## Gap list against the release tree (2026-12-16, lane R6, doc-only)

Base `origin/release/1.0.0` @ `2507410e24d`. Evidence is source and tree
inspection plus the cited landed PRs; no spec was executed in this lane, so
pass counts are "not verified" here. The plan
`doc/03_plan/agent_tasks/simple_distributed_textual_databases.md` (header lines
13-15) carries the same PARTIAL/OPEN lane status.

Correction to the Symptom text above: `test/03_system/app/scv/feature/simple_distributed_textual_databases_spec.spl`
(1570 lines, 156 `it` examples, REQ-001..REQ-069 per its header) exercises real
stores under `src/app/scv/db/` (53 modules) and `src/compiler/80.driver/scv/`; it
is no longer a fail-fast design stub. Its pass count is not verified.

| Gap | State | Evidence (file; spec not run here) |
|---|---|---|
| L0 trust, authority, capability, contracts | partial | `db_admission.spl:15` (DbPermission), `db_confidentiality.spl:11`, `db_schema.spl`, `db_compatibility.spl:7` under `src/compiler/80.driver/scv/`; NFR/threat-model completeness not verified |
| L1 identity map, batched storage | partial | `db_allocation.spl:10`, `distributed_identity_map.spl:6`, `src/app/scv/db/page_store.spl`, `paged_store.spl`; `metadata_db.spl:327` still carries the whole-`SdnDatabase` read-modify-write `TODO(perf)`, `insert_batch` exists (~`:377`); the 10,000-observation import target is not met or measured |
| L2 codec, typed patches, reducer, merge | partial | `db_patch_codec.spl:10`, `db_reducer.spl:24`, `db_schema_merge_v2.spl`, `db_remove_wins.spl`; full merge-policy coverage not verified |
| L3 fenced Git settlement, jj/SJ orchestration | partial (Git), absent (jj/SJ for DB) | `src/app/scv/db/git_settlement_transport.spl`, `settlement_journal_git.spl`, `settlement_queue.spl`; `jj_adapter.spl` and `sj_lease.spl` exist for the VCS side but the DB commands in `src/app/scv/db/commands.spl` do not use them (plan line 13: "no `jj` reference"); `fetch/sync/publish/settle/resolve/history/compact` verbs absent |
| L4 config-aware evidence, runner compat | partial | `db_evidence.spl:6` (DbEvidenceRevision), `src/app/scv/db/evidence_store.spl`; REQ-016..021 immutable config/reproduction/observation/expectation/evaluation model completeness not verified; `test_db_compat.spl` mutable path unchanged |
| L5 durable provider-neutral bridge | partial | `db_bridge.spl:6`, `src/app/scv/db/bridge_store.spl`, `github_bridge_owner.spl` |
| L6 GitHub live adapter, CI ingestion | partial | `src/app/scv/db/github_provider.spl:361` `db_github_discover_live`, `db_ci_ingest.spl:9`, `ci_store.spl`; no live designated-remote run recorded; `src/compiler/80.driver/scv/network_remote.spl:7-13` still labels auth and resumable transfer as stubs and HTTP(S) settlement as future work |
| L7 retention, CAS, hydration | partial | `db_retention.spl:9`, `src/app/scv/db/retention_store.spl`, `evidence_hydrate.spl`, `evidence_delete.spl` |
| L8 security, fault injection | partial | `src/app/scv/db/quarantine_store.spl`, `receipt_protection.spl`; quota and credential-audit attack coverage not verified |
| L9 migration, shadow export, rollback | absent for the DB program | only `db_schema_migration_v2.spl:9` (schema-level); no shadow-export or rollback path found |
| L10 performance evidence, manuals | absent | no 10,000-observation measurement or Operating-B evidence found |

Partial fix landed 2026-11-27 (p3sweep2): fail-closed `ScvMetaDb.insert` /
`insert_batch` admission and `next_key` skipping settled aliases
(`src/compiler/80.driver/scv/metadata_db.spl:317,377,408-417`). It does not close
this bug: L1's append-only import and every other lane above remain.

Scope ruling (2026-12-16): the scv draft gateway work of today (#17778 config
reasons/SIGTERM stop/wakeable serve loop, #17841 gateway health verb and store
race fix, #17846 inline accept) is the gateway process, NOT this program, and
does not move any L-row. The DB program keeps its own plan at
`doc/03_plan/agent_tasks/simple_distributed_textual_databases.md`. This record
stays OPEN; the shard `db/scv_distributed_textual_db_missing_production_boundaries_2026-09-13.sdn`
already reads `open` with the reopen rows and needs no change.

## 2026-12-22 — network remote origin check fixed; the program stays open

`src/compiler/80.driver/scv/network_remote.spl` judged a URL by a host the
client would not connect to:

- `http://127.0.0.1:80@evil.example` counted as loopback, so plain http was
  accepted, and `https://good.example:443@10.0.0.1/p` as the origin `good.example`.
- `10.evil.example` and `fd-evil.example` counted as private addresses, so TLS
  verification could be switched off for them.
- A missing port matched any port, a `HTTP://` pack URL skipped the check, and
  `http://[::1]` was not recognised as loopback.

The authority is now parsed once (user info ends at the last `@`, bracketed
IPv6, default ports), ambiguous authorities are refused, and private ranges
apply to address literals only. `scv_network_origin_authority_spec`: 3/9 before,
9/9 after (Rust seed, diagnostic). This hardens part of L6/L8 only: auth and
HTTP(S) settlement in that file are still simulated.

Review follow-up, same day: `://` is now accepted only directly after an `http`
or `https` scheme, so `http:/evil.example/x://127.0.0.1` has no usable host. The
private exception takes strict IPv4 literals (`010.0.0.1` is refused, some
parsers read it as 8.0.0.1) and `fc00::/7` IPv6 literals (`[fc::1]` is refused).
A port must be a number from 1 to 65535, and brackets may hold only IPv6. Same
spec: 9/13 before the follow-up, 13/13 after.

**Behaviour change:** a base URL without a port now means the scheme's default
port (443 or 80). A pack URL on any other port, for example
`https://good.example:8443/p` for the base `https://good.example`, is refused
with `ERROR ssrf port mismatch`. Before, a missing port matched every port. A
remote that serves packs on another port must name that port in its base URL.

Measured for L10 on the seed interpreter: one `insert_batch` of 512, 1024, 2048
and 4096 rows took 1.2, 2.4, 5.1 and 10.5 s, so batch import is linear. Ten
thousand rows need three batches (limit 4096) and about 26 s at that rate, over
the 5 s of NFR-004; a native measurement is still missing.

## 2026-12-22 — two L1 storage defects fixed; the program stays open

**One accepted row could make the whole metadata store unreadable**
(`metadata_db.spl`). `insert` accepted values that the text formats cannot give
back, and every later open then failed:

| Value | Result before |
|---|---|
| line feed in any value, single `insert` | WAL refused on reopen: `missing CRC32 trailer`, 0 rows |
| odd number of `"` in a value, `insert` and `insert_batch` | snapshot refused after `save`: `corrupt metadata snapshot`, 0 rows |
| a comma with a final backslash | row lost without an error |
| a backslash directly before a paired `"`, for example `a\"b"` | WAL replay dropped the row without an error, and the next `save` made the loss permanent |
| `"quoted"` or outer spaces | value changed without an error |
| key with `\|` in it, single `insert` | row stored under another key |

`insert` and `insert_batch` now share one check. It refuses such a row before
the first WAL write. The first version of this check only modelled the snapshot
codec and still accepted the backslash case; it now also encodes the row as a
WAL line and compares every value that replay gives back.

`scv_metadb_migrate_identity` and `scv_symbol_ingest` did not report refused
rows (3 of 6 files imported read as `files=3`, and a refused symbol was
counted). Both now count stored rows only and add `,refused=<k>` when a line is
malformed or refused, and `,save=failed` when the snapshot was not written.
A comma, a pipe or paired quotes inside a value still work.
Later the same day the shared codecs were fixed too (todo 1595): the snapshot
writer picks the bare or the quoted cell, whichever reads back exactly, and
`save` refuses a value that has neither; WAL replay no longer takes a backslash
as an escape, so `a\"b"` is now stored instead of refused.

**A file id could be given out twice** (`identity.spl`). The next id came only
from `.scv/meta/file_identity_seq`. When that file was lost, empty or damaged,
allocation started again at `file_1`. It now goes on after the highest id in the
rows and in the append-only edge log, which both keep deleted ids, so losing the
rows file as well does not reuse an id. A negative sequence, or one of more than
18 digits, gives out no id. A path with `|` or a line break shifted the
fields of its row; allocate, move and copy now return `""` for it.

The callers did not expect that `""`:

- `scv identity split` had already ended the old id, then printed `PASS` with a
  blank new id. It now checks both paths and changes all rows in one write
  before it logs anything; a refused split prints `FAIL` and changes no file.
  `scv identity link` refuses such a path too.
- `scv snapshot` printed `identity  create two.txt`. The snapshot is still
  recorded, but the result now starts with `ERROR` (exit 1) and names the file
  and the sequence file. The next snapshot after the repair gives the file its id.
- `scv_entity_apply` leaves a file that got no id out of the applied rows.

All rows and edges are parsed only when the sequence cannot be trusted. 300 new
ids on the seed interpreter took 59.6 s with the first version of this fix, and
now take 10.0 to 14.3 s, against 11.6 to 15.3 s before it.

Specs on the Rust seed (diagnostic), new cases fail before each fix:
`scv_metadata_db_spec` 9/9, `scv_file_identity_spec` 16/16,
`scv_file_history_spec` 8/8, `scv_identity_corrections_spec` 6/6,
`scv_symbol_entity_spec` 4/4, `scv_metadata_batch_spec` 8/8.

**Still open in these two stores:** `identity.spl` takes no lock, so two
concurrent writers can give out the same id or lose a row; and a store that was
already damaged by one of these defects is only refused, there is no repair path.
