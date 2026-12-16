# SCV distributed textual DB production boundaries are missing

Date: 2026-09-13  
Status: LIVE (triaged 2026-11-11, lane boot22) — design-only gap confirmed still
present at tip; unblock condition (lanes L0–L10, owner scv-database-team)
unchanged; no in-lane fix attempted.  
Class: feature-blocking correctness and performance gaps  
Owner: scv-database-team

## Symptom

The selected distributed textual-database design cannot yet be implemented or
verified through production owners. The design-only system spec deliberately
fails fast. No live path currently joins typed semantic patches, compact alias
settlement, Git/CI servers, configuration-aware immutable evidence, durable
provider delivery, and retention CAS through the SJ writer boundary.

## Current source evidence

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
