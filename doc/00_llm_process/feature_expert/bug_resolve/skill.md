# Feature expert: bug-resolve completion token receipts

## What it does
`src/app/bug_resolve/main.spl` closes a bug and records a completion token receipt.
Required flags: `--id --date --input-tokens --output-tokens --cache-read-tokens
--cache-create-tokens --token-provider --token-source --knowledge` (use `unavailable`
and `none` explicitly).

## Data model (`src/lib/nogc_sync_mut/database/bug.spl`)
- Sharded storage: `doc/08_tracking/bug/bug_db.sdn` is **frozen legacy forever** (never edit, append, or prune). Canonical mutable bug records live in `doc/08_tracking/bug/db/<bug_id>.sdn`, each sealed by exactly one `*.xxh3_*.csm` sidecar; on load, each shard overrides any matching legacy `id` row, and canonical cohort counts load `bug_db.sdn` + shard overrides so unsharded mono-only legacy rows remain included.
- `BugTokenCategory` enum, from the bug's file path prefix (compiler, runtime, library,
  application, os, test, other).
- `BugTokenReading` = `Unavailable | Count(BugTokenCount)`; `bug_token_total` sums them
  (Unavailable if any is; `Err` on i64 overflow).
- `BugDatabase.token_category_for_bug(id) -> BugTokenCategory?`
- `BugDatabase.comparable_token_average(category, exclude_id) -> Result<BugTokenReading, text>`:
  mean total over other Closed bugs in the cohort.
- `BugDatabase.add_token_usage(id, BugTokenUsage) -> bool`: appends a `bug_token_usage` row;
  rejects unknown ids, unsafe fields, and partial readings without a knowledge link.
  Call `save()` afterwards (writes/seals the bug's shard under `doc/08_tracking/bug/db/<id>.sdn`).

## Gates in the CLI
Total above 2x the cohort average, or a partial (some-unavailable) receipt, requires an
existing repository `--knowledge` path. Nothing is written before every check passes
(writes happen in memory, `save()` is last).

CI closure gate (`scripts/check/check-bug-close-evidence.shs`): ordinary transitions into
`fixed`/`closed` require `close_evidence reproducer=<path>_spec.spl prevention=<path>_spec.spl`
in `bug_investigation_logs`. Split-repo transfers to satellite repos (`ormastes/simple-os`,
`ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`,
`ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`,
`ormastes/simple-restaurant`, `ormastes/simple.nvim`) instead use `simple tracking migrate-repo`
to close the donor shard with `status=closed` + `bug_disposition=superseded` + immutable 40-hex
GitHub blob URL (`https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/bug/db/<id>.sdn`);
compiler/toolchain/bootstrap/runtime/shared `src/lib/`/P5 CI bugs remain in `ormastes/simple` (§6;
see `doc/07_guide/infra/tracking/repo_split_db_migration.md`).

## Pitfalls
- Seed: tail-position `match x.parse_i64(): case Some(v): Struct(value: v)` aliases the
  struct across calls; parse into a `val` first.
- Seals & fixtures: in `ormastes/simple`, never touch frozen `doc/08_tracking/bug/bug_db.sdn`;
  if a shard is hand-edited, reseal via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`.
  In isolated test fixtures, do not hand-write unsealed `bug_db.sdn`/shards; let `bug-add` create and seal them.
- Tests: `test/01_unit/app/bug_resolve/bug_resolve_cli_spec.spl`.
