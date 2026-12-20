# Test DB residual maintenance after TODO 1000 — 2026-12-07

Merged #15151 / `79b144805142` adds the typed 20-column `resource_runs` schema, app and standard-library load/save diagnostics, contiguous numeric ordinal/reference checks and round trips. Keep this implementation; do not overwrite it with the older local candidate. Its PR review reports seed T0 6/6 resource/identity, 37/37 parser, 7/7 construction, 3/3 cold-start, repair validation PASS; structural CI passed. Current-source native verification is not established.

Independent review of release `145b636bf8360a49d60ed7f4f84ccb53119e66b6` found three residual P1 correctness lanes:

- 1092: strict validation of raw scalar fields, duplicate string identities/repeated tables, and deterministic numeric-ID serialization across generic and runner writers. Preserve the newer typed schema/version checks.
- 1093: revision comparison and shared publication locking for stable, volatile and existing alternate-path destinations; serialize seal creation/pruning with data publication. Stable/volatile remain separate publications, not a claimed transaction.
- 1094: route both legacy run-result entrypoints to the volatile ledger rather than appending a table rejected by stable parsing.

The local candidate `6d4c161d6578fd320a93acc1dfafdb12ee96e79f` is retained as review material only. Port residual code selectively after reconciliation against current source, focused tests and required self-hosted runtime verification. No prior lifecycle is reopened; the new TODOs are blocked on the current-source admitted full CLI. Windows attempt 6 failed on two existing loader MIR errors and retained 1,609 native objects; no additional attempt is authorized under the existing six-cycle cap.

## Platform checkpoint

TODOs 958–960 retain blocked lifecycle. Cross-platform run 47740905221 was cancelled before jobs; concurrent ARM64 host preparation in 47718443887 was cancelled. macOS ARM64 retry 47753395259 failed P3a→P3b with both P4 jobs skipped. Replacement 47759277307 remained queued at this checkpoint. TODOs 961–962 and all 461 deferred platform intents remain unchanged; no admitted platform receipt has activated them.
