# Phase 4 remaining verification — 2026-12-02

Status: **pending; product goal not complete**. This is a session-closing handoff for `release/1.0.0`, not verification PASS. The remaining work exceeds one hour; duration is uncertain. Recheck actual receipts and current PR heads before resuming.

## Remaining changesets

| Scope | Last recorded state | Required next evidence |
|---|---|---|
| Strict GDB MI receipts, PR #13520 | Draft; verification pending | Exact-head review; qualified full CLI SPL/core/MCP checks and native MI acceptance. |
| Bounded individual-role builds and authenticated bundle assembly | Candidate host controls passed; integration/review pending | Current release-base projection, exact-head review and required host/structural checks. Native qualification remains separate. |
| Supplemental MCP acceptance checker | Revised candidate host controls passed | Review identity, EOF and Windows Job evidence; current-base integration and required checks. |
| CMM document isolation and T32 transport acceptance | Isolated integration pending | Explicit null-result checks, separate transport metrics, meaningful host fault controls, review and required checks. |

These are snapshot states, not permission to land stale heads. Reuse unchanged passing evidence; rerun only criteria invalidated by changed implementation or new evidence.

## Compiler and regression verification

The last recorded normal bootstrap was run **46764400068**, job **143061126615**, frozen source `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad`, still in progress at handoff. Read its actual terminal evidence first. Require the exact new compiler to compile Hello and execute its output, then satisfy all normal admission gates. Compiler linking, version output or provisional Hello alone does not establish a qualified full CLI.

PR #13519 added three compiler cases: empty byte input, truncated UTF-8 and a noninteger array element. They are **UNRUN**, despite being merged. Once an admitted final full CLI is available, run the exact merged `test/01_unit/compiler/backend/interpreter_binop_bitwise_spec.spl` with `SIMPLE_LIB=src` and `--mode=interpreter`; retain actual positive counts, all three cases, existing controls and raw exit/output evidence. Do not substitute a Rust seed or bootstrap-only compiler for ordinary tests. Required compiler/lib/MCP/LSP verification remains pending where no actual qualified-runtime receipt exists.

## Product qualification

All **17 products / 37 ABI checks** remain pending: **0 of 17 products qualified** at this handoff. Bind each build to an admitted producer's actual binary hash, source, runtime/tool identities and real Hello receipts. Use isolated per-product ABI caches and retain actual behavior, lifecycle and failure-control evidence. Host checker tests, unsupported-platform refusals and artifact presence do not constitute product PASS.

## Known landed source

- Windows facade-path fix: PR #13155.
- Selector LF protocol fix: PR #13207.
- CLI search, serial absent-device and T32 LSP EOF acceptance fixes: PR #13505, merge `6c3d7564332a11ea4108ab707f79849fec87059f`.
- Checked UTF-8 compiler API correction: `4a68535eee8e3a6442192db9d30d399d58898a47`.
- Additional compiler tests: PR #13519, merge `9b651c8dbcb8ac6dbb8dda4708b99ed5ad05cc17`; execution remains UNRUN.

## Evidence and resumption boundaries

Retained operator artifacts are under `C:/dev/phase4-product-agents-20261201` and `C:/dev/phase4-checker-evidence/msvc-normal-current-12c4576-20261202`. The product `producer-gate.sdn` remains unauthorized until actual admission. The session snapshot is `C:/dev/lanes/phase4-12h-campaign-20261130/session-close-todo-20261202.sdn`; local paths are evidence locations, not portable runtime receipts.

The normal GitHub attempt budget is **1 of 1 consumed; no GitHub retry**. The stock job timeout is 360 minutes from its recorded start, `2026-12-01T22:54:05Z`, subject to earlier runner limits. Historical observer PIDs or proposed heartbeat timers do not prove a live observer or armed timer; obtain the coordinator's actual receipt. Session closure requests no new builds, recurring work or retries. Existing finite observation may settle, and any continuation must preserve failed evidence, immutable source binding and the recorded budgets.
