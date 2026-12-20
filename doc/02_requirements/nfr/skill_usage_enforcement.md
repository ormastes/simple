# Non-Functional Requirements: SPipe Skill Usage Enforcement & File Tools

**Date:** 2026-12-05
**Status:** Active
**Related:** [skill_usage_enforcement.md](../feature/skill_usage_enforcement.md)

## Performance & Hot-Path Targets

| ID | Target | Verification Mechanism |
|---|---|---|
| `NFR-SUE-001` | Warm in-process policy resolution p95 <= 5 ms | Pure O(rules) in-memory lookup cached by `policy_digest`; zero filesystem walks, zero line counting (`wc -l`) on policy path; measured in unit & integration timing assertions. |
| `NFR-SUE-002` | Warm local broker/IPC overhead <= 25 ms (excluding reader work) | Single-pass `spipe_mcp_handle_message` / hook normalization without subprocess spawns on hot path (`direct-env-runtime-guard.shs` clean). |
| `NFR-SUE-003` | Receipt-to-Caret view update <= 250 ms | Bounded ring (`256` events/run) with deterministic index fold in `skill_enforcement_journal.spl`. |
| `NFR-SUE-004` | Zero compile-path overhead | Normal `simple compile` / `native-build` outside agent sessions makes zero calls to SPipe or the file-role registry. |
| `NFR-SUE-005` | Bounded output & memory safety | SDN `rows` capped at default `50` / max `500` rows with explicit `truncated` flag and `next_cursor`; file inspect header probe bounded to first `512` bytes; journal capped at `256` events per run. |

## Security, Trust & Correctness Boundaries

| ID | Requirement | Enforcement |
|---|---|---|
| `NFR-SUE-006` | Non-elevation of diagnostic inputs | Provider hook payloads and pane text are tagged `diagnostic_hook` / `manual_claim` / `pane_only` and can never satisfy `spipe_validate_obligation` or render `Verified` in Caret. |
| `NFR-SUE-007` | Zero execution / reseal side effects on inspect | `simple inspect` and `simple sdn` (query/shell) never execute `.shs`/`.spl`/`.smf`/`.sui`, never launch kernels/debuggers, and never reseal `.csm` or mutate TestDB/BugDB/FeatureDB. |
| `NFR-SUE-008` | Path traversal & scope isolation | `spipe_normalize_workspace_path` rejects `..` traversal; cursors bind `(caller_scope, snapshot, query_hash, offset)` so cross-scope or stale-snapshot reuse fails closed. |
| `NFR-SUE-009` | Honest cross-host / live-client qualification | Host Windows interpreter specs qualify pure-Simple logic, CLI/MCP wiring, and POSIX shell hook selftests; live Claude/Codex/Antigravity/Kimi desktop/CLI sessions on Linux/macOS/Windows remain explicitly classified as `external_client_pending` until run on each installed client. |
