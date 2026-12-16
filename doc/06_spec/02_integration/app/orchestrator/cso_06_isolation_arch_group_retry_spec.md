# CSO-06: Per-Writer Isolation, Architecture Guard, Provider Separation & Partial Group Retry

Integration specification covering `REQ-CSO-06` (`src/app/orchestrator/caret_worker_dispatch_v1.spl`).

## Scenarios Verified

1. **Per-Writer Worktree Isolation & Read-Only Reviewer Mounts**: Verifies distinct writable `worktree_path` enforcement across concurrent writers (`worker-writer-worktree-collision`, `worker-writer-readonly-forbidden`) and mandatory `read_only_mount == true` enforcement for reviewers (`worker-reviewer-must-be-readonly`).
2. **Architecture Mismatch Without Host Substitution**: Verifies `arm64` container plans targeted at an `x86_64` worker fail with `worker-image-arch-mismatch` without falling back to a host process, and container receipts lacking `container_id` fail with `worker-container-required`.
3. **Distinct Lifecycle Signals**: Verifies `intent_retained`, `process_started` (+ `smux_pane`), and `provider_answered` / `provider_state` remain independent so a live container/pane with an `"unavailable"` provider is marked `Running` with `provider_answered == false`.
4. **2-Row Concurrent Group Failure, Single-Row Retry & Restart Reconciliation**: Verifies one failed row inside a 2-row group releases only its own quota while preserving the running sibling container, single-row retry increments `generation` without duplicating the sibling, `Uncertain` allocations block duplicate relaunch until reconciled, and `reconcile_restart` marks unconfirmed survivors `RecoveryRequired` with `dirty_worktree` preserved before `generation`-incremented relaunch.
