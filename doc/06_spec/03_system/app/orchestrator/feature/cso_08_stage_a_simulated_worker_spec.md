# CSO-08: Stage A Simulated Worker End-to-End Verification

System specification covering `REQ-CSO-08` (controller A + simulated worker `sim-a` + dual clients `CS-A1` / `CS-A2` + containerized client configuration parity).

## Scenarios Verified

1. **Controller A / `sim-a` Loopback Isolation & Containerized Client Config**: Resolves `ctrl-gw` equivalently for native `CS-A1` and containerized `CS-A2` via `SIMPLE_SERVERS_SDN` without reading inaccessible host paths, blocks `"local"` dispatch (`direct-local-launch-disabled`), and dispatches `CaretLaunchPlanV1` to `sim-a` over framed loopback TCP returning a matching `CaretWorkerReceiptV1`.
2. **Mouse Routing, Unicode Input, Resize & Two-Client Control Transfer**: Verifies SGR 1006 click on `[+ New Session]` is consumed locally with empty `forward_seq`, exercises ASCII/arrows/`Ctrl+C`/Korean UTF-8 (`"안녕 카렛"`)/multiline paste, enforces `Viewer` immutability on `CS-A2`, applies `split -> max -> split` resize (`160x48` -> `80x24`), transfers writer lease via `TakeControl` fencing stale `CS-A1` writes, transitions immediately to `DegradedReadOnly` on link loss with zero replay and at-most-once `input_seq` deduplication, and recovers slow viewers via bounded-queue snapshot resync.
3. **Partial 2-Row Group Retry & Restart Reconciliation**: Confirms `row-1` failure leaves healthy `row-0` untouched, relaunches `row-1` with bumped `generation = 2`, and reconciles lost allocations after worker restart into `RecoveryRequired` while preserving worktree paths and preventing local fallback.
