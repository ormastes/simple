# Domain Research: BuildRunner Local Scheduler & Memory Pressure

Date: 2026-12-29

## Prior Art & Design Implications

| System | Mechanism | Applied to Simple BuildRunner |
| --- | --- | --- |
| Bazel | Long-lived server per output base; local CPU/RAM action scheduling. | Decouple mutable workspace output ownership from the shared host-wide resource daemon. |
| Buck2 | Concurrent compatible commands; cgroup v2 `memory.high`/`memory.max` control with explicit suspension/kill-and-retry. | Share compute across independent worktrees while fencing conflicting output roots; make pressure eviction an explicit `replayable` action capability. |
| Microsoft BuildXL | Combines live RAM/commit telemetry with historical action memory peaks; throttles new work first and cancels/retries under pressure. | Learn upper-bound peak/duration estimates per action signature, gate new launches first, and raise peak lower bounds after forced stops. |
| GNU Make / Cargo / Ninja | Inherited jobserver token pools. | Broker CPU slots and charge full subtree RAM separately; nested grants subdivide the parent allocation without double-charging. |
| Slurm Backfill & DRF | Backfill short jobs only when they do not delay an aged priority job; dominant resource fairness across CPU and RAM. | Reserve headroom for aged heavy links/actions; allow bounded backfill only with credible duration evidence; select across clients by lowest weighted dominant share with aging. |
| Linux cgroup v2 & PSI | `memory.high` for early reclaim, `memory.max` for hard cap, `memory.events` counters, `/proc/pressure/memory` stalls. | Separate entry/recovery hysteresis margins, adaptive 250ms/1000ms probe cadence, graceful degradation when PSI is unavailable. |
| Windows Job Objects / macOS Dispatch | Commit telemetry + process containment (Windows); memory pressure notifications (macOS). | Keep core admission platform-neutral over typed `SchedulerCapacitySnapshotV1`; report enforcement quality explicitly (`cgroup`, `systemd-scope`, `job-object`, `rlimit-as`, `none`). |

## References

- Bazel Client/Server & Local Resources: https://bazel.build/run/client-server
- Buck2 Resource Control: https://buck2.build/docs/concepts/buck_settings_reference/
- BuildXL Memory Throttling: https://github.com/microsoft/BuildXL/blob/main/Documentation/Wiki/Advanced-Features/Performance-Tuning.md#memory-throttling
- Slurm Backfill: https://slurm.schedmd.com/sched_config.html#backfill
- Dominant Resource Fairness (Ghodsi et al., NSDI '11): https://www.usenix.org/legacy/events/nsdi11/tech/full_papers/Ghodsi.pdf
- Linux cgroup v2 & PSI: https://docs.kernel.org/admin-guide/cgroup-v2.html · https://docs.kernel.org/accounting/psi.html
