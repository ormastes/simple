# NFR Requirements: BuildRunner Local Scheduler & Memory Pressure

- **NFR-BLS-001 (CPU-Bound Utilization):** With sufficient eligible CPU-bound work and ample RAM, sustain >= 90% allocation of effective managed CPU slots over active scheduling intervals.
- **NFR-BLS-002 (Memory Safety):** Zero over-admission past guarded RAM boundaries across host, cgroup, and managed limits; zero silent bypass on oversized single actions or stale/unknown capacity probes.
- **NFR-BLS-003 (Fairness & Liveness):** Bound starvation for aged fitting heavy actions even under continuous small-action arrivals; enforce per-client isolation on cancel and output-lock conflicts.
- **NFR-BLS-004 (Adaptive Overhead):** Refresh capacity probes at 1000 ms during steady `normal`/`recovery` operation and 250 ms during `constrained`/`drain`/`emergency` pressure; keep scheduler core pure and allocation-bounded (`<= 64` history entries by default). Zero IPC overhead when `--local-scheduler-dir` is unset.
- **NFR-BLS-005 (Reliability, Hygiene & Boundaries):** Durable atomic SDN lease journaling, generation-fenced release validation, zero direct `rt_env_get`/`rt_process_*` calls outside runtime facades (`direct-env-runtime-guard.shs`), pure-Simple implementation under `src/app/buildrunner/`, every new `.spl` file <= 800 lines, zero stubs (`pass_todo`).
