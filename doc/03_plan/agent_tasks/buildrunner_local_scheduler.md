# Agent Task Breakdown: BuildRunner Local Scheduler & Memory Pressure

- **Lane scope:** Narrow BuildRunner local scheduler implementation (`src/app/buildrunner/local_scheduler_*_v1.spl`, `host_slots_v1.spl`, `cli.spl`, `src/app/bootstrap_builder/cli_args.spl`, matching specs, and SPipe docs).
- **Sidecar lanes:** `N/A` (single cohesive lane; no parallel fan-out required).
- **Merge owner:** Primary agent in isolated worktree `/tmp/wt-buildrunner-scheduler-plan-20261229`.
- **Final reviewer:** Primary agent self-review on PR diff against `origin/release/1.0.0` before `--admin` merge.

## Tasks

1. Save design plan verbatim and author SPipe research/requirements/NFR/architecture/design/plan/guide docs.
2. Implement `local_scheduler_types_v1.spl`, `local_scheduler_core_v1.spl`, and `local_scheduler_probe_v1.spl`.
3. Implement `local_scheduler_daemon_v1.spl` and `local_scheduler_client_v1.spl`.
4. Wire `host_slots_v1.spl`, `cli_args.spl`, and `cli.spl` (opt-in `--local-scheduler-dir` + `scheduler-*` subcommands).
5. Write unit, integration, and SPipe system specs; generate `doc/06_spec/.../buildrunner_local_scheduler_spec.md`.
6. Run all tests, `spipe-docgen`, `direct-env-runtime-guard.shs`, `doc/06_spec` layout guard, line-count/stub checks, and `native-build` smoke check.
7. Push `work/rel100-buildrunner-local-scheduler-plan-20261229`, open PR against `release/1.0.0`, review, merge, and clean up worktree.
