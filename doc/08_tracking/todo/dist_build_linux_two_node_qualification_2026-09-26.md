# Distributed build: Linux two-node worker qualification

Status: OPEN — reopened 2026-12-19/20 per canonical TODO DB unblock-wave (row 359, 0c09dc4b75b; no missing physical hardware; software/policy/verification work remains). Was: BLOCKED

No issued two-node Linux worker fixture or trusted delegated cgroup v2 host is present in the checked project configuration. The current image worker rejects leader-only V4 observation; the parent verifier rejects before OCI side effects. A Linux worker with scoped credentials and a separately protected result writer is required. The local macOS Docker guest is not native Linux host evidence.

A pure graph wave planner now proposes multiple independent worker slots against a copied capacity ledger and rejects mismatched request/action resources or unrecoverable active-worker routing. Its focused specs are unrun under this session's self-hosted verification cap. The production graph runner still executes remote attempts sequentially; the owner must add a qualified concurrent child-process boundary, persist each admission before dispatch, and reconcile every active attempt before claiming a speedup.

Acceptance: provision and record two Linux worker identities, host/architecture/runtime, pinned engine/image/worker/toolchain digests, writable delegated cgroup v2 with a fresh leaf per ticket, child attach before execution, bounded capture and resources, reaped tree with `populated=0`, authenticated transfer, exact producer/consumer and staged executable bytes, current-fence publication, crash/replay cases, and exact-ID OCI destroy/absence. Any missing proof remains `BLOCKED`; do not grant the V4 capability bit by assertion alone.

Owner handoff: [distributed-build local handoff](../../03_plan/agent_tasks/dist_build_local_handoff_2026-09-26.md). Supply connection details through the normal secure configuration, not this document.

Parallel scheduling and overlap are tracked separately in [TODO 346](dist_build_linux_parallel_wave_qualification_2026-09-27.md). The Mac preflight cannot replace that two-worker Linux receipt.
