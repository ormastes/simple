# Caret and agy on Linux Podman

**Status** `AUTHORED` · [Executable spec](../../../../../../test/03_system/app/orchestrator/feature/caret_orchestrator_container_agy_linux_acceptance_spec.spl) · [Operator guide](../../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `711c99f8dcebbcda997b9a60b955d7a20fd0e7ba29e48a2157680e073bb6b5bb`

## Prepare the Linux host

Use rootless Podman with a local image. Set `SIMPLE_PODMAN_SMOKE=1`, `SIMPLE_PODMAN_AGY_IMAGE` to that image and `SIMPLE_BINARY` to an absolute self-hosted runtime path. The first two scenarios require `agy` on PATH and a reachable authenticated peer inside the container with `HOME=/tmp`. A missing prerequisite can block a scenario.

## Expected scenarios · REQ-ORCH-CARET-AGY-001 through REQ-ORCH-CARET-AGY-003

1. Resolve the fixture host and start the same-host orchestrator. Launch agy in a container with an isolated worktree. Confirm the repository rejects writes, the worktree accepts them and the container returns `HELLO_WORLD`. Close by container name and check for leftover worktrees, attempt files and runtime directories after shutdown.
2. Crash the agent, then close by roster index. List crashed attempts. Verify Podman rejects relaunch without replacing the attempt. After shutdown check the retained session record and uncommitted work before fixture teardown.
3. Run the independent sandbox canary. Verify a read-only bind mount rejects writes and device creation fails with `EPERM`. Confirm the canary containers have been removed.

The canary alone cannot qualify provider execution or remote worker placement.

## Run the spec

From the checkout root, use a self-hosted Simple runtime.

```sh
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/caret_orchestrator_container_agy_linux_acceptance_spec.spl --mode=interpreter
```

Record the executed count and any blocked examples separately. This manual describes expected outcomes.
