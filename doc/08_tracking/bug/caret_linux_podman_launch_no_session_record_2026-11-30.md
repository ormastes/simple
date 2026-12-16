# Caret Linux Podman launches write no session record; shared-API Podman gate refuses root, but the guest runs it as root

Status: SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f13b8e11639c04602083e9b465e0b6649f94ac7c/doc/08_tracking/bug/db/caret_linux_podman_launch_no_session_record_2026-11-30.sdn)
  are fixed in tree: (1) `_cs_launch_in_container` now saves a `CsContainerSessionRecordV1`
  (`4ce5e0e95ef`); (2) `podman_shared_api_live_spec.spl` and
  `scripts/check/check-linux-orchestrator-host-qemu.shs` run gate 1 as the non-root
  `simple-host` principal (`b72ad02ccaa`). Live QEMU guest / rootless Podman verification
  remains pending (`podman` and `/etc/simple/container` + `/var/lib/simple/container`
  absent on host).
- Severity: P2. A crashed Linux container session can never be listed, cleaned up or relaunched
  through the orchestrator, and a `--worktree` worktree is leaked after shutdown.
- Found: 2026-11-30 on `release/1.0.0` at `71eff78f46d`, aarch64 Linux, rootless Podman
  (cgroup v2, runc). Runner: **Rust seed interpreter, diagnostic**
  (`cargo-target-wr-seed1126b/release/simple`, sha256 `fb80903917d6…`). It interpreted
  `src/app/orchestrator/main.spl` for both `caret-serve` and `caret-client`.

## 1. Linux `--container` launch: no `CsContainerSessionRecordV1`

### Observation

The flow was `caret-serve`, then `caret-client launch codex --container docker.io/library/busybox:1.36
--container-network none --workspace <dir> --version`. Then `inspect`, `close`, a crashing launch
(`--worktree --nonexistent-crash-flag-xyz`), `crashed`, `shutdown`, and `status`.

- The container really runs. `podman events` shows `create`, `init`, `start`, `attach`, `died` and `remove`
  for `cs-caret-orch-<hash>-a1`. The journald log driver shows `codex-cli 0.172.0`, and `inspect`
  shows the same text on the pane screen.
- The `launch` reply is `ok: true, status: launched` with
  `containerName: "", worktreePath: "", attemptDir: ""`. The container name appears only in the
  `outcome` text (`... inside container cs-caret-orch-<hash>-a1`).
- `inspect` reports `containerState: none` and `worktreePath: ""`.
- The crashing launch exits non-zero inside the container (`error: unexpected argument
  '--nonexistent-crash-flag-xyz'`). `crashed` still returns `crashedCount: 0, containers: []`,
  so `cleanup <id>` has nothing to target.
- After `shutdown` the owned worktree is still present. It is in `git worktree list` and under
  `<SIMPLE_CONTAINER_SESSION_ROOT>/cs-caret-orch-<hash>/worktrees/a2`.

### Cause

`_cs_launch_in_container` (`src/app/llm_caret/cs_dashboard.spl:1109`) is the Podman path. It spawns
the pane and calls only `cs_container_mark_launched` (`:1161`). It never saves a
`CsContainerSessionRecordV1`. The macOS Seatbelt path (`_cs_launch_macos_seatbelt`, `:1037`) and the
host-worktree path do save one. Several readers depend on that record, so a Podman launch is
invisible to all of them:

- the orchestrator `launch`, `close` and `inspect` replies
  (`src/app/orchestrator/caret_session_service_v1.spl:267,355,416`);
- `cs_container_reconcile_v1` and `cs_container_crashed_records_v1`;
- `cs_reap_containers` (`cs_dashboard.spl:1168`), which therefore never removes an owned worktree.

Relaunch is refused off macOS
(`cs_container_lifecycle_v1.spl:542`). A fix needs a Podman-backend record. Its state must come from
the engine's exit status, not from pane liveness, because reconcile marks any dead pane without an
`exit_code` file as `crashed`, and that would also catch a clean `--version` exit.

### Evidence

The runbook `/home/yoon/dev/orch-p4-run-20261130/run_all.sh --steps c --interp` runs this flow.
Its rows are `c-crashed-lists-podman` and `c-no-leftovers`, and both FAIL. Every other row
in step c passes, including `caret_native_loopback_spec`.

## 2. `podman_shared_api_live_spec` gate 1 cannot pass as root, and the guest wrapper runs it as root

`linux_machine_open_v1` (`src/lib/nogc_sync_mut/io/linux_machine_policy_owner_v1.spl:431`) returns
`linux-machine-policy-nonroot-unambiguous-service-credentials-required` for uid 0. Storage open
(`:582`) requires `/var/lib/simple/container` to be owned by the calling uid with mode `0700`
(`service-directory`, `:224`). But:

- the spec header said "run as the dedicated service principal, normally root". It is corrected in
  the same change as this record.
- `scripts/check/check-linux-orchestrator-host-qemu.shs` runs every spec through `sudo` (`:550`), and it
  installs `/var/lib/simple/container` as `root:root 0711` (`:236`).

So in the guest the row can only report BLOCKED (`installed machine policy unavailable`). The paths are
fixed literals with no override. This is by design, so a host run needs a one-time root install that
uses a non-root principal. Not verified live: no guest run was made for this record.

## 2026-12-08 ARM64 verification

- **Status:** `wait-verify` (both code defects fixed in tree; live Podman/QEMU guest verification blocked on host without `podman` or installed machine policy).
- `test/01_unit/app/llm_caret/cs_container_podman_record_spec.spl` (`--mode=interpreter`): **5/5 PASS** (`outcome=OK`).
- `test/01_unit/app/llm_caret/cs_container_lifecycle_v1_spec.spl` (`--mode=interpreter`): **8/8 PASS** (`outcome=OK`).
- `test/03_system/app/container/feature/podman_shared_api_live_spec.spl` (`--mode=interpreter`): **`outcome=BLOCKED`** (0 passed, 0 failed, 6 blocked, exit 6) because `podman`, `/etc/simple/container`, and `/var/lib/simple/container` are absent on this host.
- Verified `scripts/check/check-linux-orchestrator-host-qemu.shs:244-246,611-612,683-691` provisions `/var/lib/simple/container` as `simple-host:simple-host 0700` and invokes `podman_shared_api_live_spec.spl` via `sudo -u simple-host -g simple-host`.
