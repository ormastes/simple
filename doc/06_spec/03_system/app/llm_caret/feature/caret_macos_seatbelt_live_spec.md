# Caret Suite macOS Seatbelt Live Specification

> System specification manual for real macOS `/usr/bin/sandbox-exec` kernel enforcement of Caret Suite (`cs`) isolated git worktrees (`cs_worktree_create_v1`), Seatbelt preparation (`cs_container_prepare_macos_seatbelt_v1`), runner generation (`cs_container_write_runner_v1`), crash reconciliation, relaunch (`cs_container_prepare_relaunch_for_os_v1`), and clean close.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

## Overview

- **Requirements**: `SC-MAC-001`, `SC-MAC-005`, `SC-MAC-007`, `REQ-ORCH-WIN-MAC-003`.
- **Kernel Confinement**: Uses real macOS Seatbelt (`/usr/bin/sandbox-exec -f profile.sb`) over canonicalized `/private/tmp` temporary workspaces and detached git worktrees created by `cs_worktree_create_v1`.
- **Lifecycle**: Covers read-only `repo_root` vs writable worktree/attempt `TMPDIR` enforcement, `--container-network none` `(deny network*)` enforcement, crash reconciliation preserving worktrees, `cs_container_prepare_relaunch_for_os_v1` recovery, and clean teardown via `cs_container_close_record_v1`.

## Scenarios

### Caret Suite macOS Seatbelt live kernel enforcement

#### allows reading repo_root while Darwin kernel denies writing repo_root outside the worktree (AC-1)

- Create an isolated git repository and detached worktree via `cs_worktree_create_v1`, then prepare a Seatbelt runner via `cs_container_prepare_macos_seatbelt_v1`
  - Expected: `cs_container_request(["--container", "macos-seatbelt"]).error` is `""` and `prep.is_ok()` is `true`
- Execute generated `run.sh` to read `repo_root/README.md` into the worktree and attempt writing `repo_root/seatbelt_forbidden_probe`
  - Expected: `run.sh` exits non-zero, `wt/repo_read.txt` contains `"seatbelt-read-ok"`, and `repo_root/seatbelt_forbidden_probe` does not exist

#### allows writing inside detached worktree and attempt TMPDIR and records exit_code 0 (AC-2)

- Prepare a detached worktree, construct `MacosSeatbeltSessionSpecV1`, generate argv via `macos_seatbelt_run_argv_v1`, and emit `run.sh` via `cs_container_write_runner_v1`
  - Expected: `run_path` ends with `"/run.sh"`
- Execute `run.sh` writing `wt/wt_probe.txt` and `$TMPDIR/tmp_probe.txt`, then close with `cs_container_close_record_v1`
  - Expected: `exec_res.2` equals `0`, both probe files hold expected content, `attempt_dir/exit_code` equals `"0"`, and close removes both `wt` and `attempt_dir`

#### enforces network none, reconciles crash with preserved worktree for relaunch, and cleans up on close (AC-3)

- Bind a local `127.0.0.1` `TcpListener`, prepare `--container-network none`, and inspect generated `profile.sb`
  - Expected: `req.network` equals `"none"` and `profile.sb` contains `"(deny network*)"`
- Attempt `/usr/bin/nc -n -z -w 1 127.0.0.1 <port>` inside `run.sh` and reconcile
  - Expected: `run.sh` exits non-zero, `cs_container_reconcile_v1` marks state `"crashed"` with `wt` preserved, and non-forced close returns `false`
- Relaunch preserved worktree via `cs_container_prepare_relaunch_for_os_v1` and close cleanly
  - Expected: relaunched `run.sh` exits `0`, writes `wt/relaunch.txt`, reconciles as `"exited-clean"`, and removes both `wt` and `relaunch_rec.attempt_dir`

</details>
