# linux_aarch64 host "thor": live container and SSH-remote CS/orchestrator lanes blocked

Date: 2026-12-19
Status: open — BLOCKED (host privilege / external host). Owner decision 2026-12-19:
qualify loopback only on this host and record this blocker.

Measured on thor (Linux 6.8.12-1021-tegra aarch64, user without root):
- Docker: `docker ps` -> permission denied on /var/run/docker.sock (user not in `docker` group).
- Podman: not installed.
- Rootless user namespaces: `unshare -Ur true` -> "write failed /proc/self/uid_map:
  Operation not permitted"; `kernel.apparmor_restrict_unprivileged_userns = 1`.
- sudo: password required (no non-interactive root).
- SSH: no private keys and no known_hosts in ~/.ssh (inbound authorized_keys only),
  so no outbound SSH worker can be enrolled from this host.
- No full-CLI pure-Simple binary for linux-aarch64 (rc-1.0.0-rc.74 is the bootstrap
  CLI: compile/native-build only), and `cs` requires SIMPLE_CS_NATIVE.

Affected (BLOCKED, rc=6 on the seed sweep 2026-12-18): cs_container_launch_live_spec,
podman_shared_api_live_spec, oci_restart_recover_live_spec, cleanup_scope_live_v1_spec,
caret_orchestrator_container_agy_linux_acceptance_spec, linux_service_agent_chain_v4_spec,
host_linux_provision_startup_v3_spec, caret_configured_ssh_gateway_spec, CSO-09 live Stage B
(todo 457), todos 368, 490, 491, 865.

What does run here: CSO-01..CSO-10 in-process simulations (53/53 on the seed after
PR #18436), including CSO-08 Stage A loopback over framed TCP.

Resume when any of: user added to `docker` group; `sysctl
kernel.apparmor_restrict_unprivileged_userns=0`; podman installed; an SSH-reachable
worker (host, user, expected host-key fingerprint) provided in an untracked
servers.sdn; a deployed linux-aarch64 full-CLI Stage-4 binary.

## Live direct-local launch via caret-client (2026-12-19, P1-seed; NOT yet a worker dispatch)

Rust seed with the HIR `Result` identity fix (branch
work/rel100-seed-hir-result-identity-20261219), `SIMPLE_LIB=src bin/simple run
src/app/orchestrator/main.spl`:

- `caret-serve --runtime-dir <dir> --session demo --worker-id w1 --listen-addr 127.0.0.1:47011`
  -> LISTEN 127.0.0.1:47011.
- `caret-client <dir> status` -> `ok: true, listenAddr: "127.0.0.1:47011"`;
  `probe-self` -> worker inventory (linux/aarch64); `hosts` -> `count: 1`, w1 healthy
  (with the CLI verb fix; unfixed, `hosts` is sent raw and answered `action-unsupported:hosts` — orchestrator is frozen here, fix sent to ormastes/simple-caret-suite).
- `caret-client <dir> launch claude` (direct-local handler, caret_session_service_v1.spl:1102 — runs in the controller's own dashboard; the only host is the controller itself) -> `ok: true, status: launched, agentId: a1, outcome: "launched a1 in pane id3"`;
  `inspect a1` -> `agentStatus: running`, pane screen shows the Claude Code CLI banner.
- `close a1` -> `closed a1, worktreeDeleted: true`; `shutdown` -> `stopped`; no listener left.

## Also environmental on thor: git 2.43.0

`src/app/scv/db/git_blob.spl:38` and `settlement_paged_git.spl:21` pass
`--no-lazy-fetch` (git >= 2.44) and deliberately fail closed without it, so the SCV DB
paged/git-blob specs (`scv_db_settlement_queue_it_spec`, `scv_db_git_blob*`,
`scv_db_paged_settlement*`) return `SCVDB_PAGED_GIT_READ` here. Resume with git >= 2.44.
