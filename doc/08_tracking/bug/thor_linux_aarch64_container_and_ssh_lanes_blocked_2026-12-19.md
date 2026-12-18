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
