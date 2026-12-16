# Caret Suite TUI & Container Orchestrator — Completion Report (`release/1.0.0`)

**Date:** 2026-12-14  
**Branch:** `release/1.0.0` (Worktree `work/cso-w4-stage-b-lan-remote-orchestrator-20261214`)  
**Upstream Plan Baseline:** `817586cba6b659ce9103bfb5201916aa53be5f9c`  

---

## 1. Delivered Architecture & Wave History

| Wave | Scope | PR / Commit | Status |
|---|---|---|---|
| **CSO-W0** | Carbon plan/design/requirements/sys_test docs, M0 inventory SDN, P0 `server_config_load_v1` parity, `CSO-01` | `PR #17274` (`b7a6d18f8e0d`) | MERGED |
| **CSO-W1** | Mouse-first TUI (`mouse_router`, `host_picker`, `session_launcher`), SSH setup wizard (`host_setup`), `CSO-02..04` | `PR #17288` (`298361bcd046`) | MERGED |
| **CSO-W2** | Pure-SoSix worker dispatch & single-writer pane mux (`caret_worker_dispatch_v1`, `caret_pane_mux_v1`), remote writer (`remote_pane_writer_v1`), `CSO-05..07,10` | `PR #17288` (`298361bcd046`) | MERGED |
| **CSO-W3** | Dashboard & service wiring (`caret_session_service_v1`, `cs_orchestrator_v1`, `cs_dashboard`, `cs_main`), Stage A `CSO-08` | `PR #17288` (`298361bcd046`) | MERGED |
| **CSO-W4** | `CSO-09` spec & manual, `help_v1.spl` & guide updates, worker-plan `AgentSession` `submit` + `--worktree` + `provider_state` live fixes in `caret_session_service_v1.spl`, live cross-host LAN Stage B run, redacted evidence & teardown | Wave 4 PR (`release/1.0.0`) | COMPLETE |

---

## 2. Live Cross-Host Stage B Verification Summary

Live verification connected a Windows `x86_64` controller (`ctrl-a` with `--disable-direct-local`) across an SSH loopback tunnel to a physical Linux `aarch64` worker (`worker-b`, rootless Podman) on the local network:

1. **Controller & Worker Identity**: `ctrl-a` reported `os=windows arch=x86_64 directDisabled=true`; `worker-b` reported `os=linux arch=aarch64 rt=podman-rootless`. Live host probe (`probe-host --live`) confirmed `healthy=true reason=ready`.
2. **Direct-Local Blocking**: Direct `launch` on `ctrl-a` was rejected with `direct-local-launch-disabled` (no local fallback).
3. **Remote Rootless Podman Launch (`2879 ms`)**: `launch-plan` (`cso-stageb-ctr-1`, image `localhost/simple-caret-agent:1`, arch `aarch64`, `writer` role) dispatched over framed TCP RPC to `worker-b`, retained a valid `AgentSession` manifest in the local controller WAL, provisioned an isolated `--worktree`, and booted rootless Podman container `cs-cs-stageb-377bdb4859-a1` attached to `smux` pane `id3` with receipt `provider_state="unprobed"` (`status=Running`).
4. **Two-Client Attach, Viewer Fencing & PTY Echo (`2921 ms`)**: Attached two clients (`cs-win`, `cs-b2`), granted `epoch=1` writer lease to `cs-win`, confirmed `cs-b2` input rejected (`pane-input-unauthorized`), resized the remote PTY to `120x36`, sent a remote shell command inside the container, and verified the `aarch64` marker returned over `pane-output`.
5. **Control Handoff & Clean Lifecycle (`15941 ms` total)**: Released `cs-win` (`epoch=1`), granted `epoch=2` to `cs-b2`, verified second-writer input echoed via `cs-win` output capture, executed `drain-worker` and `revoke-worker`, and stopped both `worker-b` and `ctrl-a` cleanly.
6. **Provider Qualification Note**: Container execution in Stage B used a disposable shell shim for `codex` inside the rootless Podman container; real interactive LLM provider billing exchanges remain marked `UNTESTED_SHELL_SHIM` in `doc/08_tracking/evidence/caret_suite_orchestrator_stage_bundle_2026-12-14.sdn`.

---

## 3. Clean Teardown & Secret-Zero Verification

- **Ephemeral SSH Keys**: Authorized temporarily using interactive credential login only in memory during session setup (never saved to files, environment dumps, fixtures, or commits) and stripped from `~/.ssh/authorized_keys` on all 4 reachable LAN hosts (`HOST_CLEAN_0` verified across every host).
- **Host & Local Cleanup**: Removed `/tmp/cso-stageb-*` staging directories and disposable Podman containers remotely, deleted local ephemeral SSH directories (`LOCAL_CSO_LEFTOVERS=0`), and verified redacted RFC 5737 addresses (`192.0.2.10` / `192.0.2.20`) in all committed artifacts.
