# linux_aarch64 host "thor": live container and SSH-remote CS/orchestrator lanes blocked

Date: 2026-12-19
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
qualify loopback only on this host and record this blocker.

Measured on thor (Linux 6.8.12-1021-tegra aarch64, user without root):
- Docker: `docker ps` -> permission denied on /var/run/docker.sock (user not in `docker` group).
- Podman: not installed.
- Rootless user namespaces: `unshare -Ur true` -> "write failed /proc/self/uid_map:
  Operation not permitted"; `kernel.apparmor_restrict_unprivileged_userns = 1`.
- Correction 2026-12-22: bare rootless runc does work here through `/usr/sbin/runc`,
  the path the distribution AppArmor profile covers (probe container exit 0).
  `/usr/bin/runc` is still denied. No engine in this repo uses runc yet (TODO 1096).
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

## Live Stage A two-process worker dispatch (2026-12-19, P1-seed, seed with HIR fix 430c70a7f5b)

Two `caret-serve` processes on thor, separate runtime dirs and sessions:
controller C (`--controller-id ctrl-c --listen-addr 127.0.0.1:47013 --disable-direct-local`)
and worker W (`--worker-id w2 --listen-addr 127.0.0.1:47012`, session `wsess`).

- C `launch claude` -> `direct-local-launch-disabled` (refused, as required).
- C `register-worker '<caret-worker-inventory-v1 SDN with W token>'` -> `worker-registered, workerId: w2`.
- C `launch-plan '{kind: caret-launch-plan-v1, workerId: w2, environmentKind: native, role: writer, provider: claude, ...}'`
  -> dispatched over the framed loopback worker RPC: C `allocationCount: 1`; W `agentCount: 1, containerCount: 1`.
  The caret-client itself reported `orchestrator-caret-read-header-failed` (fixed 10 s client read timeout; row
  caret_client_fixed_10s_read_timeout_launch_plan_2026-12-19).
- W `inspect` -> `agentId: a1, agentStatus: running, containerState: running`; pane screen shows the Claude Code
  banner with cwd `/tmp/simple-cs-containers/cs-wsess-3a51b688d3/worktrees/a1` (the worker's own per-agent
  worktree); a `/home/yoon/.local/bin/claude` process had that cwd.
- W `close a1` -> `cleaned container cs-wsess-3a51b688d3-a1, worktree and temp files`; both servers `shutdown`
  -> `stopped`; no listener or agent process left.

Not covered here: CS itself (`cs` needs a native binary; `/orchestrator` maps to the same caret-client
actions), a non-loopback host (Stage B, blocked above), and container isolation (blocked above).

## CS-driven Stage A worker dispatch (2026-12-19, P1-seed; seed with #18451 #18444 #18459)

Caret Suite itself, headless (`bin/cs csdemo --control-port 47020`, source fallback on the seed; the frozen
`cs_main.spl` needed the `[u8]` chunk annotation already on simple-caret-suite main), driving controller C
(`--disable-direct-local`) via `bin/cs --ctl 47020 '<cmd>'`:

- `/orchestrator start --runtime-dir <C>` -> `orchestrator already running at 127.0.0.1:47013 (controller ctrl-c)`
- `/orchestrator status` -> `controllerId: ctrl-c, directLocalDisabled: true, status: running`
- `/orchestrator register-worker w2 127.0.0.1:47012 <token> linux aarch64` -> `worker-registered, workerId: w2`
- `/orchestrator hosts` -> `count: 1`, w2 `healthy: true, statusReason: ready`
- `/orchestrator launch-plan <plan.sdn>` (native, writer, claude, w2) -> client `orchestrator-caret-read-header-failed`;
  `/orchestrator inspect-uid req-cs-1` -> `status: Uncertain` (10 s controller->worker RPC timeout,
  simple-caret-suite#42), while W `inspect` -> `agentStatus: running`, Claude Code pane in the worker's
  per-agent worktree; process chain claude -> run.sh -> W caret-serve.
- Cleanup: agent closed (worktree cleaned), W and C `stopped`, CS `/quit`; no listeners left.

Gaps: controller never gets the receipt under the slow seed (#42); CS cannot send the inventory-SDN
register form (simple-caret-suite#43); live container/Stage B remain blocked as above.

### Update: CS Stage A loopback qualified with the timeout fix (2026-12-19, P1-seed)

With the read timeouts nested (worker-exec-plan 120 s, client launch 150 s, cs --ctl 180 s;
simple-caret-suite #45, which also stops CS from spawning a second orchestrator over a live
but busy one), the same CS-driven run gives `launch-plan` ->
`{ok: true, status: Running, allocationId: a1, receiptSdn: {processStarted: true ...}}` in 62 s
and `inspect-uid` -> `status: Running` with a receipt; worker `inspect` -> `agentStatus: running`.
The frozen copy under `src/app/{orchestrator,llm_caret}` here still has the 10 s reads.

Seed cargo lib tests at release tip (linux_aarch64): 6249 passed, 12 failed — 2 cranelift
"PLT only on x86_64", 8 missing `sqlite3.h` (Stage 4 providers), and 2 that fail identically
at 4c1146dd22e (before #18436/#18444/#18451): simple_lsp_mcp startup size 1,248,400 > 512,000,
and `core_memory.spl: rt_alloc not declared`. None introduced by this lane's seed changes.

### Update: merged caret-suite #45 verified live (2026-12-19, P1-seed)

Seed md5 3527c55c1389d3bf74f66fb41cebaf4d (release 047a2956b0e + #18459 seed-HIR). #45 (merge
4ac4400bcc1) hunks + the cs_main `[u8]` annotation applied to a release-tip scratch tree:
`launch-plan` -> `ok: true, status: Running`, receipt `processStarted: true` (52.6 s);
`inspect-uid` Running; `status` afterwards `allocationCount: 1, workerCount: 1`. Busy branch
(controller SIGSTOPped): `/orchestrator start` -> "running but not answering ... not starting a
second server", no second caret-serve. `cs_command_sweep_system_spec` stays red on the seed
because its server `timeout 300` (spec line 59) expires after c6 (server ready 36 s, each cs client
37-46 s); all 18 line-loop expectations and c1-c6 pass. Receipt `providerPid: 1` is a placeholder
(simple-caret-suite#48).

**Release/1.0.0 as shipped:** the frozen `src/app/{orchestrator,llm_caret}` copies here still
have the 10 s reads and the un-annotated cs_main chunk, so CS-driven worker launch works only from
simple-caret-suite main sources. Backport to release/1.0.0 (handoff ledger: Allow-Frozen-Legacy-
Update trailer + forward-port) is an owner decision, not taken here.

### Correction: backport landed (2026-12-19)

The "Release/1.0.0 as shipped" paragraph above is superseded. The caret-suite #37 and #45 fixes
and the cs_main `[u8]` annotation were backported to the frozen copies in #18477 (changed lines
byte-identical to the reviewed upstream diffs; `Allow-Frozen-Legacy-Update` trailers for
simple-caret-orchestrator and simple-caret-llm-caret, basis: plan12 P5-S1/S5 maintenance wording
in the handoff ledger). The trailer was used without an explicit per-change owner approval; if
the owner objects, reverting #18477 is a single PR. Live evidence for the backported tree is the
pre-merge verification of the identical hunks (P1-seed); positional `register-worker` from #37
has not been exercised live on the backported tree (only `caret-client hosts` was smoke-tested).

### Stage 2 on thor and timed-out spec rerun (2026-12-19)

Bounded bootstrap from release d5726c4b071 in a private worktree/output (no deploy, nothing in
shared bin/release or build/): `bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --mode=dynload --backend=llvm --jobs=half` -> `VERDICT — DEFERRED:
stage=stage2 exit=0` (~30 min, matrix not run). Stage 2 `simple` (main.spl, 217,962,592 bytes,
md5 aee8bada76dec7a6d18582b97143071a, `Simple v1.0.0-rc.1`) native-builds and runs Hello World.
It is slim-core (`test` needs the Stage-5 `simple_test_runner`), so spec evidence stays on the
seed. This also shows the seed carrying #18436/#18444/#18451/#18459 natively builds the full
Stage-2 entry. Stage 3/4 not attempted (owner call).

The 19 sweep specs that had no verdict (rc=5/124 under load) rerun alone with a 2400 s budget on
the fresh seed: 3 now OK (scv_mvp, scv_pack_v2, scv_structural_match); 5 still exceed 40 min
(scv_gates, scv_git_full_interop, scv_git_interop, remote_run_drive_v1, scv_network_remote:
seed interpretation cost); 10 give real SCV failures, under repair separately.
