# Simple Orchestrator release progress and remaining work

Snapshot taken 2026-11-26 (Asia/Seoul) against `release/1.0.0` at
`7035e24b2679a83499cd6c841514b75b5cdd9c72`. Update this plan when a gate
changes state and record the source revision and supporting evidence.

For the Windows & macOS cross-platform Caret + Orchestrator verification and
fix matrix (`src/app/orchestrator/**`, `src/app/llm_caret/**`), see
[orchestrator_caret_windows_macos.md](orchestrator_caret_windows_macos.md).

## Status — 2026-11-29 (Claude session)

Against `release/1.0.0` at `16af389b28d`. Spec evidence below is from the
**Rust seed interpreter (diagnostic)** unless a row says otherwise; none of it
is native qualification.

### Done since 2026-11-27

- **Qualification spec pre-run:** all 137 specs in the native-qualification
  inventory ran on the seed. The fix PRs that landed:
  - #12339 fixed four specs.
  - #12375 fixed `dir_remove`, so `remote_run_settle_v1` passes 9/9 and
    `remote_run_drive_v1` 37/37. The drive spec takes about 1522 s, all of it
    Ed25519 signing, so it needs a timeout above 900 s.
  - #12383: six specs report BLOCKED instead of failing (todo 494: Windows
    route/root fixtures; todo 495: caret/local controller binaries are not
    built before the specs run).
  - #12389 made the helper journal 0600 under any umask and fixed three stale
    fixtures; `fv2_wave6` is deferred (#12394).
  - #12395 corrected the quarantined-reopen spec to the owner decision. The
    product keeps `Uncertain`, and a normal reopen releases it.
- **Qualification script:** #12340. The peer build runs in its own
  session/scope and its whole process tree is killed and reaped on timeout,
  error, or exit.
- **Runtime/seed fixes:**
  - #12336: `rt_bytes_to_text` handles slot arrays, which fixes `sha256_text`
    returning nil.
  - #12348: an audit of the C runtime's duplicate symbols, plus a twin-body
    gate.
  - #12346: the seed gained nine libc externs.
  - #12324/#12331/#12335: `byte_len` method resolution.
  - #12356: an `is_none` typing fix in `pure_adapter_v1`.
- **Host config:** #12334 moves Host unit settings into the root-owned
  `/etc/simple-host/host.sdn`; the unit carries no `SIMPLE_*` environment.
- **Guest live rows (Podman in a QEMU guest)** pass five checks: SSH, broker
  install, launch template, argv digest, and busybox run. Workspace
  start/stop/destroy needs a newer compiler.

### Self-hosted compiler lane (P3 → P3 → P4)

Lane `/home/yoon/dev/p3p3-lane-20261128`; Stage 2 sha `c7c151462a20`.

| Step | State |
|---|---|
| P3a | **Built.** `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib). `--version`, hello and a 3-check program pass. MIR used 1–3 joined shard workers; dropped-worker claims were re-released by hand. |
| P3b (P3a builds itself) | All 1648 modules went through MIR with 0 failures (1522 objects). **Packaging failed** (`library-unit dyn-lib packaging failed: ... missing manifest`). The objects were later deleted to free disk. |
| P3b root cause | Compiler bug: text params and captures of a `fn(text) -> text` lambda are lowered untagged. Stage 2 has it, so P3a inherits it. It is fixed upstream by `5c1fcf2254a`, after the lane's frozen tree. Record: `doc/08_tracking/bug/self_hosted_lambda_text_params_lowered_untagged_2026-11-29.md`. |
| P3b next (owner decision 2026-11-29) | Rebuild P3b from P3a once disk allows (about 3 h), keeping its cache until it is linked, then package it with Stage 2 or link it by hand. The result is **diagnostic only**: P3a still carries the lambda bug. |
| P4 (full CLI, built by P3a) | Killed at 08:19 by its 60G cgroup cap. One MIR worker held about 52 GB of whole-closure HIR. Four modules also failed; tagged `@workaround` patches are saved in the lane as `frozen-tree-workarounds-20261129.patch` (three are frozen-tree drift; `engine2d` is an Option-narrowing bug). |
| HIR shard workers | Refused for the dynlib P3a: the `$ORIGIN` RUNPATH fails the executable pin, so HIR runs serially in-process. Record: `doc/08_tracking/bug/p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29.md`. |
| Host | The root disk is at 100%, and a cleanup of temp files and stale worktrees is running. Other sessions' bootstraps hold about 46 GB of RAM. |

### Remaining, in order

1. Free the disk; rebuild and link P3b; sanity-check it and compare it with
   P3a.
2. P4 full CLI, with a cap of 75–80G or more. Sanity: `--version`, `test` with
   executed>0, hello native-build, `sha256_text`. A compiler without the
   lambda bug needs a P3a rebuilt from the fixed tree.
3. `sh scripts/check/run-orchestrator-native-qualification.shs <P4 bin>`.
4. Guest live Podman workspace start/stop/destroy rows and the container specs
   on the native binary.
5. Remove workarounds whose fixes are verified on rebuild, including
   `lb_byte_len`.
6. Seed-only gaps stay as TODO, labelled "Rust seed interpreter, diagnostic":
   - `host_agent_terminal_context_v2` needs `gettid`;
   - `host_service_runtime_v2` needs `rt_local_unix_listen_v1`;
   - `host_signed_prepare`;
   - `host_service_storage_v3`;
   - `host_execute_request` (UTF-8 byte limits);
   - `linux_service_native_identity_v3` needs the main-thread policy.
7. Windows rows are out of scope for this lane.

### 2026-11-30 P3a native run

Against `release/1.0.0` at `8e07e1ed363`, on this aarch64 host. The compiler is
P3a, `p3p3-lane-20261128/build/phase3-a/simple` (dynlib, sha256
`480241e1fa8d…`, built from the frozen tree `be698e8279c`). It is not
`s2/simple`, which is Stage 2 (`c7c151462a20…`). Every build ran under
`systemd-run --user -p MemoryMax=16G` with `--threads 4`. Every row except
the two plain rows also passed `--backend llvm --runtime-bundle core-c-bootstrap` and
`--runtime-path s2/runtime`. Every peer row inherits the P3a lambda-text bug
recorded above. No sudo was used, and no stage or bootstrap build was
started. Evidence logs are in `/home/yoon/dev/orch-p3a-evidence-20261130/`
(not committed).

| Row | Command | Result | Evidence |
|---|---|---|---|
| Peer build, plain | `P3A native-build src/app/orchestrator/main.spl --threads 4` | **FAIL** (rc=1) at SCV admission: `snapshot-chunk-publish-failed:src/app/__init__.spl`, with 0 chunks written. | `build1.log` |
| SCV self-reap (root cause) | `strace` of the above | Observed: the coordinator `mkdir`s its staging dir `.tmp.<pid>.*`, calls `kill(8×pid, 0)`, gets ESRCH and `rmdir`s its **own** staging dir. The first chunk write then fails with ENOENT. Inferred cause: `scv_compile_snapshot_recover_v1` in the frozen tree runs *after* staging is created, and it has no self-pid guard (current tree: before, with a guard). The parsed `owner_pid!` reaches `process_exists` with the raw `<<3` tagged payload. | `strace4.txt` |
| SCV workaround | `podman unshare unshare --pid --fork --mount-proc` with `ns_last_pid` set so that a `sleep` holds pid 808 and the compiler runs as pid 101 | SCV admission passes. This is an environment workaround only; no source was edited. Every later row except the `SIMPLE_BOOTSTRAP=1` row ran inside this namespace. | `build3-inner.sh` |
| Peer build, default sources | as above, no `--source` | **CRASH** (rc=139) `SIGSEGV` in `driver_entry_sync_resolver_cwd_v1` → `rt_text_eq_any`. Seen only inside the pid namespace. | `build3-attempt-default-sources-segv.log` |
| Peer build, `--source src/app --source src/lib` | | **FAIL** at parse: `PRECLOSED_ALIAS_IMPORT_MISSING …reply_cleanup_v2.spl\|os.apps.smux.runtime_connection_recovery_v5` (needs `src/os`). | `build3-attempt-srcapp-lib.log` |
| Peer build, `+ --source src/os`, file workers | | **FAIL** (rc=1). Parse passed: 989 files across 4 shards. HIR file workers exited 1 with `PANIC: bounds_check intrinsic index=0 len=0` (later `index=6`) inside `lib.common.types`, `lib.nogc_async_mut.io.driver` and `lib.common.contracts.sosix.containment_v1`. These files are unchanged since `be698e8279c`, so a P3a worker-route defect is inferred (seen only inside the pid namespace), not a memory kill: anon was 2.3 GB and `oom_kill` was 0. | `build3-attempt-fileworkers-hirpanic.log`, `ice-from-fileworker-attempt/` |
| Peer build, in-process (`SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`) | | HIR **989/989** in 16 min. MIR runs per staged codegen batch, so go-to-end found 1 failure (E-RTI-004, below) among the ~367 modules it reached; the rest were never lowered. Codegen was **OOM-killed at the 16G cap** at about 370/989 modules (`oom-kill`, peak 16.0 G plus 12.8 G of host swap: `MemoryMax` does not bound swap. | `build3-attempt-inproc-oom16g.log`, `peer7-failures.txt` |
| MIR failure (1 module) | | `app.orchestrator.host_identity_profile_template_v2`: `E-RTI-004: symbol 'HostIdentitySshPathsV1' is not a nominal type with a defining module` for a type imported through a `pub use` re-export. Tagged `@workaround` (import from `host_identity_ssh_projection_types_v1`), kept as a patch outside git. | `workarounds.patch` |
| Peer build, resume with workaround | same in-process route | The E-RTI-004 failure is gone: 0 go-to-end failures through 352/989. Codegen objects were not reused because the source edit changed the SCV snapshot revision, so the whole build reran (HIR 989/989 again). Codegen was **OOM-killed at the 16G cap again** at about 352/989 (`oom-kill`, peak 16.0 G plus 13.5 G swap). **No `simple-orchestrator` peer was produced.** | `build3-attempt-resume-workaround-oom16g.log` |
| `caret-serve` + `caret-client` loopback (native) | `caret/run.sh <peer>`: `caret-serve --runtime-dir … --config servers.sdn`, then client `status`, `shutdown`, `status` | **NOT RUN**: no native peer exists. The script and the same-host `servers.sdn` were prepared and never executed. | `caret/run.sh`, `caret/servers.sdn` |
| Qualification `--only ssh` | `run-orchestrator-native-qualification.shs --only ssh --no-guest` | **BLOCKED with the P3a binary**, by this run's reading of `run_spec` (script line 393), not a script verdict: the ssh row runs `<bin> test <spec>`, and the bootstrap CLI has only `compile`/`native-build`. The hybrid row (Rust seed runner, diagnostic, plus a native `--peer`) was **NOT RUN** because no peer linked. | — |
| Rootless Podman | `podman info`; `podman run --rm docker.io/library/busybox:latest echo hi-from-busybox` | **PASS**: rc=0, `rootless: true`, cgroup v2 with the systemd manager, runc, and busybox printed `hi-from-busybox`. | `podman-info.txt`, `podman-smoke.txt` |
| Workspace start → exec → stop → destroy through the orchestrator client | `caret-client <rt> launch … --container busybox:1.36 --workspace <dir>`, then `close` and `cleanup` | **NOT RUN**: no native peer exists. `caret-client launch` takes `--container` (`caret_session_service_v1.spl:47-72`, the rootless cs container lifecycle, store root overridable through `SIMPLE_CONTAINER_SESSION_ROOT`), so this needs a linked peer, not root. | — |
| Shared-API Linux Podman fresh route | `podman_shared_api_live_spec.spl` | **BLOCKED.** It opens the root-owned `/etc/simple/container` (`linux_machine_policy_owner_v1.spl:443-449`, no caller override), and that path is absent on this host, as is `/var/lib/simple/container`. Missing prerequisite: a root-installed machine policy plus a fresh-owner launch template. | — |
| Peer build, plain + `SIMPLE_BOOTSTRAP=1` (no namespace, `MemorySwapMax=0`) | `SIMPLE_BOOTSTRAP=1 P3A native-build src/app/orchestrator/main.spl --threads 4` | **OOM-killed** at 16.0 G (0 swap) after 2 min, in `phase=source_closure`. There was no SCV-E failure on this route. | `build-bootstrap1.log` |

Remaining for this row set: a peer build that fits in more than 16G, or a
P3a rebuilt from a tree with the SCV recover-order and tagged-pid fixes; the
P3a worker-route HIR `bounds_check` panic; the default-sources SIGSEGV; and
a full-CLI P4 so the ssh spec can run natively.

## Follow-up — 2026-11-26

- The Windows Docker provider landed a live process-isolation smoke test
  through `WindowsDockerRuntimeProviderV1`. The PR reports one passing run on
  Windows build 26300 with the pinned Nano Server LTSC 2025 image using an
  opt-in hosted interpreter path. The shared `WindowsSimpleContainerAdapterV2`
  and enrolled Host service still need live qualification with a native boot
  identity. Native AOT execution, terminal and resource enforcement, and the
  Windows 11 23H2/Server Core 2022 fixture remain separate qualification gates.
  [Windows Docker live run](https://github.com/ormastes/simple/pull/11946)
- The signed helper-authorization spec for **AT-HOST-05** is in a draft PR
  with a passing structural check. If expiry wins, late authorization cannot
  issue a lease. If execution wins, expiry and replay cannot release the
  active reservation. Native
  execution is `NOT_RUN`. Concurrent fault injection and proof at the
  provider launch boundary remain open. [Signed helper spec](https://github.com/ormastes/simple/pull/11942)
- The provisioning draft also passed its structural check. Its native matrix
  was skipped, so retain the same four gates below. Once the admitted native
  runner is published, the signed helper spec can run using its private
  journal fixture while the operator prepares the installed-host fixture.
  Capture native receipts against each PR's verified head.

## Handoff — 2026-11-26 evening (Claude session)

All evidence below comes from the Rust seed interpreter. It is diagnostic only and is not native qualification.

- **Landed on `release/1.0.0`:**
  - #12035: endpoint routing reads only `schema`/`server_config` from a tolerant host file.
  - #12040: the V4 pane binding strict node budget is now 17. It was 16, so every valid binding was refused.
  - #12049: the helper-deadline and gateway-draft node budgets are fixed, and two stale private-import baseline rows are pruned.
- **Landed in #12055 (2026-11-27), unqualified:** the Codex Linux stack (`work/orchestrator-parallel-compose-20261126` at `de58e1997d6`). A resumed Codex session must restart from `origin/release/1.0.0`; the lane branches are superseded. The PR also carries:
  - the V4 node-budget fix;
  - the `remote_pane_view_v1` 35-byte oracle;
  - enrolled-host system specs that now report `pending("BLOCKED: ...")` (exit 6);
  - the SSH loopback verdicts;
  - a fix so the smux V6 owner releases `agent_pane_target` on a detach or cancel of the same run (the review's P1).
- **`primitive_api` ratchet:**
  - Nine internal-only names are no longer `pub`: `linux_agent_admission_v1`, `linux_agent_prepared_v1`, `linux_agent_execute_wire_v1`, `LinuxAgentAdmissionFactsV1` and `dispatch_service_status_v3`, among others.
  - Struct-level `@allow(primitive_api)` on `ServerSshTurnV1` and `OrchestratorValidationReplyV1` also covers their older fields, so a primitive field added later to either struct is not ratcheted.
  - `linux_agent_prepare_wire_v1` and `linux_agent_admitted_invocation_v1` stay `pub` but take values only the now-private entry points produce. Either re-expose the chain for a real consumer or make them private as well.
- **Each run leaks one smux session:** `remote_pane_target_v6` creates an `agent-pane-<digest>` smux session per run, and nothing kills it on detach or cancel. The owner should decide whether it is released with the run.
- **Installer acceptance SSpec:** Codex's uncommitted work from `/tmp/simple-orch-install-acceptance-20261126` (a corrupted-signature refusal plus a genuine install retry) landed together with this handoff. Its unset-fixture path is `pending("BLOCKED: ...")`. It needs `SIMPLE_LINUX_SERVICE_INSTALL_FIXTURE_PARENT`.
- **Ran locally:**
  - Podman session smoke: 5/5, with the entrypoint fixture image.
  - caret-serve/caret-client loopback: status, crashed, cleanup preview and shutdown.
  - Controller journal intent, cancel and foreign-controller refusal.
  - SSH loopback (user sshd on 127.0.0.1:2299): key auth and host-key pinning hold. The round trip is BLOCKED because the seed interpreter lacks `rt_stdin_read`/`rt_stdout_write`, so it needs a compiled `simple-orchestrator` peer.
- **Review P2 items left open:**
  - `agent_run_admission_v1` and `controller_agent_pane_bind_target_v4` have no consumer outside their specs.
  - The remote pane target, turn and dispatch paths are asserted by source-text `index_of` only, so they need state-machine unit specs.
  - Provision reports `installed: false` when the install published but cleanup failed. It still fails closed, and a retry reports `Existing`.
- **Uncapped strict lists** (the owner decides a cap or budget): `remote_run_author_v1` (`expectedTests` + `toolchainInputs` exceed about 227), `storage_view_v1` meta volumes, the `cs_container_lifecycle_v1` host-worktree argv, `caret_session_protocol_v1` crashed records (170 or more), and `wire_envelope_v1` (budget equals the encoder cap, but whether they count the same is unverified).
- **Root alone does not unblock the Linux host rows (checked 2026-11-27).** On the Rust seed interpreter, `linux_machine_policy_open_v1()` fails with `unknown extern function: gettid` before it reads `/etc/simple/container`. Installing the root-owned profiles would not change that, so the host was not modified. These rows need a native binary from a qualified self-hosted compiler, run in a dedicated guest per `linux_fixture_preflight.md`.
- **Blocked rows. Each needs its owner, a prerequisite and the exact resume command:**

| Row | Owner | Prerequisite | Resume |
| --- | --- | --- | --- |
| Native runner qualification | Bootstrap owner | Source-matched self-hosted CLI deployed. Stage-2 verification of `06ba866385d5`: `compiler_cli_build` TIMEOUT (21603 s), `test_runner_build` FAIL at library-unit packaging, still failing on `3dd00937c329`, which contains the `9acdac6f849` workaround; the CLI build there failed with `FILE-WORKER-E-CLOSURE-INCOMPLETE` (`doc/08_tracking/bug/stage2_test_runner_libunit_project_name_missing_2026-11-27.md`) | `sh scripts/bootstrap/bootstrap-from-scratch.sh`, then `sh scripts/check/run-orchestrator-native-qualification.shs bin/simple` (runs every listed spec, the SSH round trip and the guest wrapper; verdicts in `build/orch-native-qual/last-run.txt`) |
| Enrolled Linux Host (provision, startup, V6 attach, installer) | Linux host operator (root) + bootstrap owner | `/etc/simple/container` profiles, a systemd unit with `Delegate=yes`, protected key and credential stores, the six `SIMPLE_LINUX_PROVISION_ACCEPTANCE_*` variables, `SIMPLE_LINUX_ATTACH_V6_READY`, `SIMPLE_LINUX_SERVICE_INSTALL_FIXTURE_PARENT`, per `continuation_20261116/verify_queue/linux_fixture_preflight.md` | `sh scripts/check/run-orchestrator-native-qualification.shs --only cited --no-guest <self-hosted simple>` runs these three with the other cited specs and reports their unset-fixture state as `BLOCKED`. With the fixture exported, the same command gives the real verdicts. The dedicated guest run is `sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>`, which the runner calls last when that script exists |
| Caret SSH gateway / real remote host | Orchestrator verification | A compiled `simple-orchestrator` peer and the `SIMPLE_CARET_SSH_ACCEPTANCE_*` fixture | `sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest <self-hosted simple>` (builds the peer, starts and stops the user sshd on 127.0.0.1:2299, generates the `SIMPLE_CARET_SSH_ACCEPTANCE_*` fixture). Add `--peer <compiled simple-orchestrator>` to reuse a peer. A real remote host still needs an operator-supplied fixture and `bin/simple test` on the spec |
| Shared-API Linux Podman route (workspace, limits, exec/TTY, cleanup) | Container owner (root) | Installed machine policy under `/etc/simple/container` and `/var/lib/simple/container`, an operator-supplied fresh-owner launch template (no in-repo producer), and a registry-pulled `busybox:1.36` (its RepoDigest is the default image; the route pulls it). Live spec authored, not yet run live: `test/03_system/app/container/feature/podman_shared_api_live_spec.spl` (6 cases: workspace bind + read-only, cgroup CPU/memory, workload stdout/exit, primary TTY, label-exact cleanup, pre-effect refusal). Seed 2026-11-27 on this host: rc=6, `outcome=BLOCKED ... executed=6 ... blocked=6`, reason `installed Simple Container machine policy missing: /etc/simple/container`. API gaps: the fresh route's first profile refuses build roots and terminal modes, so the workspace and TTY cases are expected to fail until a workspace or primary TTY is reachable without an admin-signed manifest; secondary exec refuses TTY and needs an issued exec admission; the seed's policy open fails on `gettid` | In the guest VM as root, with the self-hosted binary: `SIMPLE_PODMAN_SMOKE=1 bin/simple test test/03_system/app/container/feature/podman_shared_api_live_spec.spl`. Other inputs default, or come from `/etc/simple/podman-live-spec.env` (`SIMPLE_PODMAN_LIVE_ENV_FILE`): `SIMPLE_PODMAN_LIVE_IMAGE`, `SIMPLE_PODMAN_LIVE_TEMPLATE` (default `/etc/simple/podman-live-launch-template.sdn`), `SIMPLE_PODMAN_LIVE_WORK_ROOT` (default `/var/tmp`) |

### Enrolled Linux Host guest VM (how-to, 2026-11-27)

A dedicated Ubuntu 24.04 arm64 KVM guest (EDK2 pflash firmware, 8 vCPU / 8G,
SSH `127.0.0.1:2225`, passwordless sudo inside the guest only) carries the
OS-level fixture for the Enrolled Linux Host and Caret SSH rows. The wrapper is
`scripts/check/check-linux-orchestrator-host-qemu.shs`. Resume, unattended,
once a self-hosted compiler exists:

```sh
sh scripts/check/check-linux-orchestrator-host-qemu.shs --provision && \
  sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <self-hosted simple>
```

- `--run-specs` provisions first when there is no saved overlay. It boots a
  throwaway `run.qcow2` over `build/linux-orch-guest/provisioned.qcow2`, runs the
  five specs as root and writes `build/linux-orch-guest/last-run.txt`. Then it
  shuts the VM down. It exits 1 on a spec FAIL and 2 on a wrapper error, a
  timeout, or a missing or inconclusive verdict. BLOCKED is reported as its
  own status and exits 0.
- The fifth spec is `test/03_system/app/container/feature/podman_shared_api_live_spec.spl`.
  `--run-specs` follows its header order:
  1. installs `test/fixtures/container/podman_live_spec.env` as
     `/etc/simple/podman-live-spec.env`;
  2. pulls `docker.io/library/busybox:1.36`, so the image has a registry
     RepoDigest;
  3. runs `podman_live_launch_template_gen.spl` with the same `GUEST_RUN_ROOT`
     the generated fresh-epoch profile pins (generated first); needs `TEMPLATE OK`;
  4. runs the spec.

  Its workspace and TTY cases are a filed gap and are expected to FAIL.
- `--provision` provides the following:
  - podman 4.9.3 with `busybox:1.36` pre-pulled.
  - cgroup v2, and the static account `simple-host` (950:950) with subuid and
    subgid `200000:65536`.
  - podman, `simple-podman`, the socket units and `user@950.service`, all masked.
  - `/etc/systemd/system/simple-orchestrator-host.service` with `Delegate=yes`.
    It is not enabled. `ExecStart` runs `$SIMPLE_HOST_EXEC`.
  - `/etc/simple/podman-live-spec.env`, installed from the shipped fixture.
  - `/etc/simple/container`, `/var/lib/simple/container`, and the protected key
    and credential stores under `/srv/simple-fixture`. The key store is left
    empty; `--run-specs` fills it (below).
  - `/etc/simple-host/host.sdn` (root:root 0644; since 2026-11-28, owner decision: the Host unit carries
    no `SIMPLE_*` environment) with the six `provision*`, four `attach*`, `serviceInstallFixtureParent`
    and five `caretSsh*` keys, read by `linux_host_config_v1`. Before that these were `SIMPLE_*`
    variables in a unit environment file.
- **Signed fixtures (2026-11-27).** Before the specs, `--run-specs` runs
  `test/fixtures/orchestrator/enrolled_host_signed_fixture_gen.spl` with the
  given binary. It prints `FIXTURE OK|BLOCKED|ERROR <class>` and ends with
  `FIXTURE DONE`. An `ERROR` or a missing `DONE` counts as FAIL; a `BLOCKED`
  line is reported on its own. **The hook is authored and NOT_RUN**: no guest
  run has executed it yet. The generator itself ran on the seed in a temp tree.
  It wrote the keys, dispatch root, authority policy and Caret request, and
  reported the binding BLOCKED. A second run refused with
  `dispatch-install-immutable-mismatch` and left the keys unchanged. The first
  spec, `test/03_system/app/orchestrator/feature/enrolled_host_signed_fixture_spec.spl`,
  checks the same producers: generate, decode, verify, and refuse a tampered or
  wrong-key copy (`ISSUER_SIGNATURE_INVALID`). Seed result, 2026-11-27:
  `outcome=BLOCKED executed=10 passed=7 failed=0 blocked=3`. **No consuming
  spec is unblocked yet:** `$F/input` stays empty, so provision/startup is still
  BLOCKED on todo 484.

  | Class | Todo | State |
  | --- | --- | --- |
  | Key format | 482 | **Generated (seed).** The issuer reads OpenSSH Ed25519 private files at `controller_authority_key_leaf_v1` names (dir 0700, file 0600), created exclusively. The old openssl PKCS#8 `*.ed25519.pem` keys were the wrong format, and the spec proves the decoder refuses them. `--provision` no longer makes them, and `--run-specs` deletes them. |
  | Authority | 483 | **Generated (seed).** This covers `authority-policy.sdn`, the dispatch root (`controller.sdn`, `dispatch-config.sdn`) installed by `controller_dispatch_config_install_v1`, and the machine-parent copy. On the seed the enrollment issuer signs and the snapshot verifies. **Fixed 2026-11-27:** the installer used to create its files 0666 & ~umask (`rt_file_create_excl`) and then refuse them as `dispatch-file-not-private` unless umask was 077. It now creates them 0600 itself (a 0600 stage published by an exclusive no-follow hard link, `controller_dispatch_config_v1.spl` `dispatch_config_create_private_v1`), independent of umask; the private check is unchanged and a pre-existing 0644 leaf is still refused. `controller_dispatch_config_spec` on the seed under umask 022: 2 of 7 passed before, 9 of 9 after (two new cases). The generator's 0600 pre-write workaround is removed. Native re-check still pending. |
  | Binding | 484 | **Partly generated.** `binding.sdn` is written only when all five pinned inputs exist in `$F/input`. Generated: `engine-policy.sdn` (`linux_oci_engine_policy_encode_v1`, the same bytes the machine policy and profiles pin). Generators written and verified on the seed through the Host loaders with synthetic values: `broker-policy.sdn`, `agent-helper-template.sdn` and `remote-build-helper-template.sdn` (inner `group_process_stream_template_encode_v3`), but the guest prints `FIXTURE BLOCKED helper-templates` because their broker cgroup device/inode/generation, policy digest and executable digests are live measurements with no producer. **BLOCKED: `host-config.sdn` has no canonical encoder** (`host_config_v1.spl` has `decode_host_config` only), so the guest binding stays `FIXTURE BLOCKED binding`. The provider identity is now `enrolled_fixture_engine_identity_v1`: `linux_oci_engine_identity_digest_v1` over the engine policy, podman sha256, UID, roots and `podman --version` (zero storage options); without `SIMPLE_ORCH_FIXTURE_PODMAN_VERSION` the generator prints `FIXTURE BLOCKED provider-identity`. The live observer still has to agree (NOT_RUN). |
  | Caret SSH | 487 | **Generated (seed):** the inspect request (`$F/caret-ssh/request.sdn`) through the gateway codec. The servers config, profile and peer still come from `run-orchestrator-native-qualification.shs --only ssh`. The round trip is still BLOCKED on a compiled peer. |
  | Profiles | 481 | **Generated (seed).** `enrolled_fixture_profiles_v1` writes `machine-policy.sdn` (wire V2, canonical, standalone, principal `linux:uid:<uid>`), `fresh-epoch-profile.sdn` (real machine and engine digests, `vfs`/`cgroupfs`, derived static root, endpoint and cgroup topology, plus `workloadBuildRootPrefix` and `workloadTerminalMode` from PR #12209) and `supervisor-profile.sdn` (`providerPolicy` = canonical installed policy V3 with `execTerminalMode: tty`, activation units incl. `user@<uid>.service`). The spec round-trips all three through their decoders and refuses tampered copies. `--provision` no longer writes the placeholder heredocs; `--run-specs` generates them from the guest's machine-id, service UID/GID, podman path and sha256 and the shipped binary's sha256. The partition cgroup is `/sys/fs/cgroup/system.slice`, where the unsliced `Delegate=yes` unit lives; whether that is the right budget partition is a live check. **BLOCKED:** the installed openers (`linux_machine_policy_open_v1`, `linux_installed_supervisor_profile_open_v1`) still fail on the seed with `unknown extern function: gettid`; guest run NOT_RUN. |
  | V6 requests | 485 | **BLOCKED** on a live enrolled Host. The requests need its association digest, primary plan, signed helper request, pane binding and route READY file. |
  | Installer parent | 486 | **BLOCKED: no generator yet.** The parent holds `fixture-enrollment.sdn` and `fixture-credential.sdn`, which are the binding and credential above, plus host-config, engine-policy, broker-policy and agent-helper-template, the inputs of todo 484. Its consumer also needs `linux_service_native_identity_borrow_v3`, which fails on the seed with `gettid`. |
- `--run-specs` exports a path variable only when its fixture content exists,
  so a spec whose fixture is still BLOCKED reports BLOCKED rather than FAIL.
- The installed-Host MainPID case needs the supervised AOT route. Set
  `SIMPLE_HOST_EXEC` to the staged spec executable in a unit drop-in.

## On the release branch

- Linux has an OCI lifecycle provider wired into CI. The Linux Host V4 service
  can open an installed anchor and handle associated prepare/execute through
  the smux owner. Live signed provisioning and a workspace-backed interactive
  Podman session still need separate runtime evidence.
  [Linux Host V4 startup](https://github.com/ormastes/simple/pull/9745)
- Five modern SSpec suites are merged, with 69 registered source cases across
  daemon dispatch, placement, SDN resources, smux leases and build-runner
  remote reports. The count describes the source inventory. Native results
  for the acceptance run are pending.
  [Daemon](https://github.com/ormastes/simple/pull/9670),
  [placement](https://github.com/ormastes/simple/pull/9671),
  [SDN](https://github.com/ormastes/simple/pull/9672),
  [smux](https://github.com/ormastes/simple/pull/9673),
  [remote reports](https://github.com/ormastes/simple/pull/9674)
- The Stage 2 `MirType.f32` linker fix is merged. The handoff records an
  admitted Stage 2 compiler for its pinned build. The source-matched full
  verification CLI and SSpec runner receipt were still outstanding when
  checked. [Linker fix](https://github.com/ormastes/simple/pull/11873)

## Signed Linux provisioning — four remaining gates

| Gate | Responsible role | Evidence required to close |
| --- | --- | --- |
| 1. Qualify the test runner | Bootstrap owner | Publish the source-matched verification CLI and admitted LLVM AOT SSpec runner/runtime receipt for the queued source revision. |
| 2. Provision a dedicated fixture | Linux host operator | Supply the approved controller, signed enrollment input, protected install and dispatch roots, key and output stores, and approver. Keep credentials and host details outside the repository. |
| 3. Execute acceptance and verify the manuals | Orchestrator verification | Run the signed issuer, enrollment, association and Host currentness cases, including stale epoch or wrong-host refusal. Run the installed-host flow through issue, provision, exact retry and startup. Retain the native runner log and evidence, verify the matching SSpec manuals, and record failed or blocked cases separately. |
| 4. Land and confirm the result | Provisioning PR owner | Review the verified head, resolve findings, merge into `release/1.0.0`, and confirm the merge on the remote branch. |

Source review covers the latest recorded three-file increment of draft
[PR #11928](https://github.com/ormastes/simple/pull/11928) at
`aef677005b88e7e0401668a9f36dc196306a54fb`. Native acceptance for that head
is `NOT_RUN`. A separate installer SSpec change exercises altered-signature
refusal and verifies that exact retry preserves the claim and root manifest.
Its source has been reviewed locally and remains unmerged and `NOT_RUN`.
Coordinate the two changes so the installed-host fixture and cleanup ownership
are exercised at both entry points.

Use the repository's `scripts/bootstrap/run-native-aot-suite.shs` for the
pinned first pass, with explicit LLVM AOT and at most five cores in total.
Run the pure contract cases when the runner is ready. The installed-host case
also needs the dedicated fixture. Record the source revision, compiler and
runner identities, executed cases, outcomes and manual verification beside
the corresponding SSpec inventory.

**Planning estimate:** allow 1–2 working days for the provisioning acceptance
and merge after gates 1 and 2 close, assuming the first pass exposes no
substantial defect. Runner publication and fixture availability have no
confirmed dates.

## Linux acceptance order

The Podman session smoke and signed Host startup can prepare independently.
The inspected Linux host reports Podman 4.9.3. Rootless runtime usability,
delegation and the required local images still need verification on the
designated test host.

| Run | Prerequisites | Evidence |
| --- | --- | --- |
| Signed contract and helper-expiry specs | Admitted LLVM AOT runner and a private journal fixture for the helper spec | Run first as soon as the runner is available. Capture exact-head receipts for the signature, association, currentness and reservation tests. |
| Podman session smoke | Qualified self-hosted runtime, usable rootless Podman, local `busybox:1.36`, and the documented local entrypoint fixture image | Set `SIMPLE_PODMAN_SMOKE=1` and `SIMPLE_PODMAN_ENTRYPOINT_IMAGE` as described in the [smoke manual](../../06_spec/03_system/app/container/feature/podman_session_live_spec.md). Record command override, output, nonzero exit, timeout and cleanup with the opt-in active. Then qualify workspace-backed interactive execution through the shared provider. |
| Signed provisioning and startup | Admitted runner, protected machine policy, approved systemd and Podman units, and six operator-provided `SIMPLE_LINUX_PROVISION_ACCEPTANCE_*` settings | Run the pinned startup spec from PR #11928. Retain issuance and exact-retry receipts, the startup evidence and any outstanding cleanup. |

## Remaining release acceptance

The original release plan has 39 acceptance obligations. The latest source
trace recorded eight with exact test annotations and 31 needing semantic
mapping. Map the remaining obligations to concrete assertions and evidence,
then add only the missing scenarios. Record platform availability per
obligation. The native run must establish the verified pass count and any
remaining failures or gaps.

| Workstream | Next evidence to collect |
| --- | --- |
| Shared daemon, SDN and placement | Run the merged suites and check response loss, exact daemon custody, reservation expiry and replay, and recovery under storage or host failure. |
| Simple Container and host | Qualify the Linux Podman route through the shared API, including workspace, limits, exec/TTY and exact cleanup. Exercise Windows Docker process isolation through the V2 adapter and enrolled Host service. |
| Live remote enrollment, smux and Caret | Exercise authenticated enrollment, SDN-backed placement, one bound terminal stream, detach/reconnect, cancellation races and exact termination with workspace retention. |
| Build/test integration | Run remote result verification and incomplete-result refusal alongside local runner regressions. Confirm that the parent controls verdicts and cache publication. |
| Optional providers | Keep FreeBSD, Apple Linux VM and Kubernetes in separate qualification lanes with their own fixtures and capability evidence. |

The [remote completion plan](simple_orchestrator_remote_completion.md) tracks
operator prerequisites, platform blockers and Todo DB rows. Re-estimate the
full release once the trace is resolved and the platform owners have confirmed
fixtures. The estimate above covers signed Linux provisioning.

## Update 2026-11-27 (late)

- **#12122** (`str_slice` byte offsets) and **#12126** (planning braced qualified re-exports) landed.
  The release-head bootstrap `967f9178950e` no longer hits `FILE-WORKER-E-CLOSURE-INCOMPLETE`.
- **New blocker:** `compiler_cli_build` aborted with `rss-cap-exceeded` (60 GiB). Record:
  `doc/08_tracking/bug/stage2_cli_build_rss_cap_leak_check_closure_2026-11-27.md`.
  Resume with `BOOTSTRAP_VERIFY_MODULE_WORKERS=1`. The `test_runner_build` row (the #12122 fix) is still unexercised.

## Update 2026-11-27 (native qualification prep)

- **Runner:** `sh scripts/check/run-orchestrator-native-qualification.shs <self-hosted simple>`
  runs the 136 `cited` and `inventory` specs (134 before 2026-11-27) of
  `scripts/check/orchestrator_native_qualification_specs.txt` one at a time, then the SSH
  round trip (builds or reuses the peer, generates keys and the `SIMPLE_CARET_SSH_ACCEPTANCE_*`
  fixture, submits one intent, starts and stops a user sshd on 127.0.0.1:2299), then
  `scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>` when present.
  Verdicts go to `build/orch-native-qual/last-run.txt`. Exit 1 on any FAIL, 2 on a script
  error; BLOCKED and NOT_RUN are counted separately and exit 0. `--selftest` uses a fake binary.
- **Stage-2 peer build: NOT BUILT.** Compiler:
  `build/bootstrap/pinned-src/pinned-967f9178950e/.simple/storage/build/bootstrap/stage2/aarch64-unknown-linux-gnu/simple`.
  Command: `SIMPLE_BOOTSTRAP=1 SIMPLE_CACHE_SCOPE=orchpeer-20261127 systemd-run --user --scope -q -p MemoryMax=30G timeout 14400 <stage2> native-build src/app/orchestrator/main.spl --threads 4 -o <out>`.
  - First error: `cold HIR receipt capture failed: cold-hir-abi-unresolved:unresolved-inference:0:0:declaration=constant:PURE_CONTAINER_BACKEND_V1`
    in `src/lib/common/contracts/container/pure_backend_v1.spl`. Worked around by stating `: text`
    on the two alias constants (bug `p3_cold_hir_unresolved_public_interfaces_2026-10-05`).
    The failed build did not exit: it logged `phase 3 FAILED` three times and was still
    spawning workers 36 minutes in.
  - After the workaround the build compiles cleanly but too slowly. The pool estimates
    43.5 GB per HIR worker against the 30 GB cap and degrades to one serial worker:
    21 objects in 30 minutes, about 75 s per unit, so roughly 20 h for the 976 modules.
  - More parallelism under 30 GB is OOM-killed by the cgroup (rc=143, no compiler message):
    8 or 6 parse shards, and 4 shards with `SIMPLE_HIR_SHARD_WORKER_KB=6000000`.
  - Resume on a free host: `ORCH_QUAL_MEM_MAX=64G sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest <self-hosted simple>`.
    The parallel path above 30 GB is unverified.
  - Build 3 also logged `[parser_error] std/nogc_async_mut/container/pure_adapter_v1.spl line 80:9`
    and `108:9` (non-fatal there). Check them when a peer links.
- **SSH round trip: still BLOCKED on the compiled peer.** The fixture and transport were
  re-checked with the seed as both runner and peer (diagnostic only):
  `SPEC FILE VERDICT: test/03_system/app/orchestrator/feature/caret_configured_ssh_gateway_spec.spl outcome=ERROR declared>=1 executed=1 passed=0 failed=1 skipped=0 blocked=0 dropped=0`,
  with one peer invocation of `gateway-stdio-v1` over SSH. This is the known
  `rt_stdin_read`/`rt_stdout_write` gap, not a native result.
- **Seed diagnostic of the `cited` group** (`--only cited --no-guest`, Rust seed, not qualification):
  3 PASS (`oci_execution_options_effects_spec` 11/11, `host_identity_v1_spec` 27/27,
  `server_ssh_v1_spec` 14/14), 2 BLOCKED (`host_linux_provision_startup_v3_spec`,
  `linux_agent_attachment_v6_spec`), 2 FAIL:
  - `linux_service_native_identity_v3_spec` 3 failed: `unknown extern function: gettid` (seed limitation).
  - `simple_container_api_v2_spec` 2 failed: it reads `build/simple-container-api/linux-case.sdn`
    and `windows-case.sdn`, which nothing in the repo creates, and unwraps the error instead of
    reporting `pending("BLOCKED: ...")`. Until the fixture exists or the spec is changed, the
    runner exits 1 on this host.

## Seed-only evidence awaiting native re-qualification (2026-11-27)

The results below come only from the Rust seed interpreter. Each must be
re-run with a self-hosted CLI deployed by `sh scripts/bootstrap/bootstrap-from-scratch.sh`.
`<bin>` is that self-hosted `simple`.

| Todo | Capability | Owner | Seed result being re-checked | Resume |
| --- | --- | --- | --- | --- |
| 488 | The orchestrator spec list (`scripts/check/orchestrator_native_qualification_specs.txt`) | Bootstrap owner, then orchestrator verification | `cited` group: 3 PASS (`oci_execution_options_effects` 11/11, `host_identity_v1` 27/27, `server_ssh_v1` 14/14), 2 BLOCKED, 2 FAIL (`gettid`; missing `simple-container-api` case files) | `sh scripts/check/run-orchestrator-native-qualification.shs <bin>` |
| 489 | SSH loopback round trip | Orchestrator verification | Key auth and host-key pinning hold. The round trip gives `outcome=ERROR executed=1 failed=1` because the seed lacks `rt_stdin_read`/`rt_stdout_write` | `sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest <bin>` |
| 490 | Podman session smoke | Container owner | 5/5 with the entrypoint fixture image | `SIMPLE_PODMAN_SMOKE=1 SIMPLE_PODMAN_ENTRYPOINT_IMAGE=<image> <bin> test test/03_system/app/container/feature/podman_session_live_spec.spl` (per its smoke manual; neither runner calls it) |
| 491 | Podman shared-API live spec | Container owner (root) | rc=6, `outcome=BLOCKED executed=6 blocked=6` (`/etc/simple/container` missing) | `sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>` |
| 492 | V6 pane-target release fix (#12055) | Orchestrator verification | `runtime_host_pane_target_release_v6_spec` `outcome=OK executed=2 passed=2` | `sh scripts/check/run-orchestrator-native-qualification.shs --only cited --no-guest <bin>` (the spec is now listed) |
| 493 | Enrolled-host system specs | Linux host operator (root) and bootstrap owner | `pending("BLOCKED: ...")` exit 6 for provision/startup, V6 attach and installer; `enrolled_host_signed_fixture_spec` `outcome=BLOCKED executed=10 passed=7 blocked=3` | `sh scripts/check/check-linux-orchestrator-host-qemu.shs --provision && sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>` |
