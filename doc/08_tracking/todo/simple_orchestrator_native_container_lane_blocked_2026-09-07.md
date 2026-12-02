# (simpleorch container) RESOLVED 2026-12-01 — the Linux OCI native-container lane runs real rootless Podman containers on this host; see the 2026-12-01 section

Date: 2026-09-07
Lane: SIMPLEORCH (`.spipe/simple_orchestrator/state.md`)
Owner: whoever holds the SIMPLEORCH lane
Requirement: ORCH-006 (native Linux containers), research §4.2 / §13.5
Status: PARTIAL — host privilege resolved 2026-12-01 and re-verified 2026-12-03 (rootless Podman launches; provider lifecycle, restart/recover and churn PASS on the Rust seed, diagnostic); self-hosted re-run (blocked on P4 interpreter errors), runner-level resume and the 10k churn collector still open

## The row

BLOCKED until this host can start an OCI container: implement and prove the
Linux OCI `native-container` provider (create/start/wait/stop/destroy/recover
against a real bundle), then flip the `native-container` receipts in
`test/02_integration/app/ci/pipeline_runner_spec.spl` from BLOCKED to PASS.

## What is missing

An unprivileged OCI container launch is denied on this machine, measured
2026-09-07. Both available paths are shut:

| path | measured result |
|---|---|
| `docker` (present, `/usr/bin/docker`) | `permission denied while trying to connect to the docker API at unix:///var/run/docker.sock` — the user is not in the `docker` group (`id -nG` -> `yoon adm sudo audio dip plugdev users lpadmin`) |
| `podman` | ABSENT — this is now the DEFAULT engine, so installing it is step one |
| `runc --rootless` (present, `runc version 1.3.4`) | `nsexec-1: failed to unshare remaining namespaces: Operation not permitted`, because `/proc/sys/kernel/apparmor_restrict_unprivileged_userns` is `1`. `newuidmap` is absent, so `unshare -Ur` also fails on `/proc/self/uid_map`. |

The probe in `src/app/ci/pipeline_runner.spl` (`probe_container_lane`) tries
podman, then docker, then runc, and reports the binding constraint of the first
candidate it reaches. With podman absent that is docker:

```
docker-daemon-unreachable: permission denied while trying to connect to the
docker API at unix:///var/run/docker.sock
```

With podman installed but the userns restriction in place it reports the
namespace wall instead, which the same probe reproduces by nesting a mount
namespace inside a user namespace — the operation runc.s nsexec performs:

```
userns-nesting-denied: cannot nest a mount namespace in a user namespace;
runc nsexec fails the same way (unshare: cannot change root filesystem
propagation: Permission denied)
```

## Prerequisite — needs privilege this lane must not take

The default engine is now **podman** (rootless), so the preferred unblock is the
rootless one. Chosen by the machine.s owner:

1. **Preferred — rootless podman:** `apt install podman uidmap` AND lift the
   user-namespace restriction (an AppArmor profile granting `userns create`, or
   `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`). The
   `/etc/subuid` range `yoon:100000:65536` already exists, so `uidmap` plus the
   userns lift is the whole gap. Installing podman ALONE is not enough:
   `newuidmap` is absent and nested namespaces are denied, so rootless podman
   would fail exactly where `runc --rootless` did.
2. **Root fallback — docker:** `sudo usermod -aG docker $USER` (then a new
   login). This gives the lane a root daemon; the probe records
   `privilege: root` so no receipt implies otherwise.
3. Bare `runc` rootless: same prerequisites as (1) minus image management.

No lane may take any of these on its own: they are host-wide privilege changes.
Note that root is NOT inherent to native containers — it is inherent on Windows
(Administrator) and FreeBSD (root), but on Linux rootless is the norm, which is
why podman is the default.

## Exact resume command

The trial bundle is already built and reproduces the failure in one call:

```bash
# bundle: rootfs with the host's STATIC busybox, terminal:false, args echo
runc --root <state-dir> run simpleorch-probe
# expected once unblocked: prints SIMPLEORCH-CONTAINER-OK, exit 0
```

Then, with the lane unblocked:

```bash
bin/simple test test/02_integration/app/ci/pipeline_runner_spec.spl --no-session-daemon
```

and change that spec's third example from asserting `VERDICT_BLOCKED` to
asserting a real container receipt (`VERDICT_PASS`, `attempt == 1`, stdout
containing the run nonce) — the nonce round-trip is the oracle, not the exit
code alone.

## Retained artifacts

- bundle recipe: static `/usr/bin/busybox` copied to `rootfs/bin/busybox`,
  `runc spec --rootless`, `"terminal": false`, args
  `["/bin/busybox","echo","SIMPLEORCH-CONTAINER-OK"]`
- the two error lines quoted above
- `probe_linux_oci()`'s reason string, asserted in the spec so the receipt and
  the probe can never disagree

## What is NOT blocked

The orchestration contracts, the CI pipeline expansion, and the process-lane
runner all execute and are green on this host — see the lane state. This row is
only the container-execution lane. A blocked container job is recorded BLOCKED
and the run verdict is BLOCKED; it is never downgraded to a host process, and
that refusal is itself asserted.

# TODO: (simpleorch container-oci) implement RuntimeProviderV1 create/start/wait/stop/destroy/recover for the Linux OCI lane; blocked on host privilege above, resume command in this file
Resolved 2026-12-01: the native-container receipt in `pipeline_runner_spec` is a real container receipt (attempt 1, run nonce in stdout, destroyed) whenever the lane probes available; see the section below.

## 2026-12-01 — host lane open, two probe false negatives fixed

Podman 4.9.3 rootless now launches containers on this host. That includes
`--read-only`, `--cap-drop ALL`, `--network bridge` and enforced
`--memory`/`--cpus`. `kernel.apparmor_restrict_unprivileged_userns` is still
`1`, but Podman's own AppArmor profile grants it userns. The lane still
reported BLOCKED because of two false negatives in the probes:

- The runner's `unshare --user --mount true` is denied, because the `unshare`
  binary has no profile. Its `newuidmap --version` exits 1, because the flag
  does not exist. Replaced with `podman unshare cat /proc/self/{uid,gid}_map`,
  which requires 2 or more ranges in each map.
- The provider read the caller's leaf `cgroup.subtree_control`. Under cgroup v2
  that file is always empty for a process-holding cgroup. It now reads the
  parent (`rootless_delegation_cgroup_dir`).

From the publication-blocker list above, this slice proves the following live:
uid and gid maps through `newuidmap`/`newgidmap`, subordinate ranges, cgroup v2
delegation, explicit CPU/memory limits read back inside the container, a
read-only rootfs, and create/start/wait/logs/destroy against the pinned local
BusyBox digest. Each run kept its nonce, `native_id` and cleanup. It does NOT
prove restart recovery or the churn latency/RSS budget. The `container-oci` row
above stays open for those. Receipts: `.spipe/simple_orchestrator/state.md`
§ "Slice 2c". That evidence comes from the Rust seed interpreter and is
diagnostic.

## 2026-12-01 (later) — live restart/recover and churn on rootless Podman

`test/02_integration/lib/container/oci_restart_recover_live_spec.spl` drives
`LinuxOciRuntimeProviderV1` against real rootless Podman 4.9.3 and the local
`busybox:1.36` digest. It records `pending("BLOCKED: ...")` on a host that
cannot run that image. Evidence below is from the Rust seed interpreter and is
diagnostic: binary `~/.cache/simple-interim-seed/f43f68c218e/simple`, sha256
`f5e6d28ee6bb6585...`, aarch64, each run capped with
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`.

- **Runner process restart.** A child runner
  (`oci_restart_runner_child.spl`) launches a container that echoes a nonce and
  sleeps, then SIGKILLs itself (exit -137). A new provider over the same state
  directory then recovers the container. The container is `running`, and its
  native id equals the one `podman ps --filter label=io.simpleorch.pod_uid=...`
  reports. `logs` carries the nonce. The new provider stops and destroys the
  container, and a third lifetime honours the destroyed tombstone: it issues no
  engine command, and `create` is refused with `attempt-already-destroyed`. A
  provider of another generation is refused with `intent-binding-required`,
  because the journal is keyed by generation, and the container is left
  running.
- **Out-of-band kill.** After `podman kill` with no provider alive, the
  restarted provider recovers phase `exited`. `wait(observe_native)` returns
  exit status 137, and `logs` still carries the nonce. Destroy leaves nothing.
- **Live defect found and fixed.** For a journaled create that never reached
  the engine, `recover` reported `native-recover-inspect-failed` instead of
  `native-recover-not-found`. Podman 4.9.3's untyped `podman inspect <name>`
  (the recover argv) says `Error: no such object: "<name>"` with exit 125, and
  `native_inspect_definitively_not_found` matched only `no such container`.
  The unit assertion and this live example were red on that defect first. The
  classifier now also accepts `no such object` at exit 125 for Podman. After
  that proof of absence, the same attempt is created, run and destroyed.
- **Churn** (`SIMPLEORCH_CHURN_N=60`, one provider, prepare, create, start,
  wait, destroy, then an existence check per cycle): **p50 1148 ms, p95 1395
  ms, max 1614 ms**. Runner VmRSS was 249420 KiB before and 247388 KiB after,
  so no growth. 60 states were retained (cap 256), and 0 containers were left
  behind. The spec took 1:40 wall and 281540 KiB max RSS. Per-cycle latency is
  dominated by sequential `podman` CLI calls under host load (load average
  ~18 on 20 cores); the call count was not measured. Raw samples are in `.spipe/simple_orchestrator/state.md`
  § Slice 2d.
- **Spec temp leak fixed.** `oci_runtime_v1_spec` left
  `/tmp/simpleorch-spec-*` and `/tmp/simpleorch-tombstone-spec-*` behind on
  every run (2 dirs measured). Both examples now remove their journal
  directories, and a re-run leaves 0.

Still open: a self-hosted re-run of all of the above (no self-hosted binary on
this host); `pipeline_runner.spl` never calls `recover`, so a restarted CI
runner does not yet resume from a retained `/tmp/simpleorch-*` journal on its
own; and the 10,000-attempt scripted churn collector below. The live numbers
above measure engine CLI latency and do not meet its 5 ms provider budget.

## 2026-12-03 — re-verified on `release/1.0.0` `322990d3257`; host userns is not a blocker

Host probe: `/usr/bin/podman` 4.9.3, `podman unshare id -u` -> `0`,
`rootless: true`, UID map `[{0 1000 1} {1 100000 65536}]`, while
`kernel.apparmor_restrict_unprivileged_userns` is still `1`. No sysctl,
AppArmor or package change was made. Local images include `busybox:1.36`
(digest `73aaf090f3d8...`, the one the specs pin) and `alpine:latest`; nothing
was pulled. `podman run --rm --pull=never alpine:latest` printed its echo with
the same 2-range uid map. The specs keep the pinned BusyBox digest; they were
not repointed to alpine.

Binary: Rust seed (diagnostic, NOT self-hosted), copied from
`bin/local/simple` to a private read-only path, 54105624 bytes, sha256
`35d215c03762...ff80`. Each spec ran alone with `systemd-run --user --scope
-p MemoryMax=8G -p MemorySwapMax=0`, `--no-session-daemon`, started only when
MemAvailable >= 32 GiB. `podman events` was captured for each run window, with
`podman ps -a` and `/tmp/simpleorch-*` snapshots before and after.

| Spec | Verdict | Engine evidence | Max RSS |
|---|---|---|---|
| `test/02_integration/app/ci/pipeline_runner_spec.spl` | `outcome=OK executed=8 passed=8` | `simpleorch-run-run-ctr-…-boxed-1`: create, init, start, died, cleanup, remove; example 4's `--pull=never` launch also ran | 322100 KiB |
| `test/01_unit/.../linux/oci_runtime_v1_spec.spl` | `outcome=OK executed=27 passed=27` | no engine calls (scripted executor) | 311932 KiB |
| `test/02_integration/lib/container/oci_restart_recover_live_spec.spl` | `outcome=OK executed=4 passed=4`, no `pending` | 14 creates and 14 removes: restart, reconcile (`kill`), absent-retry, 10 churn cycles, and 1 direct launch | 329648 KiB |

Churn at the spec default n=10: p50 2017 ms, p95 2714 ms, RSS 227120 to
227112 KiB, 0 leftovers. Containers before and after every run: 0. The
`/tmp/simpleorch-*` set was unchanged by each run. Each event log shows
`image pull` for the pinned digest, including the run with `--pull=never`. That
is Podman resolving the image locally, not a registry fetch.

Row state: 193 and 195 stay closed and are re-confirmed. 194 stays BLOCKED.
The host is not the reason. Closing it needs a self-hosted re-run, and the only
self-hosted candidate (P4 diagnostic `final6`) stops on interpreter runtime
errors, `indexing requires an array` for this spec. See
`doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.
Runner-level resume and the 10k churn collector also remain open.

## 2026-09-23 publication blockers

The provider implementation exists, but publication remains blocked until a
privileged owner supplies live-container evidence and the following fail-closed
checks are implemented and covered without weakening the blocked receipt:

- prove both `newuidmap` and `newgidmap`, subordinate uid/gid ranges, cgroup v2
  delegation, and the selected network/isolation profile before reporting a
  rootless provider launch-capable;
- apply explicit CPU, memory, PID, network, and filesystem policy in the native
  create argv and retain the effective policy in the receipt;
- distinguish a positively identified absent container from transient inspect
  failure so a journaled pre-create attempt can safely retry;
- run create/start/wait/logs/destroy/restart recovery against the pinned
  BusyBox fixture and retain the nonce, identity labels, exit status, and
  cleanup receipt.

Do not close this TODO from scripted executor coverage alone.

### Live probe performance evidence still required (2026-09-23)

The static repair keeps launch probing bounded to two timeout-limited `id`
calls and seven bounded regular-file reads; it performs no directory walk or
retry loop. This is structural evidence only. Once an admitted rootless Podman
host is available, retain cold and warm probe latency plus maximum RSS for the
exact provider binary, with the resolved effective cgroup path and fallback
state. Until that receipt exists, do not claim a live startup, latency, or RSS
performance result from the scripted fixtures.

The 2026-09-23 bounded-storage follow-up caps both provider caches at 256
records, compacts durable destroyed tombstones to 64, re-resolves indices after
compaction, and rejects active-state overflow. Pipeline exits now remove their
temporary state when no recovery authority is needed, retain and name it when
native cleanup is unresolved, and never report a deleted path as evidence.

TODO (bounded churn evidence): add a no-container 10,000-attempt scripted
create/destroy/recover churn collector with a 256-record warm cache. Retain raw
per-operation samples plus `/usr/bin/time -v` maximum RSS; require p95 provider
operation latency <= 5 ms and post-warmup RSS growth <= 16 MiB. Until that
receipt exists, the cardinality contracts are structural/behavioral evidence,
not a measured latency or memory claim.

## Engine choice and what "native" costs per host (added 2026-09-07)

The default engine is **podman**, then docker, then bare runc
(`probe_container_lane`). Podman is default because rootless is its normal mode.

Two facts this row must not blur:

- **Podman cannot serve the Windows native lane.** `podman machine` runs a Linux
  guest (WSL2/Hyper-V) and has no Windows-container backend, so it cannot produce
  a process-isolated Windows container. The Windows candidates are
  containerd+runhcs or Docker's Windows-containers backend. The probe refuses
  podman on Windows outright rather than reporting it available.
- **Root is per host, not per container.** Linux rootless needs only user
  namespaces + subuid/subgid + `newuidmap`/`newgidmap` (+ cgroup v2 delegation
  for enforced limits). Windows process isolation requires Administrator and
  FreeBSD jails require root, with no rootless equivalent. `ProbeV1.privilege`
  records which applies, and is `unknown` whenever the lane is unavailable — it
  is never inferred from the engine name.

Source note: HTTPS fetching was unavailable in the session that wrote this
(`HTTPS requires the TLS runtime`), so the two facts above are working knowledge
plus the measured host probes in this file, not re-verified vendor docs.
