# (simpleorch container) RESOLVED 2026-12-01 — the Linux OCI native-container lane runs real rootless Podman containers on this host; see the 2026-12-01 section

Date: 2026-09-07
Lane: SIMPLEORCH (`.spipe/simple_orchestrator/state.md`)
Owner: whoever holds the SIMPLEORCH lane
Requirement: ORCH-006 (native Linux containers), research §4.2 / §13.5
Status: PARTIAL — host privilege resolved 2026-12-01 (rootless Podman launches); live restart/recover and churn evidence still open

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
