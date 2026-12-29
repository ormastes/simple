# Feature Expert — Podman-backed Simple container sessions

## Role

Own the small, grant-free podman path of the Simple container layer and its
consumers: caret-suite agents launched in a container from `cs`, and the legacy
test-runner container backend. The signed/journalled orchestration path
(`LinuxOciRuntimeProviderV1`) belongs to `simple_orchestrator`; this entry only
records what it shares with that path.

## Feature Links

- Layer: `src/lib/nogc_sync_mut/container_session/podman_session_v1.spl`
- cs consumer: `src/app/llm_caret/cs_container.spl`, wired in `cs_dashboard.spl`
  (`launch:` / `pane:kill`) and `cs_main.spl` (`/quit`)
- Test-runner consumer: `src/app/test_runner/nogc_sync_mut/test_runner_container.spl`
- Specs: `test/01_unit/lib/nogc_sync_mut/container_session/podman_session_v1_spec.spl`,
  `test/01_unit/app/llm_caret/cs_container_spec.spl`,
  `test/01_unit/lib/nogc_sync_mut/test_runner/container_bounded_run_spec.spl`,
  live (opt-in): `test/03_system/app/container/feature/podman_session_live_spec.spl`

## Contract

- One workload = one `podman run --rm --name <n> --label
  io.simpleorch.session.owner=<o> --label io.simpleorch.session.name=<n>`.
- The layer writes no file (no cidfile, no journal). The container is the only
  artifact, so cleanup is provable with `podman ps -a`.
- Every effect goes through an injected runner `fn([text], i64) -> (text, text, i64)`.

## Traps (each one was hit)

- **`--rm` does not survive a killed client.** SIGKILL, a closed pty or a
  timeout of the `podman run` client leaves the container (seen in `Created`
  and `Up` states on podman 4.9.3). Always reap by exact name
  (`rm --force --volumes --time 0 --ignore`) and prove absence with
  `container exists` (exit 1). `podman_session_run_v1` does this after every
  outcome; a killed supervisor is recovered with `podman_session_reap_owner_v1`.
- **`rm --force --time 0` can answer 125 while succeeding.** With a tty
  client still attached, podman reports "could not be stopped: given PID did
  not die within timeout" although SIGKILL was delivered; the container is
  gone moments later. `podman_session_reap_v1` repeats removal (5 attempts)
  until `container exists` says absent. Found by `/quit` with a live agent —
  a smoke that always `/kill`s first never reaches it.
- **Default detach keys.** An attached tty reserves ctrl-p,ctrl-q, swallowing
  the agent's own Ctrl-P and leaving a running container behind a detached
  client. The layer passes `--detach-keys=`.
- **A name is not ownership.** Agent ids restart at `a1` in every cs, so two
  cs on one session derive the same container name. The first version reaped
  by name whenever the roster spec said `--container`; a cs whose launch was
  REFUSED then force-removed the other cs's live container on `/quit` or
  `/kill`. Removal now needs both: the process recorded a successful spawn
  (`cs_container_mark_launched`), and the engine reports this process's
  `io.simpleorch.session.instance` label (`podman_session_reap_instance_v1`,
  which then removes by the inspected container ID). `/reap` is the one
  deliberate exception and says so in the help text.
- **Session names are hashed into the owner label**: `cs-<readable>-<10 hex
  of sha256(session)>`; "a b" and "a-b" used to share an owner.
- **Read-write mounts are policed on the normalised path**: `..` is refused,
  and `/`, `$HOME`, `/home`, `/var`, `/tmp`, ... (exact) and `/etc`, `/usr`,
  `/lib*`, `/dev`, `/proc`, `/sys`, ... (whole tree) cannot be mounted rw.
- **`container inspect` on a missing container exits 125 on podman, 1 on
  docker.** The test-runner backend calls a container gone only for that exit
  plus "no such container"; a dead daemon or timeout is "unknown" and fails
  the run.
- **Names are per session, not per cs process.** A launch refuses when
  `cs-<session>-<agent>` already exists instead of removing it (it may belong
  to a second cs). `/reap` is the explicit recovery after a killed cs.
- **`{{` / `}}` collapse to one brace in every double-quoted literal.** A Go
  template must be written `{{{{.Names}}}}`. Three inspect formats and the
  health probe reached podman as single-brace text while their scripted specs,
  comparing against the same collapsed literal, stayed green. A JSON literal
  ending in `}}` loses a brace the same way; write the tail as `}" + "}"`.
  Assert on the rendered length or bytes, not on another literal.
- **`engine-info-json-limit` also means "unbalanced".** The depth scan returns
  the same reason for a document one brace short. It was correct; the fixtures
  were malformed.
- **Bare `use a.b.name` is not a selective import for the JIT.** With several
  co-compiled `process_run_timeout` definitions the HIR lowering reported the
  call as ambiguous and cs fell back to the interpreter. Use
  `use std.io_runtime.{process_run_timeout}`.
- **Seed binary in a minimal image.** `busybox:1.36` (glibc 2.41) lacks
  `libgcc_s.so.1`; mount the host copy read-only:
  `--container-mount /lib/aarch64-linux-gnu/libgcc_s.so.1:/lib/libgcc_s.so.1`.
- **Durable tombstones are intentional.** The OCI provider's
  `runtime-intent-<pod>-<attempt>-<generation>` record in phase `destroyed`
  fences re-create and makes destroy idempotent after restart
  (`oci_runtime_v1_spec`, "reads a durable destroyed tombstone ..."). Do not
  delete it on destroy. Compaction, if wanted, must be an explicit prune of
  older generations after the owner's cleanup receipt.
- **Fixture roots.** `host_execution_fixture_v2` tracks its `/tmp` roots;
  consumer specs sweep them from `after_each`. Never glob-delete
  `/tmp/host-execution-fixture-*`: other sessions run the same specs.
- **cs Podman launches need a session record (fixed 2026-11-30).** A `--container`
  launch used to spawn the engine client in a pane and write no
  `CsContainerSessionRecordV1`, so the orchestrator reply had no `containerName`,
  a crashed session was never listed and an owned `--worktree` outlived shutdown.
  The launch now saves a `backend: "podman"` record and runs the client through
  the record's `run.sh`, which keeps the client's exit status: the container is
  `--rm`, so nothing else can say how it ended. Pinned by
  `test/01_unit/app/llm_caret/cs_container_podman_record_spec.spl` (fake `podman`
  on `PATH`). Relaunch of a `podman` record is refused. Removing a record reaps
  the engine container by the RECORDED instance label first (a later cs process
  has no in-memory launch list), refuses a container of another instance, and
  deletes an owned worktree only at `<store>/worktrees/<agent>`.
- **Never point the engine client's `TMPDIR` at a deep directory.** conmon binds
  the container's tty socket under `TMPDIR`; past the 108-byte socket path limit
  `podman run --tty` exits 126 with `runc create failed: dial unix
  .../conmon-term.*: connect: invalid argument`, after `create` and before
  `start`. The record runner exports `TMPDIR=<attempt dir>/tmp` for Seatbelt and
  host-worktree sessions and must not for `podman`.

## cs usage

```
/launch caret:slang/<model> --container busybox:1.36 \
    --container-mount /lib/aarch64-linux-gnu/libgcc_s.so.1:/lib/libgcc_s.so.1 \
    --workspace /abs/worktree
```

Repo root is mounted read-only, `--workspace` read-write, the resolved Simple
binary read-only, all at the same paths; network defaults to `host` so the
agent reaches the slang server on `localhost:8721`. The container is named
`cs-<session>-<agent>` under owner `cs-<session>`. `/kill` reaps it; the end
of either cs loop (`/quit`, EOF, Ctrl-C/D) reaps every containerized agent;
both delete the client's stderr spool. A cs killed by SIGKILL cannot clean up:
the next cs on that session refuses to reuse the name and `/reap` removes
everything under the owner label.

## Real bug-fixing agent in a container (2026-11-12)

- Image: `config/container/caret_agent.Containerfile` (debian trixie-slim +
  git + libgcc-s1 + procps, 213 MB, no compiler). busybox lacks git.
- A git **worktree** workspace needs the main repo's `.git` mounted rw
  (`--container-mount <main>/.git:<main>/.git:rw`); otherwise git inside says
  "not a git repository". The repo-local identity then applies.
  `--container-env KEY=VALUE` covers an identity that lives in `~/.gitconfig`.
- The `--config` file is outside the repo: mount it ro explicitly.
- Push stays host-side: no credential is mounted, on purpose.
- Proof: session `ctr-proof-1`, agent a1 fixed a one-line expectation, ran the
  spec inside (1 passed) and committed 60 s after the prompt; `/kill`, `/reap`
  and `/quit` left 0 containers and 0 spools. Exact launch line:
  `doc/07_guide/app/llm/local_llm_slang_caret_setup.md` section 8.

## Measurements (2026-11-12, aarch64, podman 4.9.3 rootless, runc)

- Live spec: normal exit 0, failing exit 7, timeout kill (exit -1), orphan
  recovery by label — `podman ps -a` empty after each.
- cs `caret:dummy` and `caret:slang` in `busybox:1.36`: container `Up` ~100 s,
  agent TUI rendered in the pane, chat text delivered to the container tty,
  `/kill a1` -> "killed pane id3, removed container cs-<session>-a1",
  0 owned / 0 total containers, 0 `cs-<session>-*.stderr` files afterwards.
- `/quit` and stdin EOF with the agent still running: container removed,
  spool removed. cs killed with SIGKILL: container left in `stopping` (its
  tty vanished), relaunch on that session refused while it existed, and it
  had removed itself (`--rm`) before `/reap` ran ~20 s later. `/reap` against
  a real leftover is covered by the live spec's orphan example.
- Model round trip from inside the container (same flags, one-shot):
  `--provider slang --model Qwen3-Coder-30B-A3B-Q4_K_M --prompt "Reply with
  exactly: container-pong"` printed `container-pong`, exit 0. The default
  model name `slang-local` is rejected by the server; pass the served model.
- Not observed: a reply rendered in the cs pane. The piped (non-tty) cs loop
  only repaints on input, and the dummy agent shows the same, so this is a
  capture limit of the smoke, not a container problem.

## Command-override regression run (2026-11-26, seed interpreter)

- `podman_session_live_spec.spl` with `SIMPLE_PODMAN_SMOKE=1` and
  `SIMPLE_PODMAN_ENTRYPOINT_IMAGE=localhost/simple-podman-entrypoint-regression:local`:
  5/5, executed=5, nothing left running. Diagnostic only: the runner was the Rust
  seed, so self-hosted qualification is still open.
- Without `SIMPLE_PODMAN_SMOKE=1` the suite runs no container and reports 5
  BLOCKED (since 2026-12-22; older receipts could show a vacuous 5/5).
- Trap: orchestrator config discovery strict-parsed the whole
  `~/.config/simple/host.sdn`, so the generated `cpu_features: neon,sve,sve2`
  made every `caret-serve` fail with `server-host-config-invalid`. Fixed by
  decoding only `host_config.schema` and `host_config.server_config`.

## host_cleanup_spec: five stacked causes (0/10 -> 10/10)

Each one hid the next; none was the first visible error's fault.

1. Fixture JSON one brace short (`}}` collapse) -> `engine-info-json-limit`.
2. Three `distributed_authority_snapshot_v2` functions imported but not `pub`.
3. `openat` / `geteuid` declared in `retained_file_abi.spl`'s Linux branch but
   absent from the interpreter's POSIX table
   (`src/compiler_rust/compiler/src/interpreter_extern/posix_abi.rs`). A libc
   name needs no runtime twin; it needs an entry there plus the drift pin in
   `extern_drift_tests.rs`.
4. **Private directories made with `dir_create`.** That is 0777 & ~umask —
   0775 under the usual desktop umask 0002 — and
   `retained_directory_open_trusted_v1` then refuses the directory
   (`SCVDB_DIR_FINAL_UNTRUSTED`). The journal root, terminal-wait, cleanup
   store and exec-publication directories now use
   `directory_create_private` (`std.nogc_sync_mut.io.dir_entry_ops`, 0700 for
   every missing component; a umask can only clear bits). A spec that
   pre-creates such a directory must do the same. Setting `umask 022` in the
   shell did not change the outcome here; do not rely on it.
5. The cleanup fixture supplied two scripted clock samples; the path reads
   three (destroy admission, destroy pre-exec check, absence observation) ->
   `absence-observation-clock-unavailable`.

Also: an inline `std.a.b.fn(...)` expression is not resolved by the
interpreter (`variable std not found`); import the name. `opt.?` on a nil
option evaluates to nil, so `assert(x.?)` reports "condition evaluated to
nil" rather than the real upstream error — print the error field first.

## Open

- `oci_engine_policy_spec` "executes an exact scripted absolute route" and
  `oci_execution_user_v2_spec:34` (`with` not found) fail for unrelated reasons.
- Provider journal compaction and a provider-level label sweep are not built.

## Fresh route workspace/TTY admission (2026-11-27)

The shared-API fresh install route (`simple_container_open_fresh_v2`) admits
build roots and a workload TTY only when the root-installed
`/etc/simple/container/fresh-epoch-profile.sdn` carries both optional keys
`workloadBuildRootPrefix` and `workloadTerminalMode` (refused by default, reason
`machine-fresh-workload-profile-unsupported` unchanged). The gate that matters is
`linux_fresh_workload_argv_v2`, which re-derives the admission from the profile
the installed owner holds; the record keeps what was used in
`admitted_build_root_prefix` / `admitted_terminal_mode`. A secondary exec TTY
needs `execTerminalMode: tty` in the installed exec policy and is always
detached. Records and traps:
`doc/08_tracking/bug/container_fresh_route_workspace_tty_unsupported_2026-11-27.md`.

Traps hit while doing it:
- The chain is exact-byte at five places (request projection, command
  canonical bytes, argv, created-config inspect, profile key set). Changing one
  alone yields `fresh-workload-command-request-fields-differ`, not a refusal.
- `}}` inside a Simple string literal is an escaped `}`. A JSON fixture ending
  in `}}` silently loses a brace (`Unclosed object`); write `"}" + "}"`.
- Canonical SDN writes bare strings (`execTerminalMode: tty`, no quotes), so a
  `replace` on the quoted form is a silent no-op; assert the text changed.
- Fresh-route `wait`/`logs` (2026-11-27,
  `container_fresh_route_wait_logs_unsupported_2026-11-27.md`): two named
  stages of the Inspect action, bound through the existing closed probe
  projection (`linux_fresh_workload_probe_project_v3`, tail
  `<verb> -- <native id>`). Not new `LinuxFreshWorkloadActionV2` values, not the
  probe custody lane (that one needs a compiled provider-CLI request and only
  accepts exit `0`), and no new profile key. `logs` needs a completed `wait`;
  each read runs once and then replays; a failed read sets `outcome_unknown`,
  which still allows `destroy`. Source-only so far: `podman_shared_api_live_spec`
  is not proven green, and a fast-exit workload may be refused at `start`.
- A new operation name on the fresh route must be added in three places or a
  later publish fails: the record's closed name list
  (`machine_fresh_workload_action_initial_v2`), the `prior` table in
  `action_begin_v2`, and the bind/validate branch in
  `machine_fresh_workload_begin_v3`. The workspace record keeps its own list.
- A fast-exit workload is already terminal at the first post-Start inspect.
  Measured on this host (podman 4.9.3 rootless, `busybox sh -c 'echo hi; exit 7'`):
  `created`/pid 0 before start; `stopped`/pid 0/empty `CgroupPath` right after
  `start` returned 0; `exited` one second later. So a "did it start" check must
  accept both `stopped` and `exited`, and two samples can differ in status.
  `podman stop` on an exited container exits 0. The fresh route classifies this
  with `machine_fresh_workload_start_evidence_v3` (never the running-subject
  decoder, which stays the association gate) and replies `start` with phase
  `exited`.
- An exited start is never associated, so it has no native subject. `destroy`
  settles it through `machine_fresh_workload_settle_exited_start_v3`, not the
  subject settle: the owner's two retained exited samples, its own completed
  Stop/Remove/Absence, and custody's whole-cohort-empty census
  (`observe_probe_absence_v3`, the one the probe lane settles on). The census is
  cohort-wide, so it refuses (plainly, retryable) while anything else lives in
  the epoch. Decision and limits:
  `doc/08_tracking/bug/container_fresh_route_exited_start_settlement_2026-11-27.md`.
- `machine_fresh_workload_settle_cpu_v3` and `settle_v2` are body-pinned by
  `host_linux_service_agent_v4_structure_spec.spl`. Add a sibling; do not edit them.
- A first sample `running` followed by a confirmation `exited` (or a pid gone
  before capture, then `exited`) is also a proven exited start, decided by the
  pure reducer `machine_fresh_workload_association_exit_v3`
  (`machine_fresh_workload_exit_edges_v3.spl`); the owner closes every
  descriptor it took and is never associated. Every other association failure
  still latches `outcome_unknown`.
- The exited-start settle is repeated whole, at most 8 times in 2 seconds, only
  on the three census refusals named in
  `machine_fresh_workload_exited_cohort_retry_v3`, then refuses with
  `machine-fresh-workload-exited-settlement-cohort-retryable:<reason>` (not
  latched). The transfer `close_v2` attempts the same settle, so cleanup can
  settle after a refused `destroy`. Measured on this host (own uid): conmon,
  `podman container cleanup` and runc last seen 143 to 169 ms after `start`
  returned for `/bin/true`. The developer's own rootless pause process
  (`catatonit`, in its `podman-pause-*.scope`) never leaves; the route's does,
  see the next item.
- The rootless pause process does not block the exited-start census, and nothing
  is excluded for it. `catatonit -P` runs as the service uid (not a subuid), pid
  in `$XDG_RUNTIME_DIR/libpod/tmp/pause.pid`. Without a user bus podman cannot
  move it into a `podman-pause-*.scope`, so it stays in the cgroup of the helper
  that created it, and that group is killed (`cgroup.kill`) when the helper
  leader is reaped. Each later helper makes a new one. Pinned by
  `machine_fresh_engine_residue_containment_v3_spec.spl`; if helper containment
  changes, revisit the census decision first.
- The same kill removes `conmon`: rootless cgroupfs podman cannot move conmon to
  `<cgroup-parent>/conmon` (`open /sys/fs/cgroup/cgroup.subtree_control:
  permission denied`, logged at info level only). A workload still running when
  its start helper is reaped then breaks every later engine command with
  `invalid internal status, try resetting the pause process`. **Built in source
  2026-11-27, not run in the guest**: at the Start leader's reap (exit 0 only)
  the group runtime freezes the helper group and moves its members into
  `<delegatedCgroup>/simple-engine-<launch identity>` (`rt_lg_move_residue_v3`,
  asked for by the thirteenth profile word, `leader_residue_mode`, on the two
  Start projections only: plain `linux_fresh_workload_project_launch_v2` and
  workspace `linux_fresh_workspace_project_launch_v3`; both clear it for every
  other action). The owner kills that group only after its own Stop, Remove
  and Absence, at five sites (destroy, exited-start settle, probe settle,
  transfer close, workspace settle `machine_workspace_settle_v3` before both of
  its branches; on the probe lane the completed `probe-wait` stands in for
  Stop);
  earlier it refuses `machine-fresh-workload-engine-group-store-live`, and while
  a group is recorded no settle or close passes
  (`machine-fresh-workload-engine-group-retained`). Record:
  `container_fresh_route_start_helper_kills_conmon_2026-11-27.md`.
- Engine-group traps: the installed broker must be rebuilt (an older one refuses
  the sixteen-field profile, `trailing wire fields`); the group has no limits of
  its own (conmon's `container cleanup` peaked at 12 MB and 18 pids, and a low
  limit would kill the monitor); the owner holds a name and a device/inode, not
  a descriptor; a latched owner keeps its group, like its workload. A new launch
  projection must set or clear the mode itself: the workspace one passed the
  base profile through until 2026-11-27, so workspace containers lost conmon.
  Primary attach, `wait`/`logs` and the socket exec leave nothing behind and
  never ask. Epoch startup V1 asks for its own `start` operand since 2026-11-28
  (`linux_fresh_epoch_leader_residue_mode_v1`, podman provider only; the
  `version` base it hands the workload projections is unchanged) and the
  admission's `close_v1` retires that group after `close_process_v1`, whatever
  the store records. Runtime proof:
  `sh scripts/check/check-linux-group-residue-move.shs` (real cgroups, needs a
  delegated user scope, exits 77 without one).
- A requested move that did not happen is never a clean start (2026-11-28):
  the runtime reports it as the leader's exit code, 1001 when the delegated
  root refused the engine group (EACCES, EPERM or EROFS on `mkdirat` or on a
  `cgroup.procs` write) and 1000 for every other failure, and Start latches
  `machine-fresh-workload-engine-group-move-permission` or `...-move-failed`
  (`machine_fresh_engine_group_move_outcome_v3`). The residue still dies with
  the helper group, so the store may be poisoned; the reason says why. Both
  values pass the observation's exit bound and are above every wait status.
  Not run in the guest. `engine_group_retired_v3` also drops the recorded
  device/inode with the group.
- Measured there (podman 4.9.3): `--cgroups=split` is refused with a cgroup
  parent; `no-conmon` and the systemd manager leave conmon in the helper group;
  conmon and the pause process keep `/dev/null` on fd 1 and 2, so a surviving
  conmon does not hold the helper's pipes. Killing conmon while the store says
  `running` poisons the store for every later command, `rm -f` and `create`
  included. A pause process made by the start helper stays with conmon and never
  leaves by itself.
- Engine helpers get `HOME=<run root>`, `XDG_RUNTIME_DIR=<run root>` and
  `PATH=/usr/bin:/bin` (`linux_fresh_epoch_helper_environment_v1`). Without
  `PATH` a helper that has no pause process to join exits 125 (`"newuidmap":
  executable file not found in $PATH`); a HOME-only measurement passes only when
  the uid already has a pause process. Without `XDG_RUNTIME_DIR`, `pause.pid` is
  under `/run/user/<uid>`, outside custody. With no
  `HOME` podman lstats the account home, and custody requires that to be the
  absent `/nonexistent`. `HOME=/nonexistent` is the broker's inherited-environment
  rule, a different thing. The guest unit's account home and `SIMPLE_*`
  environment do not meet custody's rules yet:
  `container_fresh_route_helper_home_2026-11-27.md`. The provisioning script
  lost its `UNIT=` line in 3daa49c1dcd and stopped under `set -eu` on a fresh
  guest; restored 2026-11-28.
- Emulating helper containment with real podman: a `systemd-run --user --scope
  -p Delegate=yes` shell, move the shell into a child group first, enable
  `+cpu +memory +pids` on the scope and on the engine's parent, one group per
  command, `cgroup.kill` after it returns. Use a separate store per scenario: one
  poisoned store fails everything after it.
- To emulate the route's engine on a developer host: private `--root`,
  `--runroot` (50 characters at most) and `--tmpdir`, `XDG_RUNTIME_DIR` set to
  the run root, and an unusable `DBUS_SESSION_BUS_ADDRESS`. `env -i` alone is
  not "no user bus": podman finds `/run/user/<uid>/bus` by uid. `HOME` must
  exist; `/nonexistent` makes podman exit 1 (`cannot resolve /nonexistent`).
- `simple_container_fresh_cleanup_v2` reports a refusal (a stage that kept its
  owner) for that attempt only; it keeps, first one wins, only the error of a
  stage that gave up its owner, and the open's own error. Decided per stage by
  the pure `container_fresh_cleanup_stage_v2`. A closed cleanup with a non-empty
  error is therefore a real failure.
- `host_agent_workspace_extraction_v2_spec.spl` pins two lines of the transfer
  `close_v2` and exactly one `close_native_v2()` in it; add lines around them.

## Two containers on one private network (2026-12-29)

- `private_network_v1.spl` plans the network (RFC 1918 range, one fixed address
  for each listed pod); `LinuxOciRuntimeProviderV1.open_private_network_v1` /
  `close_private_network_v1` create and remove it (`--internal --disable-dns`,
  rootless Podman only) and `private:<id>:<address>` is the request's
  `network_policy`. A pod not on the list, an address of another pod, or a
  network that is not open is refused at create, before the engine is asked; stop
  and destroy need no open network. A new provider with the same boot id and
  generation adopts the network by its labels. The live spec shows removal by a
  second provider object in the same process, not after a killed process.
- `sh scripts/check/check-two-container-session.shs` runs
  `two_container_session_live_spec.spl` on Linux; CI job
  `two-container-session.yml` (label `ci:full`, or by hand). Off Linux it is
  `ERROR`, exit 2, never a pass.
- The game peers talk UDP through `std.nogc_async_mut.net_service.udp_peer`
  (`UdpTransport`): low-level sockets are imported only in `net_service/` and `io/`.
- Both containers share one host, kernel and clock. This is not evidence for two
  physical computers. The descriptor-based endpoint broker
  (`endpoint_broker_v1.spl`) is a different path and still fails closed.
- `--read-only` does not protect a socket: a client can use one through a
  read-only mount, so a build input root under `/run`, `/proc`, `/sys` or `/dev`
  is refused, also through a link, as far as it resolves at create. A link
  changed later is not seen. `--memory` alone lets Podman add the same amount of swap;
  `--memory-swap` equal to it gives none.
- Host precondition: Podman must be allowed to end its own network helper. Podman
  5.7 with pasta under `apparmor_restrict_unprivileged_userns=1` fails `stop` with
  exit 125 (`rootless netns: kill network process: permission denied`), also for a
  plain container. The provider answers `native-stop-failed` and keeps the
  container as running; `inspect` it, then `destroy`.
