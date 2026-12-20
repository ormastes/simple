# Simple Orchestrator release progress and remaining work

Snapshot taken 2026-11-26 (Asia/Seoul) against `release/1.0.0` at
`7035e24b2679a83499cd6c841514b75b5cdd9c72`. Update this plan when a gate
changes state and record the source revision and supporting evidence.

For the Windows & macOS cross-platform Caret + Orchestrator verification and
fix matrix (`src/app/orchestrator/**`, `src/app/llm_caret/**`), see
[orchestrator_caret_windows_macos.md](orchestrator_caret_windows_macos.md).

## P4 diagnostic final6 re-run of the server/client and container rows — 2026-12-01 (Claude session)

**Binary.** P4 diagnostic `final6` (hand-packaged by the Rust seed interpreter;
backports #13146/#13194/#13235/#13266/#13323/#13333/#13339 as `@workaround`):
`/home/yoon/dev/p4-lane-20261130/handlink/final6/rel/simple`. Its exe sha256
`ca27041c…7f84` is the same as `final5`'s because the code is in `rel/lib`:
`libsimple-compiler.so` `23b3e8bbe04a…`, `libsimple-std.so` `bcb6249da871…`.
It is `final5` with four rows rebuilt by P3a from the hand tree:
`ast_coverage_inventory` (#13323, the MC/DC manifest that made `test` need
11 GB), `interpreter_control` and `interpreter_run_abi` (#13333), and the
library `test_executor_parsing` (#13339). Every result here is "P4 diagnostic
final6", not qualification.

**How it ran.** Same as the `final5` section below: cwd a fresh
`release/1.0.0` worktree at `f538ac35fd5` (Stage 2 SCV preseed first, same
workaround). Runs went one at a time, runner under `systemd-run --user --scope
-p MemoryMax=24G -p MemorySwapMax=0`, child `--max-mem=22`, full MC/DC scope
(no `SIMPLE_MCDC_INCLUDE`), host MemAvailable >= 40G at start. "Child" is the
interpreter `run <spec>` process; its VmHWM was sampled every 3 s. On the two
timed-out rows `/usr/bin/time` on the runner reported only 6.4 GB, so it
appears not to count a child the runner kills (inferred from those two rows).
Logs: `/home/yoon/dev/orch-p4-evidence-20261201/final6/` (not committed).

**Control:** `tiny_spec` `outcome=OK executed=2 passed=2`. The child peaked at
**3.29 GB, down from 11.02 GB** on `final5`; the whole `test` tree went from
11.05 GB to 6.37 GB. `SIMPLE_MCDC_MODE=on run tiny_spec.spl` emits the same
full manifest as on `final5` (7,986 rows, 1,019,892 B) at 3.09 GB instead of
11.05 GB. The manifest part of TODO 510 is verified. TODO 510 stays open for
the rest: the largest process in `test` is now the test-db side lane at
6.3 GB, and large closures still need about 18 GB.

| Row | Result on final6 | Child peak | Wall |
|---|---|---|---|
| `pipeline_runner_spec` | **FAIL (P4 interpreter).** `outcome=ERROR declared>=2 executed=2 passed=1 failed=1`, rc=1. Example 2 failed `Expected 0 to be greater than 0`, because `secure_temp_dir` returns `Err` under P4. Then `invalid operands for <` stopped the file after 2 of 8 examples. | 5.3 GB | 5:15 |
| `oci_runtime_v1_spec` | **FAIL (P4 interpreter).** `outcome=ERROR executed=1 passed=0 failed=1` (`Process exited with code 1`). Direct `run`: `no such field: mounts`. | 4.7 GB | 3:41 |
| `oci_restart_recover_live_spec` (TODO 194, Podman rootless) | **FAIL (P4 interpreter).** `outcome=ERROR executed=1 passed=0 failed=1`. Direct `run`: `indexing requires an array`. No container was created; `podman ps -a` was empty after every row. | 6.3 GB | 4:01 |
| `caret_native_loopback_spec` | **BLOCKED (memory/time).** `executed=1 failed=1 timeout=1 reason=aggregate-lane-timeout budget_ms=900411`. The child had reached 18.5 GB, still rising slowly, when the 900 s lane budget ran out. | 18.5 GB | 17:05 |
| `caret_controller_cli_acceptance_spec` | Default run: `COVER ADMISSION FAILED … (missing header # @cover; test not executed)`. That gate belongs to the frozen P4 runner, and this release spec still has no `# @cover`. With `--no-cover-check`: **FAIL (P4 interpreter)**, `outcome=ERROR executed=1 failed=1`. Direct `run`: `field access on non-struct value`. | 6.5 GB | 3:46 |
| `host_identity_v1_spec` | **BLOCKED (memory/time).** `executed=1 failed=1 timeout=1 reason=aggregate-lane-timeout budget_ms=900447`. The child reached 18.1 GB. | 18.1 GB | 16:56 |

What changed since `final5`: no row is killed at 22 GB any more. Four rows
now reach their examples and stop on P4 interpreter runtime errors, filed in
`doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`.
One is measured: `secure_temp_dir` returns `Err` under P4. The inferred cause
is that the self-hosted interpreter binds no `rt_secure_temp_dir_*`, on
release too. The other three are not triaged. The
two caret/host-identity rows have the largest closures; their children still
need more than 18 GB, which is the per-closure interpreter footprint, not the
MC/DC manifest. The two timeouts are not a memory ceiling: they never reached
the 22 GB cap. The host was shared with other build lanes; load average was
about 35 earlier that evening and was not sampled during these rows, so the
wall times may be inflated. #13333 is verified on this binary: a `run` probe printed
`platform=linux lower=linux upper=AB`.

**Guest route not run.** Its precondition was a P4 that fits under about 7 GB.
`final6` does not: the test-db side lane alone is 6.3 GB, row children reach
4.7–18.5 GB, and the guest's 8G cap is unchanged. The guest leg stays BLOCKED
(memory), as in the guest section below.

## P4 diagnostic (hand-packaged) re-run of the server/client and container rows — 2026-12-01 (Claude session)

First self-hosted attempt at the rows below. Binary: the P4 full CLI
`/home/yoon/dev/p4-lane-20261130/handlink/final5/rel/simple`, exe sha256
`ca27041c…7f84`, libs in `rel/lib`. It was built by P3a from the frozen
`be698e8279c` with #13146/#13194/#13235/#13266 backported as `@workaround`,
and **hand-packaged by the Rust seed interpreter**, so every result here is
"P4 diagnostic (hand-packaged)", not qualification. cwd: a fresh worktree of
`release/1.0.0` at `0e501519059`. Each run went under `systemd-run --user
--scope -p MemoryMax=24G -p MemorySwapMax=0`, one at a time, with host
MemAvailable 65–96G at start. That outer scope bounds the runner only: the
test child runs in its own sibling scope (see
`doc/08_tracking/bug/p4_test_runner_rejects_green_spec_no_summary_2026-12-01.md`),
bounded by `--max-mem=22`; the child's swap bound is unverified. Logs:
`/home/yoon/dev/orch-p4-evidence-20261201/` (not committed).

**Environment workaround (needed once per fresh worktree).** P4's first
`test` failed at SCV admission with `snapshot-chunk-publish-failed:src/app/__init__.spl`
(the frozen-tree SCV self-reap already recorded for P3a). Stage 2 published the
snapshot first: `p3p3-lane-20261128/s2/simple native-build
src/compiler/bootstrap_admission/hello_world.spl -o <scratch>/hello --threads 2`
(rc=0). After that P4 passed admission. No source was edited.

**Control:** the two-example `tiny_spec` from the P4 lane, run the same way
from this worktree: `outcome=OK executed=2 passed=2`, rc=0, 2:55 wall, runner
max RSS 11.3 GB. So the route works; the rows below fail on size, not route.

| Row | P4 command | P4 diagnostic result |
|---|---|---|
| CI runner `native-container` Job (`pipeline_runner_spec`) | `P4 test test/02_integration/app/ci/pipeline_runner_spec.spl --max-mem=22` | **BLOCKED (memory).** `TERMINATED: Memory limit exceeded (22GB)`, verdict `outcome=NOT_RUN executed=0`, rc=5, 3:02. The interpreter child was still in HIR (288-file closure) when killed. With the default `--max-mem` (16) it died the same way at 16 GB. No example ran. |
| OCI provider unit (`oci_runtime_v1_spec`) | same, `test/01_unit/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1_spec.spl` | **BLOCKED (memory).** Same: `Memory limit exceeded (22GB)`, `executed=0`, rc=5, 3:00. |
| Provider restart/recover live, TODO 194 (`oci_restart_recover_live_spec`) | same, `test/02_integration/lib/container/oci_restart_recover_live_spec.spl` | **BLOCKED (memory).** Same: `Memory limit exceeded (22GB)`, `executed=0`, rc=5, 2:59. No container was launched, so "0 containers left" (`podman ps -a` empty) is vacuous here. |
| `caret-serve` + `caret-client` loopback (`caret_native_loopback_spec`), env unset | same, `test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` | **BLOCKED (memory).** `Memory limit exceeded (22GB)`, `executed=0`, rc=5, 5:22. It did not reach its own `pending("BLOCKED: …")` gate. |
| Caret → controller metadata CLI (`caret_controller_cli_acceptance_spec`) | same | **BLOCKED (memory).** With the default cover gate the P4 runner refused it before running: `COVER ADMISSION FAILED … (missing header # @cover; test not executed)`, rc=2. That gate belongs to the frozen P4 runner, so this is "spec newer than P4 tree" (runner policy), not a product failure. Re-run with `--no-cover-check`: `Memory limit exceeded (22GB)`, `executed=0`, rc=5, 3:45. |
| Wrappers for the two caret specs (`P4 run src/app/{orchestrator,llm_caret}/main.spl --help`) | `orch-p4.sh` / `caret-p4.sh`, as the seed wrappers but with P4 | **BLOCKED.** Orchestrator: rc=1 after 489 s and 20.1 GB, `Interpret error in app.orchestrator.main: invalid operands for <=` (cause not triaged; the line before it is `[hir-reexport-chase-unresolved] facade=lib.nogc_sync_mut.sffi.io item=file_read_text`, a name both trees define). Caret: killed after 614 s by the host RSS guard (`kill_simple_monitor: rss=24110MB >= limit=24000MB`). The seed runs the same `--help` in seconds. Either the start time or the `[build]` lines P4 prints on stdout alone defeats the specs' 10 s client bound and reply parsing, so the env-set runs were not attempted. |
| Peer build for the qualification SSH row | `SIMPLE_CACHE_SCOPE=orch-p4-evidence P4 native-build src/app/orchestrator/main.spl -o <scratch>/simple-orchestrator --threads 4` | **BLOCKED (memory).** rc=137 at the 24G cap after 34:55: parse and HIR finished, staged codegen reached 192/991 modules (`batch-12`) with `failed=0` on every progress line, then the serial codegen lane hit the cap (runner RSS 24.0 GB). No peer was produced. |
| `run-orchestrator-native-qualification.shs --only cited --no-guest <P4>` | not run | **NOT RUN.** The script accepts a self-hosted binary, but `run_spec` passes no `--max-mem`, so each child gets the 16 GB default, below what the sample needed. Sample: the cited `host_identity_v1_spec` under `--max-mem=22` was `Memory limit exceeded (22GB)`, `executed=0`, 4:47. The 9-spec group would give 9 memory kills. |

What these rows need: a host run above 22 GiB per test child (the ceiling is
unknown; this host had about 65G available), or a P4 whose interpreter child
fits. The P4 memory defect is tracked in
`doc/08_tracking/bug/p4_test_runner_rejects_green_spec_no_summary_2026-12-01.md`
(measurements added there). Every `test` run also printed `test_db_lane_main:
for loop over a non-iterable value`; it appears on the green `tiny_spec` run
too, so it is side-lane noise, not a row failure. No row result here comes from
a spec newer than the P4 tree except the cover-gate refusal noted in its row: none of these specs reached an example.

## Server + client rows — 2026-12-01 (Claude session)

Against `release/1.0.0` at `ab8d0c19209`, on this aarch64 Linux host. Every
row is **Rust seed interpreter, diagnostic**: seed
`~/.cache/simple-interim-seed/f43f68c218e/simple`, sha256 `f5e6d28ee6bb…`.
`bin/simple` points at it and says it is a bootstrap seed. No native peer
and no full-CLI binary exist (see the P4 sections below), so none of this is
native qualification. Every run was capped with `systemd-run --user --scope
-p MemoryMax=8G -p MemorySwapMax=0` and run one at a time. No source changed.

The "binaries" are two shell wrappers, `orch-seed.sh` (sha256 `d364001c…`)
and `caret-seed.sh` (sha256 `3f892da8…`). Each one `cd`s to the worktree and
`exec`s `<seed> run src/app/{orchestrator,llm_caret}/main.spl "$@"`. **They
send the seed's stderr to a file**, which is the only way the fixture's
`stderr == ""` check holds, because the seed prints visibility and gc warnings
on every start. A wrapper's sha is not a pinned compiled binary, so these runs
do not close todo 495 and do not flip any BLOCKED row. Evidence: the
`caret1/`, `ccli/` and `cancel/` directories plus the wrappers are in
`/home/yoon/dev/orch-srv-client-evidence-20261201/` (not committed).

| Row | Command | Result |
|---|---|---|
| `caret-serve` start + `caret-client` status/shutdown | Wrapper: `caret-serve --runtime-dir <rt> --config servers.sdn --controller-id ctrl-seed` in the background, then `caret_native_loopback_spec.spl` with `SIMPLE_CARET_LOOPBACK_{BINARY,CONFIG,ROOT,CONTROLLER}` pointing at it | **PASS (seed, diagnostic)**: `executed=1 passed=1`. `server.sdn` appeared about 10 s after start, with `listenAddr 127.0.0.1:39171`. The client printed `status=running` with the expected controller, then `shutdown=stopped`. The server process exited by itself, the runtime dir was removed, and a later `status` returned exit 1 with `orchestrator-caret-server-not-running`. This was a single run, and the margin is thin: the spec bounds each client call at 10 s, and a seed start takes about 5–10 s. |
| Caret → controller metadata CLI (submit/inspect, replay, conflict, wrong controller, relative exe, extra arg) | `caret_controller_cli_acceptance_spec.spl` with `SIMPLE_CARET_ACCEPTANCE_*` / `SIMPLE_ORCHESTRATOR_ACCEPTANCE_*` set to the wrappers | **5 of 6 passed (seed, diagnostic)**; `outcome=ERROR executed=6 failed=1`. The failure is in "identical replay": the replay submit got `code: controller-timeout` (exit 1). Caret bounds the controller child at 10 s (`orchestrator_client.spl:164`), and here that child is a whole seed start. The same replay passed twice in the manual flow below (caret round trip 14.2–15.0 s, of which the controller child took about 4.7 s). This is classed as a seed-speed timeout rather than a product defect; the bound was not raised. |
| Controller cancel (no spec case covers it) | `cancel/transcript.txt`: `local-init → submit (caret) → inspect (caret) → cancel → inspect (caret) → cancel again → cancel with the wrong digest → resubmit the same UID (caret) → inspect` | **PASS (seed, diagnostic)**. Cancel returned `intent-cancelled` with `terminationObserved: false`. Inspect then showed `desiredState: cancellation-requested`, `runtimeState: unobserved` and `executionAuthorized: false`. A repeat cancel is idempotent (same receipt, exit 0). A wrong digest is refused with `desired-cancel-source-mismatch` (exit 1, `reconciliationRequired: true`). A resubmit of the cancelled UID is refused through caret with `controller-error` (exit 1). A direct controller call takes about 4.6–6.1 s, and a caret round trip 11.6–15.0 s. |
| `gateway-stdio-v1` (SSH gateway server) | `echo '{}' \| <seed> run src/app/orchestrator/main.spl gateway-stdio-v1`, with no gateway config | Exit 1, empty stdout: the config load fails first (`~/.config/simple/orchestrator-gateway.sdn` is absent). The SSH round trip stays **BLOCKED** for the reason recorded on 2026-11-26 (the seed has no `rt_stdin_read`/`rt_stdout_write`, so it needs a compiled `simple-orchestrator` peer). That reason was not re-tested today. |

Still open for these rows:

- **Native rows stay NOT_RUN or BLOCKED.** That covers `caret_native_loopback`
  with a native peer, `caret_controller_cli` with pinned compiled binaries
  (todo 495), the qualification `--only ssh` row, and the stdio gateway round
  trip. They wait on a linked `simple-orchestrator` peer or the P4 full CLI.
  Resume with the same two specs and the same env names, pointed at absolute
  native binary paths and their sha256 values.
  *(Superseded in part, 2026-12-01: a hand-packaged diagnostic P4 CLI now
  exists; its re-run of these rows is BLOCKED on memory, see the P4 section
  at the top.)*
- **`controller-service-*` was not exercised.** Every verb except install
  first opens an installed V3 controller local root
  (`controller_local_root_open_v3`, which is pinned by config digest), and
  dispatch then needs an enrolled Host. Neither is provisioned on this host
  (see the blocked-rows table below).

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
| CI runner `native-container` Job through rootless Podman (2026-12-01) | `bin/simple test test/02_integration/app/ci/pipeline_runner_spec.spl` (Rust seed interpreter, diagnostic) | **PASS 8/8** after two probe false negatives were fixed (runner `unshare`/`newuidmap --version`, provider leaf `cgroup.subtree_control`). The busybox digest Job prints the run nonce, `/run/.containerenv`, a read-only rootfs and cgroup `memory.max=67108864 cpu.max=50000 100000`, then is destroyed with no container left. The seed binary also ran from a local `debian` image via the runner (`hello-from-simple-in-podman`). Restart/recover live proof landed in Slice 2d (next row). | `.spipe/simple_orchestrator/state.md` § Slice 2c |
| Provider restart/recover and churn on rootless Podman, TODO row 194 (2026-12-01) | `bin/simple test test/02_integration/lib/container/oci_restart_recover_live_spec.spl` (Rust seed interpreter, diagnostic; `SIMPLEORCH_CHURN_N=60` for churn) | **PASS 4/4**. Of 2/4 first-run reds, only one was a product defect; the other was the spec's own expectations. A SIGKILLed child runner's container is recovered `running` by a new provider: identity matches the engine label lookup, the nonce is in its logs, a foreign generation is refused, and it is then stopped and destroyed. The tombstone is honoured with no recreate. An out-of-band `podman kill` is reconciled as `exited` with exit 137. Live defect fixed: Podman 4.9.3 `inspect` says `no such object`, so an absent journaled create was misreported as `native-recover-inspect-failed`; the same attempt now retries and runs. Churn n=60: p50 1148 ms, p95 1395 ms, RSS 249420 to 247388 KiB, 0 leftovers. Open: a self-hosted re-run, runner-level resume in `pipeline_runner.spl`, and the 10k scripted churn collector. | `.spipe/simple_orchestrator/state.md` § Slice 2d |
| Re-verification of TODO rows 193/194/195 on `release/1.0.0` `322990d3257` (2026-12-03) | Rust seed (diagnostic, sha256 `35d215c03762…ff80`), one spec at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, `--no-session-daemon`, `podman events` captured per run | **PASS on the seed.** `pipeline_runner_spec` 8/8, with the native-container Job creating, starting and removing `simpleorch-run-run-ctr-…-boxed-1`. `oci_runtime_v1_spec` 27/27. `oci_restart_recover_live_spec` 4/4 with no `pending`: 14 engine creates, 14 removes, 0 containers left. Churn n=10: p50 2017 ms, p95 2714 ms, flat RSS. Max RSS was 312–330 MB per spec. Host userns is not a blocker: rootless Podman 4.9.3 works with `apparmor_restrict_unprivileged_userns=1`. Nothing was pulled; the specs use the local `busybox:1.36` digest. Rows 193 and 195 stay closed. Row 194 stays BLOCKED on the self-hosted re-run, because P4 `final6` stops with `indexing requires an array` (see § P4 final6 above). Runner-level resume and the 10k churn collector are also still open. | `doc/08_tracking/todo/simple_orchestrator_native_container_lane_blocked_2026-09-07.md` § 2026-12-03 |
| TODO 194: runner-level resume and the 10k scripted churn collector (2026-12-03, later) | `test/02_integration/app/ci/pipeline_runner_resume_spec.spl`; `bin/simple run test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl` with `SIMPLEORCH_SCRIPTED_CHURN_N=10000` (Rust seed, diagnostic) | **Resume built.** `run_pipeline(..., state_root)` keeps each job's journal at `<state_root>/<pod_uid>`. A restarted runner settles that journal through `recover`: it adopts an orphan, returns a persisted receipt, and never re-runs an attempt. Red on the extract-only step: the third runner created a second container for the same pod uid. Green: one create and one remove across three runner lifetimes. **Collector built; budget not met on the seed:** 9,985/10,000 attempts, op p95 614 ms against the 5 ms budget, RSS growth -5.5 MiB against 16 MiB. It found 15 `intent-journal-update-failed` attempts under host load (open bug `oci_journal_update_failed_under_churn_2026-12-03.md`). Row 194 stays open. | `doc/08_tracking/todo/simple_orchestrator_native_container_lane_blocked_2026-09-07.md` § 2026-12-03 (later) |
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
| Enrolled Linux Host (provision, startup, V6 attach, installer) | Linux host operator (root) + bootstrap owner | `/etc/simple/container` profiles, a systemd unit with `Delegate=yes`, protected key and credential stores, the six `SIMPLE_LINUX_PROVISION_ACCEPTANCE_*` variables, `SIMPLE_LINUX_ATTACH_V6_READY`, `SIMPLE_LINUX_SERVICE_INSTALL_FIXTURE_PARENT`, per `continuation_20261116/verify_queue/linux_fixture_preflight.md` | `sh scripts/check/run-orchestrator-native-qualification.shs --only cited --no-guest <self-hosted simple>` runs these three with the other cited specs and reports their unset-fixture state as `BLOCKED`. With the fixture exported, the same command gives the real verdicts. The dedicated guest run is `sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>`, which the runner calls last when that script exists **2026-12-01, P4 guest: BLOCKED (memory).** See § "Enrolled-Linux-Host guest run, P4 diagnostic (2026-12-01)". |
| Caret SSH gateway / real remote host | Orchestrator verification | A compiled `simple-orchestrator` peer and the `SIMPLE_CARET_SSH_ACCEPTANCE_*` fixture | `sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest <self-hosted simple>` (builds the peer, starts and stops the user sshd on 127.0.0.1:2299, generates the `SIMPLE_CARET_SSH_ACCEPTANCE_*` fixture). Add `--peer <compiled simple-orchestrator>` to reuse a peer. A real remote host still needs an operator-supplied fixture and `bin/simple test` on the spec |
| Shared-API Linux Podman route (workspace, limits, exec/TTY, cleanup) | Container owner (root) | Installed machine policy under `/etc/simple/container` and `/var/lib/simple/container`, an operator-supplied fresh-owner launch template (no in-repo producer), and a registry-pulled `busybox:1.36` (its RepoDigest is the default image; the route pulls it). Live spec authored, not yet run live: `test/03_system/app/container/feature/podman_shared_api_live_spec.spl` (6 cases: workspace bind + read-only, cgroup CPU/memory, workload stdout/exit, primary TTY, label-exact cleanup, pre-effect refusal). Seed 2026-11-27 on this host: rc=6, `outcome=BLOCKED ... executed=6 ... blocked=6`, reason `installed Simple Container machine policy missing: /etc/simple/container`. API gaps: the fresh route's first profile refuses build roots and terminal modes, so the workspace and TTY cases are expected to fail until a workspace or primary TTY is reachable without an admin-signed manifest; secondary exec refuses TTY and needs an issued exec admission; the seed's policy open fails on `gettid` | In the guest VM as root, with the self-hosted binary: `SIMPLE_PODMAN_SMOKE=1 bin/simple test test/03_system/app/container/feature/podman_shared_api_live_spec.spl`. Other inputs default, or come from `/etc/simple/podman-live-spec.env` (`SIMPLE_PODMAN_LIVE_ENV_FILE`): `SIMPLE_PODMAN_LIVE_IMAGE`, `SIMPLE_PODMAN_LIVE_TEMPLATE` (default `/etc/simple/podman-live-launch-template.sdn`), `SIMPLE_PODMAN_LIVE_WORK_ROOT` (default `/var/tmp`) **2026-12-01, P4 guest: BLOCKED (memory).** See § "Enrolled-Linux-Host guest run, P4 diagnostic (2026-12-01)". |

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
- The installed-Host MainPID case runs as the unit main process (`bin/simple run`
  drop-in); see the 2026-12-03 seed run below.

### Enrolled-Linux-Host guest run, P4 diagnostic (2026-12-01)

**Binary.** P4 diagnostic, hand-packaged by the Rust seed interpreter. It
backports #13146, #13194, #13235 and #13266 as `@workaround`.

- Path: `p4-lane-20261130/handlink/final5/rel/simple`
- sha256: `ca27041ca6a3…`
- Its `rel/lib/*.so` were shipped beside it (RUNPATH `$ORIGIN/lib`); `libsimple-std.so` sha256 starts `cfb557b6bc8c`.

**Run setup.** Source `release/1.0.0` at `f47ed73a8d1`. The guest is Ubuntu
24.04 arm64 under KVM, booted through EDK2 pflash, with 8 vCPU and 8G (the
script's hard cap; it was not raised). Host free memory was 32–85G. Nothing ran
as root on the host.

| Step | Result |
| --- | --- |
| `--smoke` | `PASS — linux-orch-guest up: arch=aarch64 nproc=8 kernel=6.8.0-147-generic efi=yes sudo=nopasswd` |
| `--provision` | `PASS — linux-orch-guest provisioned` (v4: podman 4.9.3, `simple-host` 950:950, masked podman units, `Delegate=yes` unit, `/etc/simple/container`, `/var/lib/simple/container`, `/etc/simple-host/host.sdn` root:root 0644) |
| `--prove` | rc=0 (prints proof lines, no PASS line). Unit has no `SIMPLE_*` environment; `podman run --rm busybox:1.36 true: rc=0`; the launch template is absent before `--run-specs` |
| `--run-specs` (run 3, final) | wrapper `FAIL — pass=0 fail=7 blocked=0 error=0`, rc=1 |

**Row status of record: BLOCKED (memory; P4 interpreter footprint, todo 510).**

- The guest kernel logged three `Out of memory: Killed process … (simple) anon-rss:~7.2 GB` kills during run 3.
- The host run of the same binary needs about 11.3 GB for a 2-example spec (PR #13305), more than this 8G guest.
- Every spec below reached `executed=1` and then failed with `Process exited with code 1`. The runner captured no child output.
- None of these is a product verdict. Do not promote a row on them.

| Spec | Run 3 (`ORCH_SCV_PRESEED=1 ORCH_NO_COVER_CHECK=1`, diagnostic) |
| --- | --- |
| signed-fixture generator | `FAIL … no FIXTURE DONE`: `unresolved import 'os.apps.smux.runtime_connection_recovery_v5…' (used in src/app/orchestrator/validation.spl)`. `src/os` is not in the shipped source subset, which is a harness gap |
| template generator | no `TEMPLATE OK` line (podman live template absent) |
| `enrolled_host_signed_fixture_spec` | `outcome=ERROR executed=1 failed=1` (child exit 1, 27.9 s) |
| `host_linux_provision_startup_v3_spec` | `outcome=ERROR executed=1 failed=1` (child exit 1, 33.2 s). The MainPID case also needs the supervised AOT route, which `--run-specs` does not take |
| `podman_shared_api_live_spec` (row 491) | `outcome=ERROR executed=1 failed=1` |
| `linux_agent_attachment_v6_spec` | `outcome=ERROR executed=1 failed=1` |
| `caret_configured_ssh_gateway_spec` | `outcome=ERROR executed=1 failed=1` (child exit 1, 33.1 s) |
| `linux_service_native_identity_v3_spec` | `outcome=ERROR executed=1 failed=1` |

**Earlier runs.** Each one peeled one layer; the harness fixes for them are in
the same change.

1. **Run 1.** Every step failed with
   `SCV-E-ADMISSION: directory-alias-inventory-invalid … 'src/app/cmm_lsp': PATH_IDENTITY_OPEN`.
   The `src/app/{cmm_lsp,mcp_t32,t32_cli,t32_lsp_mcp}` symlinks point into
   `examples/10_tooling/trace32_tools`, which was not shipped.
2. **Run 2.** The guest root was `/opt/simple/src`, so module names derived as
   `build.scv.snapshots.<rev>.src.*`
   (`doc/08_tracking/bug/module_path_derivation_src_named_checkout_root_2026-12-01.md`).
   Five of the six specs stopped at the runner's cover gate:
   `COVER FILE VERDICT … executed=0 admission_failed=1`, `ABORTED BEFORE EXECUTION`.
   Only `caret_configured_ssh_gateway_spec` has `# @cover` headers. The other
   five need them from their owners before any guest verdict counts. Run 3's
   `ORCH_NO_COVER_CHECK=1` is diagnostic only.

**Harness changes** (`scripts/check/check-linux-orchestrator-host-qemu.shs`):

- ships BIN's sibling `lib/`;
- `git init`s and commits the guest source, because SCV refuses a non-git root
  with `source-inventory-root-not-git`;
- moves the guest root to `/opt/simple/checkout`;
- ships `examples/10_tooling/trace32_tools`;
- records the fixture generator's tail on a missing `FIXTURE DONE`;
- adds two default-off knobs:
  - `ORCH_SCV_PRESEED=1` works around the P4 empty-chunk-store staging bug,
    `doc/08_tracking/bug/scv_first_chunk_staging_removed_p4_2026-12-01.md`;
  - `ORCH_NO_COVER_CHECK=1` is diagnostic.

**Next.**

- A guest with at least 16G needs an owner decision to lift the 8G cap.
  Alternatively, a smaller-footprint qualified binary would fit.
- ~~Add `src/os` to the shipped subset.~~ Done 2026-12-03 (`src/os/apps/smux` + private-import baseline).
- Add `# @cover` headers to the five specs.

### Enrolled-Linux-Host guest run, Rust seed diagnostic (2026-12-03)

**Binary.** Rust seed interpreter, diagnostic only (not a qualified result).
`bin/local/simple` was copied to `orch-guest-evidence-20261203/seed/simple`
(sha256 `a02ac5abb6f2…`, seed-rev `04c67a0a3cd`, features `vulkan,cuda`). The
guest is Ubuntu 24.04 arm64 under KVM with EDK2 pflash, 8 vCPU and 8G (the cap
was not changed). The guest logged no OOM kills.

**Two harness defects fixed** (`scripts/check/check-linux-orchestrator-host-qemu.shs`):

1. **Fixture generator could not import `os.apps.smux`.**
   - Cause: `src/app/orchestrator/validation.spl` imports
     `os.apps.smux.runtime_connection_recovery_v5`, and no part of `src/os` was shipped.
   - Fix: the import closure of the two generators and the six specs needs only
     `src/os/apps/smux` (1.2M of 29M), so only that is shipped.
   - Second layer, found once the first was fixed: the interpreter reads
     `scripts/check/private_import_baseline.txt` from the repository root
     (`module_loader.rs` `PRIVATE_IMPORT_BASELINE`). It was not shipped, so every
     baselined private-fn import was refused (`private fn file_mode ... is not visible`)
     when the generator reached its authority step. The file (640K) is now shipped.
   - Result: the guest generator prints `FIXTURE OK` for profiles, engine policy,
     dispatch, keys and authority, then `FIXTURE DONE`. Binding, v6 requests,
     installer parent, host config and helper templates stay `FIXTURE BLOCKED`
     (todos 484-486). The template generator prints `TEMPLATE OK`.
2. **Provision-startup MainPID case.**
   - Cause: `linux_fresh_epoch_manager_v1` requires the Host unit's `MainPID` to
     be the spec's own process. `simple test` runs each spec in a child of the
     runner. Measured on the seed: the runner pid differs from the spec's
     `getpid()`, but under `simple run` the two are equal. `--run-specs` started
     that runner over SSH, outside the unit, so the condition could never hold.
     The archived 2026-12-01 logs never reached this check: those runs died
     earlier (OOM, cover gate, generator import).
   - Fix: this one spec runs as the unit's main process. A temporary drop-in sets
     `ExecStart=bin/simple run <spec>`, `WorkingDirectory` and a log file.
     `User`, `Group`, `Delegate` and the empty environment stay as provisioned,
     and no `SIMPLE_*` key is added. The log records `ExecMainPID`,
     `ExecMainStatus` and every PID sampled in the unit cgroup.
   - Guest result: `ExecMainPID=2405`, `cgroup-pids-sampled=2405`, `MAINPID-ONLY`,
     user `simple-host`. The spec stopped at its real gate,
     `BLOCKED: dedicated Linux provision-to-startup fixture is unset`.
     `simple run` exits 6 for a BLOCKED spec.
   - The MainPID assertion itself has not executed yet. It sits behind
     `binding.sdn` (todo 484). The seed main-thread defect on the same path is fixed
     (see the table note below).
   - Related guest-assumption fix: the generator now writes `engine-policy.sdn`
     into `$F/input`, so `provisionInputDir` is written only when
     `input/binding.sdn` exists. Otherwise the spec would have reported
     `binding file is unavailable` as FAIL instead of BLOCKED.

**`--run-specs`, seed run 1:** `FAIL — pass=0 fail=1 blocked=5 error=0`. The
default cover check stays on, and no `ORCH_SCV_PRESEED` was set.

| Spec | Result |
| --- | --- |
| `enrolled_host_signed_fixture_spec` | BLOCKED: 14 executed, 9 passed, 5 blocked |
| `host_linux_provision_startup_v3_spec` | BLOCKED (installed-unit route, MainPID-only) |
| `podman_shared_api_live_spec` | BLOCKED: 6 blocked |
| `linux_agent_attachment_v6_spec` | BLOCKED |
| `caret_configured_ssh_gateway_spec` | BLOCKED |
| `linux_service_native_identity_v3_spec` | FAIL: 3 failed with `real installed epoch unavailable:linux-machine-policy-main-thread-required`. Cause: the Rust seed ran every program on a 64 MB helper thread (`simple-main`), so `gettid() != getpid()` in `run` and in each `simple test` child alike; a runner child is its own thread-group leader. The library check is correct. Fixed in the seed `main()` (raise soft `RLIMIT_STACK`, re-exec once, pid kept). Host repro on the guest seed: probe `tid != pid`, origin refused under `run` and `test`; patched seed `277ed6eef050`: `tid == pid`, origin `ok` under both. The spec on the host then stops at the next real gate, `linux-machine-policy-required-installation-or-proc-entry-missing` (no installed machine policy). Guest re-run NOT_RUN. Record: `doc/08_tracking/bug/seed_interpreter_off_main_thread_2026-12-03.md`. |

Evidence: `/home/yoon/dev/orch-guest-evidence-20261203/` (`run1*`, `run2*`).

**Todo 484 producers (2026-12-03, host seed only, guest NOT_RUN).**

- `encode_host_config_v1` (`src/lib/common/contracts/orchestration/host_config_v1.spl`) is the strict
  decoder's exact inverse. It emits CPU in millicores, memory in bytes, keys in canonical order and
  one trailing newline. It refuses any value that does not decode back to the same bytes. Red: the
  spec failed with `encode_host_config_v1 not found`. Green: `host_config_encode_v1_spec` 4/4.
- The generator writes `input/host-config.sdn` with the values `host_linux_service_static_check_v4`
  compares. It then measures the installed supervisor cgroup
  (`test/fixtures/orchestrator/enrolled_host_template_measure_v1.spl`): statx device (glibc makedev)
  and inode, plus `cpu.max` / `memory.max`, read the way the Host reads them at bind. From that it
  writes `broker-policy.sdn` and both helper templates.
  - The policy digest is the machine-policy digest.
  - Program and executable digests are the installed provider and broker.
  - The generation is 1, the first epoch slot of a fresh Host process.
  - A missing cgroup or a wrong reserve prints `FIXTURE BLOCKED helper-templates: <reason>`.
- Partition cgroup fix: the Host opens `/sys/fs/cgroup` + `partitionCgroup`, so the default and the
  guest wrapper now pass `/system.slice`, not `/sys/fs/cgroup/system.slice`.
- `enrolled_host_signed_fixture_spec` on the seed: 14 executed, 11 passed, 3 blocked (was 9 / 5).
  The host generator run prints `FIXTURE OK host-config` and then
  `FIXTURE BLOCKED helper-templates: fixture-broker-cgroup-absent:...` because no Host unit runs on
  the host.
- Still open:
  - In the guest, `binding.sdn` is written only once the Host supervisor cgroup exists when the
    generator runs.
  - `enrolled_fixture_engine_identity_v1` is not yet compared against the live podman observer.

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
| 488 | The orchestrator spec list (`scripts/check/orchestrator_native_qualification_specs.txt`) | Bootstrap owner, then orchestrator verification | `cited` group: 3 PASS (`oci_execution_options_effects` 11/11, `host_identity_v1` 27/27, `server_ssh_v1` 14/14), 2 BLOCKED, 2 FAIL (`gettid`; missing `simple-container-api` case files) | `sh scripts/check/run-orchestrator-native-qualification.shs <bin>` **2026-12-01:** the qualification's guest leg (`--run-specs`) ran on P4 and is BLOCKED (memory); see § "Enrolled-Linux-Host guest run, P4 diagnostic (2026-12-01)". |
| 489 | SSH loopback round trip | Orchestrator verification | Key auth and host-key pinning hold. The round trip gives `outcome=ERROR executed=1 failed=1` because the seed lacks `rt_stdin_read`/`rt_stdout_write` | `sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest <bin>` |
| 490 | Podman session smoke | Container owner | 5/5 with the entrypoint fixture image | `SIMPLE_PODMAN_SMOKE=1 SIMPLE_PODMAN_ENTRYPOINT_IMAGE=<image> <bin> test test/03_system/app/container/feature/podman_session_live_spec.spl` (per its smoke manual; neither runner calls it) |
| 491 | Podman shared-API live spec | Container owner (root) | rc=6, `outcome=BLOCKED executed=6 blocked=6` (`/etc/simple/container` missing) | `sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>` **2026-12-01, P4 guest: BLOCKED (memory).** See § "Enrolled-Linux-Host guest run, P4 diagnostic (2026-12-01)". |
| 492 | V6 pane-target release fix (#12055) | Orchestrator verification | `runtime_host_pane_target_release_v6_spec` `outcome=OK executed=2 passed=2` | `sh scripts/check/run-orchestrator-native-qualification.shs --only cited --no-guest <bin>` (the spec is now listed) |
| 493 | Enrolled-host system specs | Linux host operator (root) and bootstrap owner | `pending("BLOCKED: ...")` exit 6 for provision/startup, V6 attach and installer; `enrolled_host_signed_fixture_spec` `outcome=BLOCKED executed=10 passed=7 blocked=3` | `sh scripts/check/check-linux-orchestrator-host-qemu.shs --provision && sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <bin>` |

## Status — 2026-11-30 (P4 lane, in progress)

P4 = the full pure-Simple CLI (`src/app/cli/main.spl`, release, dynload) built
by P3a (`480241e1fa8d…`) from the frozen tree `be698e8279c` plus the lane patch.
Lane `/home/yoon/dev/p4-lane-20261130`, source worktree
`/home/yoon/dev/simple-p4-src-20261130`. **No CLI is linked yet.** Everything
below is native P3a build evidence; none of it is spec evidence.
*(Superseded 2026-12-01: a diagnostic P4 CLI was hand-linked as
`handlink/final5/rel/simple`, sha256 `ca27041c…7f84`; its orchestrator row
re-run is the P4 section at the top of this file.)*

| Run | Start | Configuration | Outcome |
|---|---|---|---|
| 1–2 | 03:21 | wrapper as on 2026-11-29 | rc=1: P3a hello smoke, `snapshot-chunk-publish-failed` (SCV self-reap on a fresh tree). Fixed by publishing the snapshot with Stage 2 first. |
| 3 | 03:27 | `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` | rc=1 in 3 min: HIR warm-up pool refused, `entry-closure-request-identity-mismatch`. |
| 5 | 03:32 | 8 MIR shards, fork-worker variables set | HIR 4225/4225, 0 failures. Worker 41.7 GB at HIR end, 51.0 GB in MIR setup. Killed in MIR setup by a host-wide OOM (two unrelated 29 GB processes). |
| 6, 10 | 08:23, 11:38 | — | rc=1 in 90 s: admission read the recorded 60.4 GB worker peak and refused (`threads=0`). The peak file is now set aside at each launch (inventory O3). |
| 7 | 08:24 | 8 shards, cap 80G | Caches not reused (eviction). 320 modules lowered in 10 batches at a flat 49.6 GB, then +32 GB in 13 s in batch 11; cgroup OOM at 82.2 GB. All 352 claims sealed CRASH. |
| 9 | 10:52 | + `SIMPLE_CACHE_MAX_BYTES` 8 GiB | Caches hit; `PANIC: bounds_check intrinsic index=0 len=0` at HIR module 117 (the `.spab` defect, O4). |
| 11 | 11:41 | HIR cache off, frontend cache on, 1 shard | Same panic at the same module: the frontend cache is the trigger. |
| 12 | 12:03 | HIR cache on, frontend cache off, 2 shards, skip list (O5), cap 80G | **Running.** See below. |

Run 8 (10:48) was stopped by hand after four minutes to change configuration.
There is no run 4: the 03:32 run is numbered 5 after its archived log,
`p4-cli-release.run5.log` (the lane notes call it attempt 4).

### Run 12 so far (14:20)

- HIR cache reused by P3a with no panic: `[hir-cache] hits=3013 misses=1212
  stores=1212 refused=0`. Front half 39.6 min, against about 110 min uncached.
- MIR: 1,119 of 4,225 modules in 35 staged batches (about 2.6 min a batch).
- Peak worker RSS per batch: 48.3–49.1 GB for batches 2–24, 53.5–54.5 GB for
  26–32,
  69.2 GB in batch 33, resting at 61.7 GB after batch 35. The baseline rises
  after each spike. The cap is 80G; the ceiling is 92G until this worker's
  share is sealed (coordinator decision 14:21), then 80G again.
- One MIR failure: `lib.common.contracts.container.lifecycle_journal_v1`
  (`unresolved method call: operator overload for struct
  ContainerJournalGenerationV1`). A genuine P3a MIR failure, not a skip. It
  gets the usual tagged `@workaround` plus a manual compile and link once the
  pool finishes; the cause is not yet triaged.
- None of the seven skipped modules has come up yet, so the skip list is
  unexercised.
- Run 7's 307 stored objects were not re-adopted (batch 1 reported 31
  uncached modules).

### Bugs recorded from this lane

- `p4_single_mir_worker_over_60gb_2026-11-30` — worker footprint, the batch-11
  spike, and why fork workers and interface-only HIR do not bound it.
- `mir_shard_ledger_seals_finished_claims_as_crash_on_worker_death_2026-11-30`.
- `spab_frontend_cache_hit_empty_custom_primitive_symbol_ids_hir_panic_2026-11-30`
  — fixed on release by `a476fd86b58`; only the frozen tree needs
  `SIMPLE_FRONTEND_CACHE=0`.
- `native_build_relaunch_reuses_no_frontend_or_hir_cache_2026-11-30`.

### Left for P4

1. Finish MIR (second worker after one handover), then the link worker.
2. Compile the seven skipped modules and any failed module by hand, link.
3. Sanity (`--version`, `run` hello, `test` with `executed>0`), sha256.
4. `sh scripts/check/run-orchestrator-native-qualification.shs <cli>` from a
   fresh `release/1.0.0` worktree. The CLI is built from the frozen tree, so
   rows that fail because the CLI is older than the specs will be labelled so.

*(2026-12-01: steps 1–3 were done by hand for the diagnostic P4, `final5`.
Step 4 was not run: a sampled cited spec exceeded 22 GiB per test child; see
the P4 section at the top.)*

## Status — 2026-11-30 (P3 → P3 lane, interim, on hold behind P4)

Lane `/home/yoon/dev/p3p3-lane-20261128`. There is **no P3b binary yet**. The
compile has 220 modules recorded in `build_cache.sdn` (237 published object
files; run 6 left 23 more unpublished in its codegen pool, 260 files in all)
out of 1522 that produce an object. It is held until P4 finishes (coordinator
decision); everything after the compile has been rehearsed.

### Route

- Source stays on the frozen `be698e8279c` plus the lane patch
  (`frozen-tree-workarounds-20261129.patch`), built by the existing P3a
  (`build/phase3-a/simple`, sha256 `480241e1…`). No rebase onto release: the
  2026-11-29 packaging failure is in P3a's own compiled packaging code, so newer
  source cannot make P3a package P3b, and P3a had already lowered all 1648
  modules of this tree with 0 failures.
- P3a cannot package P3b, so the tail is done outside P3a: a hand packager and
  a hand link (recipe below).
- The 2026-11-28 frozen source tree no longer existed at takeover. Two fresh
  worktrees carry the same commit and patch: `simple-p3p3-src-20261130` (P3b
  source) and `simple-p3p3-pkgtree-20261130` (packager and sanity builds). They
  are separate because two native-builds on one source tree race the SCV
  inventory pointer.
- On a tree with no published SCV snapshot, P3a fails admission with
  `SCV-E-ADMISSION: snapshot-chunk-publish-failed` (it removes its own staging
  directory; fixed on release, recorded with the 2026-11-30 P3a native run
  above). Lane workaround: start the same build with Stage 2, stop it once
  `phase=parse` appears, then launch P3a. Stage 2 publishes the snapshot
  (`scv-revision-v2-b52ef13e…`) and P3a reuses it.

### Runs and guard stops

| Run | Window | Result |
|---|---|---|
| 5 (`build-p3b5`) | 03:22 – 04:16 | Stopped by the lane guard. 237 published objects, 220 of them recorded in `build_cache.sdn`. cgroup peak 37.2G (unit journal), during the parse shards. |
| 6 (`build-p3b6`, `--p3b-cache-from` run 5) | 04:21 – 04:42 | Stopped by the lane guard in its first codegen batch (`done=5 total=48`). No new published object; 23 unpublished pool objects. cgroup peak 27.8G (unit journal). |

- Guard `p3p3-guard5` (`guard5.sh`): when host MemAvailable is below 15 GB it
  stops the packager unit `p3p3-pkg` first and `p3p3-p3b` on the next check; it
  also stops `p3p3-pkg` below 4 GB of free disk. It only stops units. It fired
  at 04:09:34 and 04:15:04 (packager) and at 04:16:09 and 04:42:43 (P3b).
- At both P3b stops P3b held about 22 GB and P4 22–33 GB (`mem.log`, 04:06
  and 04:42). The rest of the host was other sessions' builds: about 37–57 GB,
  inferred as `free` "used" (101 and 92 GB) minus the two units.
- P3b was not running when the host OOM killed P4's MIR worker at 05:28. The
  `p3b=` values for 05:26–05:28 in the lane's `mem.log` are from 2026-11-29:
  that log records times without dates.
- Hold rule now in force: no P3b relaunch until the `p3p3-p4` unit has
  finished.

### Cache reuse across a stop (run 5 → run 6)

| Cache | Reused | Rebuilt |
|---|---|---|
| HIR | 1648 of 1648 (`[hir-cache] hits=1648 misses=0`) | 0 |
| Objects | 0 observed | 23 of the first batch's 43, all already recorded by run 5 — object reuse via `--p3b-cache-from` NOT demonstrated |

Run 6's only codegen batch logged `43 uncached module(s)`, the same count as
run 5's first batch, and reached `done=5 total=48` before the stop. A restart
took 17.6 minutes to reach codegen (`elapsed_ms=1059059`). Until object reuse
is shown, a stop costs that restart plus, in the worst case, every object
built so far.

Why the objects missed is not established. Observed: each
`aot-*.o.capsule-receipt` and each `build_cache.sdn` row carries the absolute
object path under the run 5 build root, and `--p3b-cache-from` copies them
unchanged into a root with a different path. Hypothesis (inferred, untested):
the lookup rejects a receipt whose path is not the current cache path. The next
resume tests it without editing any cache file: the stopped root is renamed
and the new run is given the original root path, so the copied paths are valid
again. The result will be recorded either way.

The run scripts now export `SIMPLE_CACHE_MAX_BYTES=8589934592`, because the
default HIR and frontend cache caps evict entries between launches.

### Hand-packaging recipe (rehearsed on P3a's objects)

Packaging evidence in this subsection is **Rust seed interpreter, diagnostic**:
the packager program is interpreted by the seed. The link and the sanity runs
are native.

1. **Package.** `run_handpkg.sh <cache dir with build_cache.sdn> <work dir>`
   runs `p3b_hand_packager.spl` from the packager tree on the seed
   (`~/.cache/simple-interim-seed/f43f68c218e/simple run`). It calls
   `library_unit_partition_and_package_closure_v1` over the cache rows, links
   the four unit libraries, emits the entry stub and writes a link plan.
   `P_PRODUCER` must be set: left unset, the receipt carries an empty
   `producer_identity` and is refused with
   `receipt.sdn: a required field is missing`.
2. **Link.** `hand_link.sh <plan.txt> <output exe>` links the thin executable
   from the plan, with P3a's `simple.link-command.txt` as the template and
   P3a's runtime objects.
3. **Sanity.** `sanity5/sanity.sh <compiler> <tag>` runs `--version`, a hello
   native-build, `mini_check` and a lambda probe, building from the packager
   tree so it never shares a source tree with a running P3b.

Rehearsal over a copy of P3a's cache index (1522 rows), in `rehearse5/`:

- The packager reported `units=4 entry_objects=2 staged=4 inits=265
  retained=934`. `libsimple-app.so`, `libsimple-compiler.so` and
  `libsimple-std.so` have the same sizes as P3a's;
  `libsimple-compiler-common.so` is 16 bytes smaller.
- The hand-linked executable (sha256 `afb7994d851f…`) has the same RUNPATH and
  NEEDED entries as P3a. `--version` prints `simple-bootstrap 1.0.0-rc.1`,
  hello prints `hello`, `mini_check` prints `executed=3 failed=0`.
- P3a baseline with the same script: `mini_check` prints
  `executed=3 failed=0`; the lambda probe prints
  a raw integer in place of the captured text, e.g.
  `lambda_text=[193849525007041/a/x]`, where `r/a/x` is expected. That is the
  recorded lambda text-capture bug showing in P3a's output.

Compiling the packager with Stage 2 instead was dropped: when the guard
stopped it, its cache held 44 objects (`find`) against `total=786` in its
build log, after 34 minutes of CPU time (unit journal). Stage 2 has no `run`
command, which is
why the seed interprets it.

### Left for P3b

1. After P4 finishes: run 7, resumed at the original run 5 root path (see
   the hypothesis above). Plan for the worst case: no object reuse, all 1522
   objects, up to about 3 hours (inferred from run 2 on 2026-11-29, which took
   10,598 s for all 1648 modules and peaked at 38,343 MB in `mem.log`). If the
   220 recorded objects are reused, about 1300 remain (inferred).
2. Package, link and sanity-check with the recipe above; record sha256.
3. Run the lambda probe on P3b's output to see whether the backported
   `5c1fcf2254a` took.
4. Convergence: P3b cannot match P3a byte for byte (P3a came from the
   unpatched tree through Stage 2 and was packaged by the compiler). A real
   check needs a P3c built by P3b.

## Workaround inventory — 2026-11-30

Read-only inventory so the bootstrap workarounds can be removed quickly once
self-hosted binaries exist. Release-branch line numbers are pinned to
`origin/release/1.0.0` at `854ba04d6cf` (the same lines as at `b4cb7d8319e`).
Lane-only line numbers refer to the patched frozen tree, which is `be698e8279c`
plus `/home/yoon/dev/p3p3-lane-20261128/frozen-tree-workarounds-20261129.patch`.
That patch is byte-identical to `packager/tree.patch`. It also equals the
uncommitted diff in `/home/yoon/dev/simple-p4-src-20261130`, apart from the
untracked spec file. No other `*.patch` or `*.diff` file exists under the lane
directories (build and cache directories excluded).

**Gate meanings.** Each row names the binary that must be rebuilt before the
workaround can be removed.

- **seed**: redeploy the Rust seed from release with cargo. No bootstrap is needed.
- **S2**: a Stage 2 built from a tree that contains the fix.
- **S3/P3b**: a self-hosted Stage 3.
- **open**: the underlying bug is not fixed.
- **re-root**: the workaround exists only in a lane tree and goes away when the lane is rebuilt on release.

Every fix cited for the release-branch rows is an ancestor of the frozen
`be698e8279c` unless the row says "after frozen" or "not recorded". The lane Stage 2 and P3a
(`480241e1…`) therefore compiled those fixes from source. All ten `.sdn` bug
records are still `fix-implemented-verification-pending`. The deployed seed's
source revision is not recorded in the lane evidence: `s2/admission.env` carries
only hashes.

### On release/1.0.0 — tagged (16 sites, 15 bug ids)

| # | Site | What it avoids | Bug | Fix on release | Gate |
| --- | --- | --- | --- | --- | --- |
| R1 | `src/compiler/35.semantics/enum_contract/hir_match_coverage.spl:237` | a pre-fix seed does not infer `walk_hir_expr<MatchSiteScan>`'s generic identity parameter, so the site keeps an explicit `MatchSiteScan` annotation | `mono_return_context_and_fixed_nominal_binding_2026-10-05` (CLOSED 2026-11-02 as stale). That closure covers only the deleted `40.mono` (`200a05f5bc8`); this `35.semantics` site is live. | Rust seed `generic_identity_param` fix in `compiler_rust/.../hir/lower`; `recover=58246517a37` | seed. The tag says to keep it "until pre-fix frozen Stage-1 seed binaries are superseded". |
| R2 | `src/lib/common/crypto/argon2.spl:287` | seed JIT `[u64].push` flips bit 62 for values >= 2^63 | `jit_u64_array_push_high_bit_corruption_2026-11-27` | `15bf25d31f6` | seed |
| R3 | `src/lib/common/crypto/pbkdf2.spl:141` | seed JIT u8 repeat-literal copy/push leak | `jit_u8_repeat_literal_copy_push_leak_2026-11-27` | `cb5910dc404` | seed |
| R4 | `src/compiler/90.tools/fix/rules/impl_/lint_star_import.spl:481` | seed chained `Value::Str` `rfind`/`last_index_of` missing | `seed_nested_call_rfind_missing_2026-11-15` | seed fix in `interpreter_helpers/method_dispatch.rs`; fix commit not recorded (`recover=8e96296d9e6` is the red test) | seed |
| R5 | `src/app/cli/shard_worker_reap_v1.spl:218` | seed native inline if/else or-chain evaluating false | `seed_native_inline_if_else_or_chain_false_2026-11-27` | `f63e2e35906d` and #12278 (`d4f41864e4a`) | seed, plus a native pass of ladder rung 2 |
| R6 | `src/os/kernel/loader/byte_utils.spl:49` | seed binds text `x.byte_len()` in a closure to a free `byte_len`; the cold SCV admission of arm64 Stage 2 was refused | `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` | `39fb9d1b0b4` and PR #12182 | seed. Removing it means renaming `lb_byte_len` back. |
| R7 | `src/compiler/10.frontend/core/types.spl:1914` | frozen Stage 2 erased generic `[T]` promotion over nested global arrays; keeps the concrete `_type_pool_promote_root_*` helpers | `phase3_global_pool_generic_inference_workaround_2026_10_10` | `53afb8c62cb`; `recover=28df8ceac42` | S2 |
| R8 | `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:86` | erased generic getter re-boxes record handles | `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | PR #11912 (`133ccb53409`); `retire_after_stage2_seed=162c481782f` | S2. Remove together with R9. |
| R9 | `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:218` | same as R8 | same as R8 | same as R8 | S2 |
| R10 | `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:1599` | frozen Stage 2 binds the Option box rather than the text in `if val x = dict.get(k)`; the symptom was a `_tls_end` access violation | `stage2_if_val_text_option_transport_tls_end_2026-11-04` | `dc662dde275` | S2 |
| R11 | `src/compiler/80.driver/driver_build/file_fiber_tldr_bridge_v1.spl:293` | LLVM if-val / else-match value is void at the join | `phase2_llvm_if_val_match_value_void_2026-11-16` | fixed in `50.mir`; fix commit not recorded. The verification commit is `1f1dd4a9950` (after frozen). | S2 |
| R12 | `src/lib/common/sdn/parser.spl:33` | `.bytes()` was unresolved on an inferred `trim` receiver | `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23` (doc: open) | `bytes_receiver_has_declaration` is present; fix commit not recorded | S2 |
| R13 | `src/lib/nogc_sync_mut/orchestration/host_linux_service_agent_v4.spl:1363` | MIR error on a cross-module struct field default | `mir_cross_module_struct_field_default_error_2026-11-19` | `0393bef2378` | S2 |
| R14 | `src/compiler/80.driver/driver_build/incremental.spl:1580` | frozen Stage 2 parser rejects a continued if-expression with a trailing `else` | `stage2_ifexpr_continuation_else_parse_2026_11_01` | PR #5768. The bug doc says it is revert-ready after a Stage 3 self-build. | S3/P3b |
| R15 | `src/lib/common/contracts/container/pure_backend_v1.spl:25` | cold HIR leaves public interface constants unresolved; keeps an explicit `: text` | `p3_cold_hir_unresolved_public_interfaces_2026-10-05` | "w8-2"; fix commit not recorded (`a2fc53df77e` is a test runner) | S3/P3b |
| R16 | `src/compiler/80.driver/cache/stage_async_v1.spl:46` | a native generic Future returns wrong values, so the AOT compiler keeps the direct stage call | `native_generic_future_await_refused_2026-11-29` (open) | none. `42f3028e146` (after frozen) only gates the seam. | open. Keep. |

### On release/1.0.0 — untagged (not visible to the `@workaround` grep)

| # | Site | What it avoids | Bug | Fix on release | Gate |
| --- | --- | --- | --- | --- | --- |
| U1 | `src/lib/gc_async_mut/gpu/engine2d/engine.spl:1710,1739,3986` (explicit `.unwrap()` after an `is_none()` guard) | Option local was not narrowed into a non-optional trait slot ("missing native trait implementation: RenderBackend") | `option_narrow_trait_field_assign_empty_owner_2026-11-29` | workaround `f94e04db1a9` and #12682. The fixes, both after frozen, are #12756 (`7f67d575606`, seed HIR) and #12758 (`8e07e1ed363`, MIR). | S3/P3b built from `>= 8e07e1ed363`. Optional: an explicit `unwrap()` is valid code. |
| U2 | `src/lib/nogc_sync_mut/sffi/spl_fonts.spl`, `src/lib/common/encoding/sfnt_glyf.spl` (#12682: u8 compares done through `.to_i64()`, memo reset removed) | P4 native-build failures | no bug id recorded | none recorded | Unknown. File a bug before reverting. |

### Lane-only (frozen tree, not on release)

| # | Site (patched frozen tree) | What it avoids | Bug | Fix on release | Gate |
| --- | --- | --- | --- | --- | --- |
| L1 | `src/compiler/80.driver/driver_build/library_unit_dynlib_v1.spl:1228-1236,1257-1262,1731-1733` (named `_dynlib_load_manifest_at_base_v1` replaces the `fn(dir: text)` lambdas) | a lambda's text parameter and captures were lowered untagged by Stage 2, so P3a read no manifest | `self_hosted_lambda_text_params_lowered_untagged_2026-11-29` | `5c1fcf2254a` (after frozen). Release keeps the lambdas. | re-root. In the frozen lane it can go only at P3b, because P3a was compiled by the pre-fix Stage 2. |
| L2 | same patch: `convert_nodes.spl`, `primary_expr.spl`, `switch_operators_calls.spl`, and `lambda_lift_text_capture_spec.spl` | not a workaround: a backport of `5c1fcf2254a` (same 4 files) | as L1 | `5c1fcf2254a` | re-root |
| L3 | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl:5901-5909` (reads the `contain` attribute) | the frozen `Style` lacks `contain_layout`/`contain_paint` | `frozen_be698e8_web_render_hir_breakage_2026-11-29`. It has no standalone doc. Its record is the § "Related: frozen-tree full-CLI HIR breakage" of `self_hosted_lambda_text_params_lowered_untagged_2026-11-29.md`, which names the id. | release `Style` has the fields (`..._style.spl:448`) | re-root |
| L4 | `.../simple_web_html_layout_renderer_paint_gradients_text.spl:1275-1278` (`_ttf_fallback_scale` backport) | the frozen tree calls a helper it never defines | as L3 | defined on release | re-root |
| L5 | `src/lib/gc_async_mut/gpu/engine2d/engine.spl:1729-1732` (`active.unwrap()`) | same defect as U1 | as L3, really U1's bug | as U1 | re-root (release carries U1) |
| L6 | `/home/yoon/dev/orch-p3a-evidence-20261130/workarounds.patch`: `src/app/orchestrator/host_identity_profile_template_v2.spl:12` on tree `8e07e1ed363` (imports from `host_identity_ssh_projection_types_v1`) | `E-RTI-004`: the P3a cannot resolve a nominal type through a `pub use` re-export | `p3a_rti_004_nominal_type_through_unbraced_pub_use_reexport_2026-11-30` (filed 2026-11-30, open). The lane tag is `@workaround(P3a …)`, not the `bug=<id>` form. The defect is probably related to §1 of `hir_import_resolution_unbraced_reexport_and_module_alias_leak_2026-11-13`; that link is not confirmed. | not landed | open. Release line 12 still imports through the unbraced facade, so a P3b built from release hits the same error. Fix it before re-rooting. |

### Lane-operational (no source site)

| # | Workaround | Bug / evidence | Fix on release | Gate |
| --- | --- | --- | --- | --- |
| O1 | HIR warm-up pool refused because it cannot pin RUNPATH, so HIR falls back to in-process serial (~19 min, ~19 GB) | `p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29` | #12595 (`86e1f5eeb1f`, after frozen) | P3a/P3b rebuilt with the #12595 runtime |
| O2 | hand packager (`packager5/p3b_hand_packager.spl`), `hand_link.sh`, Stage 2 `run_snapseed.sh` publishing the SCV snapshot before P4 because the P3a SCV self-reaps | `TAKEOVER_NOTES.txt`, `p4-lane-20261130/LANE_NOTES.txt` | none recorded | the next P3a/P4 producer |
| O3 | `mir-shard.*.peak_kib` record moved aside so that P4 admission fits the 29 GB budget | `LANE_NOTES.txt` run6, `p4_single_mir_worker_over_60gb_2026-11-30` (draft) | none | P4 |
| O4 | `SIMPLE_FRONTEND_CACHE=0` for the P4 build (lane wrapper override `P4_FRONTEND_CACHE=0`; cache directories untouched) | `spab_frontend_cache_hit_empty_custom_primitive_symbol_ids_hir_panic_2026-11-30`: a packed `.spab` hit leaves `custom_primitive_symbol_ids` empty and HIR lowering of a `unit` module panics | `a476fd86b58` (on release, after frozen) | re-root: release needs no workaround |
| O5 | `SIMPLE_ICE_SKIP_MODULES=mir_lower:<module>` for the six engine2d SPIR-V blob modules and `engine2d.engine`; they are compiled by hand after the pool | `p4_single_mir_worker_over_60gb_2026-11-30` § "Second failure mode" (+32 GB in 13 s in staged batch 11) and `mir_shard_ledger_seals_finished_claims_as_crash_on_worker_death_2026-11-30` | none | the spiking module isolated and fixed, or the ledger fix |
| O6 | `SIMPLE_CACHE_MAX_BYTES=8589934592` so the HIR cache (about 1.6 GB for the full CLI) is not swept below what the next process needs | `native_build_relaunch_reuses_no_frontend_or_hir_cache_2026-11-30` | see that record | that fix on the producer's source |

### Removal order

Use `simple workaround-recover --bug=<id>` (dry-run first, then `--apply`).
Sites that carry a `recover=` sha lead each tier.

1. **Nothing is removable before a rebuild.** No site has a fix that is both landed and verified against the binary that compiles it.
2. **One seed redeploy from release**, then R1 (`recover=`) and R2-R6. Run each bug's `reproducible_by` spec on the redeployed seed; R5 also needs ladder rung 2.
3. **One batched Stage 2 rebuild from release**, then R7 (`recover=`), R8+R9 together, then R10, R11, R12, R13. The cited fixes for R7-R10, R12 and R13 predate the frozen tree, so the lane Stage 2 is expected to qualify for them. R11's fix commit is not recorded, and its only cited sha, `1f1dd4a9950`, is after frozen, so R11 needs a Stage 2 built from release. No removal proof exists for any of them yet.
4. **The first release-built P3b (S3)**, then R14, R15, U1 (optional), O1 and O2.
5. **When the lane re-roots on release**, L1-L5 disappear. L6 needs a compiler fix (`p3a_rti_004_nominal_type_through_unbraced_pub_use_reexport_2026-11-30`) before that, or it returns as a P3b failure on release.
6. **Keep R16** until `native_generic_future_await_refused_2026-11-29` is fixed. U2 needs a bug id first.

Verified removable on release today: **0**. Every release-branch fix is either
recorded as verification-pending or gated on a pre-fix binary being superseded.

## Status — 2026-11-30 evening (P4 lane: run 12 result, hand compiles, run 13 resume)

Continues "Status — 2026-11-30 (P4 lane, in progress)" above. Producer is still
P3a (`480241e1fa8d…`, pure Simple), and the tree is still frozen `be698e8279c`
plus the lane patch. Every P4 object comes from P3a. The Rust seed is used once,
as an interpreter for the hand packager, and that step is labelled
**Rust seed interpreter, diagnostic**. It produces no P4 object.

**Measured** means read from a log, ledger, kernel log or `time -v` in lane
`/home/yoon/dev/p4-lane-20261130`. **Inferred** means reasoned from those, and
not observed.

### Run 12 (12:03–18:18)

Measured:

- **Worker 1** (owner 0/2) sealed its share at 15:30 with `claimed=2113`:
  2,105 PASS and 8 FAILED. Six of the failures were the skip list as intended
  (`engine2d.engine` and five SPIR-V blob modules). Two were genuine P3a MIR
  failures:
  - `lifecycle_journal_v1`: `p3a_unit_comparison_no_operator_impl_2026-11-30`.
  - `os.compositor.host_compositor_core`: `incompatible native trait object
    signature … blit_pixels parameter 5 … expected=array[222180223077425]
    actual=array[3]`; see `native_trait_array_size_key_prints_option_word_2026-11-30`,
    fixed on release by #13032.
  MIR ran 12:43–15:30, 66 batches. Peak worker RSS was 72.0 GB (batch 65), up
  from a 47 GB baseline.
- **Worker 2** (owner 1/2) was killed at 18:18:49 by the lane's own memguard
  (host MemAvailable 2 GB), at 1,501 of its 2,112 modules. The cause was the
  lane's own error: orphaned hand-compile scopes, see
  `lane_queue_unit_stop_leaves_systemd_run_scope_children_2026-11-30`.
  **Lesson: stopping a queue unit does not stop its `systemd-run --scope`
  children. Stop the scope.**
- Kept: the object cache and `build_cache.sdn` (3,302 rows from both workers).
  Worker 2's 1,504 claims got no ledger terminals.

### Hand compiles by P3a

Each module was compiled by P3a on the positional per-file route
(`native-build <file> --profile=prod --release --strip --mode one-binary`), in
the hand-compile tree `/home/yoon/dev/simple-p4-spabtest-20261130`, which is
frozen + lane patch + tagged backports. Settings: `SIMPLE_FRONTEND_SPAB=0`, and
each compile in its own `MemoryMax` scope. The final link of each per-file
build fails on `__simple_main`, which is expected because a library module has
no main. The objects are stored anyway.

| Module | Route / workaround | Measured result |
|---|---|---|
| `lifecycle_journal_v1` | per-file, backport of `ce78c7d700d` | 7 objects, module init symbol defined |
| `host_compositor_core` | **"HIR cache off + whole-program, SPIR-V skipped"**: `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 SIMPLE_HIR_CACHE=0` + `SIMPLE_ICE_SKIP_MODULES` for the six SPIR-V modules. No source change. | 2,242 s, peak 15.0 GiB, 441 objects, 0 trait-signature errors |
| `engine2d.engine`, `engine2d.backend_vulkan` | produced by the same compositor build | engine object 934 KB, 718 defined symbols |
| `shadow_rect_spirv` / `affine_coverage_spirv` / `font_spirv` / `spirv_raster_blobs` | per-file, 30G cap | peaks 11.4 / 18.1 / 19.7 / 28.4 GiB; objects stored |
| `gradient_layer_spirv`, `glass_material_spirv` | per-file, 30G cap | cgroup OOM at the 30G (GiB) cap, no object; re-run under 60G (below) |

Further compile facts:

- The per-file route with `SIMPLE_HIR_CACHE=0` alone is refused: "HIR
  sharding is disabled". The whole-program build with the HIR cache off and
  without the skip list hit a cgroup OOM at 30 GB, because its 513-module
  closure pulls in the SPIR-V modules.
- Inferred: the compositor workaround works because both the trait side and
  the impl side are lowered fresh in one process, so neither side is decoded
  from a provider. The real fix is #13032.
- SPIR-V memory: `p3a_spirv_blob_module_compile_peak_rss_12_to_30gb_2026-11-30`.
  Peak RSS is 135–255 MB per KB of source, and it is not a function of
  source size alone.

### Run 13 (resume, launched 18:36)

Run 13 is a resume, not a restart. It has the same tree and build root, 1 MIR
shard, and `SIMPLE_MIR_SHARD_ONLY_PATHS` set to 676 snapshot-absolute paths:
the 643 modules no worker claimed, plus 33 of worker 2's claims that have no
object row.

Measured:

- The restriction is honoured. The ledger inventory is the full 4,225
  modules, but every claim maps exactly to `only_paths.txt`: 108 of 108 at
  19:15, checked by exact module name.
- The progress line still prints `total=4225`. Its `done` counter includes
  the excluded modules.
- About 1.6 min per 32-module batch, with peak worker RSS 45–48 GB.
- One genuine P3a MIR failure:
  `lib.nogc_async_mut.container.pure_adapter_v1`. See
  `p3a_untyped_option_local_method_unresolved_2026-11-30`, fixed on release
  by `83f01779b32`, which is backported in the hand tree.

Run 13 ended at 19:56 (measured): `[mir-shard] owner=0/1@0 status=FAILED exit=1
claimed=676 finished=true`. That was 21 batches in 45 minutes, peak worker RSS
46.2 GB. The aggregate reports `failed_modules=3550`: the 3,549 excluded
modules plus `pure_adapter_v1`. So the pool's link step is blocked, as
expected, and P4 is linked by hand.

`build_cache.sdn` grew from 3,302 to 3,857 rows, which is exactly the 555
modules the log reports as `uncached` codegen. The other 121 of the 676
modules have no row. Each was classified two ways: by its top-level
declarations, and by a binary search of all 4,164 pool objects for its dotted
symbol prefix. Pool objects name symbols `<module>.<item>` and have no
module-init symbol.

| Class | Count | Evidence (measured) |
|---|---|---|
| Facade | 103 | only `use` / `export` / `mod` lines and docstrings; no `fn` or declaration |
| Objectless types | 17 | trait signatures, structs, enums, `extern` blocks, a class with no methods, and the `MirTextCodegen` trait, which has 48 default bodies. No object defines or references any of their symbols. |
| Real gap | 1 | `pure_adapter_v1`: one object references it; it is in the hand-compile queue |

Inferred, to be confirmed by the hand link: none of the 120 non-gap modules
needs an object.


### Hand-link recipe

P3a cannot package library units itself: the lambda text-param miscompile
that failed P3b packaging also hits here. So P4 is packaged and linked by
hand. Scripts are in `<lane>/handlink/`.

1. `merge_rows.sh <work>`: the pool's `build_cache.sdn` plus one row per
   hand-compiled module. Hand rows keep their object paths; their source paths
   are rewritten to the run-12 snapshot root.
2. `run_handpkg.sh <work>`: `p4_hand_packager.spl` (from the P3b lane),
   interpreted by the interim Rust seed. **Rust seed interpreter,
   diagnostic.** It writes the `libsimple-*.so` units and `plan.txt`. Every
   object it packages was produced by P3a.
3. `hand_link.sh <work>/plan.txt <work>/out/simple`: clang + lld. The link
   command follows P3a's own `simple.link-command.txt`, and the runtime
   objects are P3a's `simple-rt-objcache`.

Rehearsal on the partial pool (measured, 17:54): packager rc=0 in about 8 min
under 16G (`units=4 entry_objects=2 inits=436 retained=1173`). The link
failed with `undefined reference` errors. Correction (2026-11-30 21:00): lld
stops at 20 errors by default, so the rehearsal saw only the first 20, all
module symbols. The full list is in the section below.

### Remaining work at 20:35 (measured state)

- `pure_adapter_v1` was compiled by P3a on the compositor's whole-program
  route (HIR cache off, SPIR-V skip list, 30G): measured 1,563 s, peak 10.9 GiB,
  525 objects, 0 MIR failures, module object stored. The per-file route was too
  slow for its 346-file closure: about 19 s per module, so it would have
  exceeded the 3,600 s timeout. It was stopped together with its scope.
- `glass_material_spirv` and `gradient_layer_spirv` come next, one at a time
  under 60G, each gated on MemAvailable >= 100 GB.
- Then `merge_rows.sh`, the hand packager, `hand_link.sh`, and the sanity
  checks: `--version`, hello, and a small `test` run that must report
  `executed>0 failed=0`; then record the sha256.
- After that, P3b is released.


## Status — 2026-11-30 night (P4 lane: hand link, K1 binding, runtime symbols)

Continues the evening section. The producer is still P3a (`480241e1…`); the
hand tree carries tagged `@workaround` backports only, and nothing on release
changes. "Measured" and "inferred" are used as in the sections above.

### Last hand compiles (measured)

| Module | Route | Result |
|---|---|---|
| `backend_vulkan_glass_material_spirv` | per-file, 60G cap, gate MemAvailable >= 100 GB | 213 s, peak 57.8 GiB, object stored |
| `backend_vulkan_gradient_layer_spirv` | same | 141 s, peak 33.9 GiB, object stored |
| `app.orchestrator.host_identity_profile_template_v2` | whole-program, HIR cache off, skip list; tagged import workaround for `p3a_rti_004_nominal_type_through_unbraced_pub_use_reexport_2026-11-30` | 172 s, peak 2.1 GiB, 91 objects, both missing symbols defined |

`host_identity_profile_template_v2` was a real gap: a run-12 worker-2 MIR
failure (E-RTI-004) that was never sealed, because worker 2 died before it
wrote terminals. It was then excluded from run 13 as a presumed objectless
module. The archived run-12 log has no other unhandled MIR failure. In the
full link the only Simple-module symbols left undefined were its two
functions, so none of the 120 other no-row modules was a gap.

Merged rows: 3,867 (3,857 pool + 10 hand). Hand packager (**Rust seed
interpreter, diagnostic**): rc=0 in about 13 min, `units=4 entry_objects=2
inits=581 retained=1644`.

### First full link (measured)

With `-Wl,--error-limit=0`, the executable link reports 283 undefined
references from the staged `.so` units. The units themselves are linked with
`--allow-shlib-undefined` (`library_unit_dynlib_link_flags_v1`); the
executable is not.

- 2 Simple-module symbols (`host_identity_profile_template_v2`, above).
- 238 `rt_*`. The core-C bundle (P3a's 48 `simple-rt-objcache` objects plus
  the primitive archive, the same set the P3 hand link used) defines none of
  them. Classification (`handlink/final/rt_classification.txt` in the lane):
  - 17 are baremetal C only (`src/runtime/startup/baremetal/`);
  - 6 `rt_retained_private_credential_*` have Linux C source in
    `src/runtime/runtime_retained_private_credential_v1.c`, but that file is in
    no core-C bundle source list, frozen or release;
  - 3 are pure-Simple runtime functions in `src/runtime/simple_core/`
    (`rt_term_poll`, `rt_term_read_timeout`, `rt_write_u32s_strided_to_raw`)
    that this route does not link;
  - 212 have no C source in the tree: vulkan 66, metal 34, the 33 seed Rust
    CLI handlers `rt_cli_*` (the bare `rt_cli` has baremetal C only and is counted in the 17; the second link below groups all 34, `rt_cli` + 33 `rt_cli_*`), winit 10, oneapi 10, intel 10, arm 8, mmio 5,
    engine2d 5, cuda 4, webgpu 3, virtio 5, and a hosted tail (`rt_mlock`,
    `rt_munlock`, `rt_msync_flags`, `rt_madvise_raw`, `rt_compile_to_native*`,
    `rt_font_load_array`, `rt_gui_blend_span8`, `rt_cpu_arch_name`, …).
- 43 platform externs: `sd_bus_*` (31), `pmm_*` (6), Win32 (`HeapAlloc`,
  `HeapFree`, `GetProcessHeap`, `GetModuleFileNameW`,
  `UpdateProcThreadAttribute`), and `simpleos_syscall`.

`libsimple_native_all.a` from the Stage 2 runtime path would cover 135 of the
283. It was **not** used: it is the Rust runtime, and its `rt_cli_*` are
seed-delegating.

### K1 composition (measured; wrapper cause filed)

A **diagnostic probe**, not the product, linked with `--allow-shlib-undefined`
on the executable. It loaded, but every command, `--version` included, exited
1 with `PLUG-E-K1-POLICY: binary composition does not match requested policy`.
The P4 build cache holds the fail-closed stub
`src/compiler/80.driver/bootstrap_k1_selected.spl` (policy `"unselected"`) and
zero rows under `src/compositions/`. The wrapper cause is
`build_phase3_phase4_p4_commands_bind_no_k1_composition_2026-11-30`, now fixed
on release by PR #13138 (`08a12e572cc`).

Lane fix, coordinator decision (a). P3a compiles
`src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl`
(the K1 that P3a itself was built with) in the hand tree. The entry is a
lane-only, untracked file that imports `compiler.driver.bootstrap_k1_selected`,
with the K1 root first, as in the P3 command. The build is whole-program with
the HIR cache off and a closure of 1,209 modules. It took 5,027 s, peaked at
21.3 GiB and produced 1,108 objects. Its own test binary prints
`llvm-cranelift`.

Two earlier attempts failed, and both are recorded in the lane notes.

- **Stopped build left ICE attributions.** A whole-program build that is
  stopped leaves "worker died" ICE attributions in its cache directory. A
  relaunch must use a fresh label.
- **Large skip list aborted the build.** A MIR skip list covering every
  already-pooled module empties whole-program batches, and `empty mir_modules`
  then aborts the build.

P3a names the composition's symbols
`compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.*`.
P4 callers reference `compiler.driver.bootstrap_k1_selected.*`. This is filed
as `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30`.

`handlink/merge_k1.sh` (tagged workaround) does four things:

1. It drops the stub row.
2. It adds the composition row under the stub's snapshot path.
3. It adds only the K1-closure rows that have no pool or hand row. There are
   27 of them, including `static_backend_{cranelift,interpreter,llvm}_port`,
   `static_backend_cranelift_jit_lane`, `driver_bootstrap`, and the
   cranelift and interpreter adapters.
4. It copies each added object and renames six symbols with `llvm-objcopy-23
   --redefine-syms`. Only symbol names change, not code.

The six renamed symbols are `bootstrap_compile_context_to_native_local`,
`bootstrap_compile_to_native_local`, `install_selected_k1_backend_table_v1`,
`selected_k1_backend_policy_v1`, `selected_k1_backend_table_diagnostic_v1` and
`selected_k1_backend_table_v1`. Each goes from the `compositions.…` prefix to
`compiler.driver.bootstrap_k1_selected.`.

Existing pool objects are reused. The merged cache is recorded as having 3,895 rows (note: arithmetic from `3,867 - 1 + 1 + 27` above yields `3,894`; the 1-row difference vs `3,895` is unresolved against the offline lane log).

Executable link policy, coordinator decision, narrow (b):
`--allow-shlib-undefined` is allowed on the executable only when both of
these hold:

- zero Simple-module symbols are unresolved;
- zero unresolved `rt_*` symbols are ones the C runtime should provide.

The remainder must be platform externs that are unreachable on Linux. The
exact list goes into the link log.

### Second full link (measured, 2026-12-01 00:0x)

The hand packager (**Rust seed interpreter, diagnostic**) ran on the
3,895 rows with rc=0: `units=4 inits=583 retained=1722`. One extra object went
into the link. It is `runtime_retained_private_credential_v1.c`, compiled with
clang using the core-C flags of `runtime_compiler.spl`. It is filed as
`core_c_bundle_omits_retained_private_credential_runtime_2026-11-30`.

**Strict link** (no `--allow-shlib-undefined`): rc=1 with 275 undefined
references.

- **Simple-module symbols: 0.**
- **Symbols that core-C defines: 0.** The credential six are resolved.
- The remainder is classified in the lane, in `handlink/final2/strict/rt_class2.txt`:

| Class | Count | Disposition |
|---|---|---|
| GPU/platform Rust-only (vulkan, metal, winit, oneapi, intel, arm, mmio, engine2d, cuda, webgpu, virtio) | 163 | may stay unresolved |
| baremetal C only (`rt_hlt`, `rt_lgdt`, `rt_port_*`, `rt_*_msr`, …) | 15 | may stay unresolved |
| `sd_bus_*` 31, `pmm_*` 6, Win32 4, `UpdateProcThreadAttribute`, `simpleos_syscall` | 43 | may stay unresolved |
| `rt_cli` + 33 `rt_cli_*` (seed Rust CLI handlers) | 34 | full-CLI qualification **blocker** |
| hosted, no core-C owner (`rt_mlock`, `rt_compile_to_native*`, …) | 13 | **blocker** |
| `simple_core` only (`rt_term_poll`, `rt_term_read_timeout`, `rt_write_u32s_strided_to_raw`) | 3 | **blocker**; no C twin added |
| platform/hardware, coordinator-approved 00:2x: `rt_dma_bytes_to_array`, `rt_ghdl_verify_return_zero_contract`, `rt_ghdl_verify_vhdl_constraints`, `rt_opengl_get_last_error` | 4 | may stay unresolved |

`rt_class2.txt` still labels the 4 approved symbols `UNAPPROVED_*`; the
approval is recorded in the lane at `LANE_NOTES.txt` 00:14.
The exact allow list, all 275 names, is `handlink/final2/strict/rt_class2.txt`
for the `rt_*` names and `strict/undef_names.txt` for the rest. It is the
`--allow-shlib-undefined` scope of this link (tagged workaround).

The blockers are filed as
`full_cli_unresolved_rt_cli_and_hosted_runtime_symbols_2026-11-30`, with the
exact symbol lists. That doc also gives the measured ABI reason why P3a's
`simple_core` objects cannot join a core-C link.

**Allow-shlib link** (tagged workaround, narrow (b)): rc=0.

| Artifact | sha256 |
|---|---|
| `p4-lane-20261130/handlink/final2/rel/simple` | `0a54f2dceaa0750736108a4ad09e73c7346f9645977f8ea84758b1501c4efca7` |
| `lib/libsimple-app.so` | `29b998a2bf2e49696b7946607075a77b802962c2251c565c5203388a1a6e4f76` |
| `lib/libsimple-compiler.so` | `f97a2f444531d7e571a8d774f231d78394764004843b1fbe5ec275fc9b3d6382` |
| `lib/libsimple-compiler-common.so` | `9fbd0196725ef1aadfab36cbfca75807f8795267dd5a9a1cb70ff8efb748cb90` |
| `lib/libsimple-std.so` | `849e5277f03bb5f9d9854dcb67e2521afaf8b8410119b0158eab652dadb19b40` |

### Sanity (measured)

| Check | Result |
|---|---|
| `--version` | rc=0, `Simple v1.0.0-rc.1`, **no PLUG-E-K1-POLICY** |
| hello (`print "hello from p4"`) | rc=0, prints `hello from p4` |
| `run` of a small program | **fails**: `var u = 0; val k = 2; u = u + k` gives `unresolved method call: merge (receiver kind i64)` |
| `test` of a 2-`it` spec | **fails**: `executed=1 passed=0 failed=1`, `Interpret error in app.test_runner_new.test_db_lane_main: invalid operands for <=` |

These `run` forms pass: `t = t + 5`, `val c = a + b`, `u += i`, a `while`
counter, and `for` with `print`. The test failure is not an unresolved
`rt_cli_*` symbol. The failures are filed as
`hir_interpreter_no_merge_arm_for_desugared_scalar_add_2026-12-01`.

It is a **source bug, not a P3a miscompile**. Three producers were measured:

- P3a `native-build` of the reducer prints `u=2`;
- the Rust seed `run` (diagnostic) prints `u=2`;
- only the pure-Simple HIR interpreter fails.

The mechanism: `collection_desugar` Pattern B turns `u = u + k` (an
identifier addend) into `u.merge(k)`. MIR lowers scalar `merge`, but the HIR
interpreter backend has no `merge` arm. The `<=` failure under `test` is not
yet triaged.

**The P4 is a diagnostic binary, not released** (coordinator decision (a)).
`P4_RELEASED` is not written; the sha256 sums above are recorded as
diagnostic only. The coordinator releases P3b directly, since P3b does not
consume P4.
