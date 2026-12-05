# Orchestrator native qualification — DIAGNOSTIC pre-run on P4 `final5` (2026-12-04)

**DIAGNOSTIC ONLY. No row in this file is a qualification result.** The binary
was hand-packaged by the Rust seed interpreter with `@workaround` backports
(#13146, #13194, #13235, #13266; TODO 508/509). Every verdict below also used
three diagnostic deltas (listed under "Harness deltas"). The purpose is to
make the rerun on the clean P4 (TODO 508) one command per row and to name what
blocks a clean PASS today. No TODO status was changed.

## Binary identity

| item | value |
|---|---|
| exe | `/home/yoon/dev/p4-lane-20261130/handlink/final5/rel/simple` (aarch64 Linux, 2,473,272 B, `RUNPATH $ORIGIN/lib`) |
| exe sha256 | `ca27041ca6a31f7f4bd9b55718d795b206c082d5ab7ce552c9183ab92f507f84` |
| `lib/libsimple-app.so` | `dea0821d5e7d0d241246edab5d4221dd0c73108e6a76db6f398b4758b818746b` |
| `lib/libsimple-compiler-common.so` | `f8a5748fc2b3014528d44a406296b77609ec73de62565b5cc117e7ca8e90f9c4` |
| `lib/libsimple-compiler.so` | `912fea5194b24727494dacf355f0098065ba2fd48a1fa5e28bff68ca293fe9d3` |
| `lib/libsimple-std.so` | `cfb557b6bc8cec57fa7aaee8fdb63b2ffb1e2b7e03c6f6e05917091338c46dc7` |
| `--version` | `Simple v1.0.0-rc.1` |
| source tree (cwd) | fresh `release/1.0.0` worktree at `209a01688b9` |
| host | shared aarch64, 121 GiB, a 52 GiB Phase 4 build running alongside |

## Harness deltas (all DIAGNOSTIC; drop every one on the clean P4)

1. **SCV chunk pre-seed.** Without it every `test`, `run` and `native-build`
   on this binary exits in ~20-60 s with
   `SCV-E-ADMISSION: snapshot-chunk-publish-failed:src/app/__init__.spl`
   (bug `doc/08_tracking/bug/scv_first_chunk_staging_removed_p4_2026-12-01.md`;
   this run's strace addendum shows the staging reaper calling `kill(8*pid, 0)`
   on its own directory). Applied once per worktree, the same shape as
   `ORCH_SCV_PRESEED=1` in the guest wrapper:
   `d=build/scv/objects/chunks; mkdir -p $d; h=$(sha256sum src/app/__init__.spl | cut -c1-64); cp src/app/__init__.spl $d/sha256_$h.blob; chmod 0444 $d/sha256_$h.blob`.
   The clean-P4 source tree (`simple-p4clean-src-0353b6db094`, head
   `fb57212a678`) runs `scv_compile_snapshot_recover_v1` BEFORE
   `secure_temp_dir_raw`, so the trigger should be gone there; verify by
   running without the pre-seed first.
2. **`SIMPLE_MCDC_INCLUDE=no/such/dir`.** The runner exports
   `SIMPLE_MCDC_MODE=on`; on this binary the MC/DC obligation manifest is built
   quadratically (TODO 510) and `host_identity_v1_spec` alone goes
   10 GiB -> OOM, 18 GiB -> OOM (16.8 GB). With the knob it runs at 4.5 GB.
   The clean-P4 tree already carries the linear manifest builder
   (`ast_coverage_inventory.spl`), so the knob should not be needed.
3. **Outer scope + timed wrapper.** Each row ran inside ONE
   `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` with the
   runner's own cgroup wrap disabled (`ORCH_QUAL_MEM_MAX=0`) so nothing escapes
   the cap, `SIMPLE_TIMEOUT_SECONDS=0`, and `<bin>` replaced by this wrapper
   to log peak RSS per invocation:

   ```sh
   #!/bin/sh
   B=/home/yoon/dev/p4-lane-20261130/handlink/final5/rel/simple
   exec /usr/bin/time -a -o "${ORCH_DIAG_RSS_LOG:?}" -f "maxrss_kb=%M wall_s=%e rc=%x args=$*" "$B" "$@"
   ```

   `ORCH_QUAL_PEER_SCOPE=0` was tried and dropped: it breaks the runner's
   selftest case 7 (`peer-build descendant ... survived the timeout`), which is
   correct behaviour for that case.

## Row verdicts

Summary (all DIAGNOSTIC):

| TODO | row | verdict | what blocks a clean PASS |
|---|---|---|---|
| 488 | cited + inventory spec list | **FAIL**: 0 PASS of 35 run; 103 system specs refused statically | 10 GiB cap (21 OOM), 14 FAIL: `invalid operands for <`/`<=` class (12) and missing `# @cover` (2 run; 103 system specs refused statically), smux lane timeout |
| 489 | SSH loopback round trip | **BLOCKED** (not attempted) | needs a compiled `simple-orchestrator` peer; the 2026-12-01 P4 peer build was killed at 25.1 GB RSS with 192/991 modules done (`orch-p4-evidence-20261201/peer_build.log`), over the 10/18 GiB rule |
| 487 | Caret SSH inspect request natively + round trip | **BLOCKED**: spec OOM at 10 and 18 GiB (18.87 GB); round trip blocked as 489 | memory; compiled peer |
| 485 | V6 attach/invoke/detach in the guest | **NOT RUN** | see "485/486" below |
| 486 | signed installer fixture in the guest | **NOT RUN** | see "485/486" below |

### 488 — cited group (runner, 1735 s wall)

Command: the runner with `--only cited --no-ssh --no-guest` plus the deltas.
Runner verdict: `FAIL — 9 verdict(s): pass=0 fail=4 blocked=0 not_run=5`.
"OOM" below is `TERMINATED: Memory limit exceeded`, rc 5, which the runner
labels `NOT_RUN` (finding F4). The 18 GiB retry was run once per OOM spec
(available >= 40 GiB each time) as a direct `test --max-mem=18`.

| spec | runner class | 10 GiB peak / wall | 18 GiB retry | first error |
|---|---|---|---|---|
| `test/03_system/app/orchestrator/feature/host_linux_provision_startup_v3_spec.spl` | NOT_RUN (OOM) | 10.50 GB / 165 s | OOM, 18.88 GB / 281 s | memory |
| `test/03_system/app/orchestrator/feature/linux_agent_attachment_v6_spec.spl` | NOT_RUN (OOM) | 10.50 GB / 178 s | OOM, 18.88 GB / 816 s | memory |
| `test/03_system/tools/linux_service_native_identity_v3_spec.spl` | NOT_RUN (OOM) | 10.48 GB / 334 s | **FAIL** rc 1, 12.26 GB / 369 s | `unresolved method call: is_err (receiver kind result)` at `linux_service_native_identity_v3_spec.spl:90:8` (direct `run`, 11.80 GB / 310 s) |
| `test/03_system/app/orchestrator/feature/enrolled_host_signed_fixture_spec.spl` | NOT_RUN (OOM) | 10.49 GB / 241 s | OOM, 18.88 GB / 972 s | memory |
| `test/01_unit/os/apps/smux/runtime_host_pane_target_release_v6_spec.spl` | NOT_RUN (OOM) | 10.48 GB / 314 s | **TIMEOUT** rc 124 (`aggregate-lane-timeout budget_ms=900415`), 981 s | lane budget |
| `test/03_system/app/orchestrator/feature/simple_container_api_v2_spec.spl` | FAIL rc 2 | 3.91 GB / 78 s | — | `COVER ADMISSION FAILED ... (missing header # @cover; test not executed)` |
| `test/03_system/app/orchestrator/feature/oci_execution_options_effects_spec.spl` | FAIL rc 2 | 3.91 GB / 81 s | — | same, missing `# @cover` |
| `test/01_unit/app/orchestrator/host_identity_v1_spec.spl` | FAIL rc 1 | 4.55 GB / 165 s | — | `Interpret error in test.01_unit.app.orchestrator.host_identity_v1_spec: invalid operands for <=` (direct `run`, 4.54 GB / 99 s) |
| `test/01_unit/app/orchestrator/server_ssh_v1_spec.spl` | FAIL rc 1 | 3.91 GB / 145 s | — | `Interpret error in test.01_unit.app.orchestrator.server_ssh_v1_spec: invalid operands for <` (direct `run`, 3.53 GB / 65 s) |

The seed reference on the same tree: `bin/local/simple` (seed `ea197a54…`)
passes `host_identity_v1_spec` with 27/27 examples, so the spec itself is green.

### 488 — inventory group

`test/01_unit` inventory (26 specs, runner with `--list` of those lines, 4264 s
wall): `FAIL — 26 verdict(s)`, **0 PASS, 10 FAIL, 16 NOT_RUN (all OOM at 10 GiB)**.
No 18 GiB retries for the inventory (time; the cited retries show 18 GiB does
not rescue the large closures on this binary).

| spec (`test/01_unit/app/`) | class | peak / wall |
|---|---|---|
| `orchestrator/agent_run_plan_v1_spec.spl` | OOM | 10.50 GB / 153 s |
| `orchestrator/caret_session_protocol_v1_spec.spl` | OOM | 10.50 GB / 147 s |
| `orchestrator/container_plan_prepare_v1_spec.spl` | OOM | 10.51 GB / 218 s |
| `orchestrator/controller_agent_pane_author_v4_spec.spl` | OOM | 10.50 GB / 161 s |
| `orchestrator/controller_authority_host_action_v1_spec.spl` | OOM | 10.50 GB / 163 s |
| `orchestrator/controller_authority_issue_v1_spec.spl` | OOM | 10.50 GB / 167 s |
| `orchestrator/controller_gateway_v1_spec.spl` | OOM | 10.50 GB / 170 s |
| `orchestrator/host_action_command_v1_spec.spl` | OOM | 10.50 GB / 196 s |
| `orchestrator/host_identity_encode_wipe_v1_spec.spl` | FAIL rc 1 | 3.90 GB / 171 s |
| `orchestrator/host_identity_entropy_bytes_v1_spec.spl` | FAIL rc 1 | 4.50 GB / 180 s |
| `orchestrator/host_identity_exchange_v1_spec.spl` | OOM | 10.50 GB / 161 s |
| `orchestrator/host_identity_private_wipe_v1_spec.spl` | FAIL rc 1 | 4.52 GB / 161 s |
| `orchestrator/host_identity_profile_template_v2_spec.spl` | FAIL rc 1 | 5.97 GB / 170 s |
| `orchestrator/host_identity_profile_v1_spec.spl` | FAIL rc 1 | 4.64 GB / 171 s |
| `orchestrator/host_identity_sign_completion_v3_spec.spl` | FAIL rc 1 | 3.90 GB / 143 s |
| `orchestrator/host_identity_sign_v1_spec.spl` | FAIL rc 1 | 3.90 GB / 142 s |
| `orchestrator/host_identity_store_text_v1_spec.spl` | FAIL rc 1 | 3.90 GB / 139 s |
| `orchestrator/remote_build_port_install_v3_spec.spl` | OOM | 10.50 GB / 161 s |
| `orchestrator/remote_build_port_reset_failure_v3_spec.spl` | FAIL rc 1 | 4.11 GB / 154 s |
| `orchestrator/remote_run_author_v1_spec.spl` | OOM | 10.49 GB / 162 s |
| `orchestrator/remote_run_drive_v1_spec.spl` | OOM | 10.49 GB / 158 s |
| `orchestrator/remote_run_frames_v1_spec.spl` | OOM | 10.50 GB / 159 s |
| `orchestrator/remote_run_plan_v1_spec.spl` | OOM | 10.50 GB / 159 s |
| `orchestrator/remote_run_settle_v1_spec.spl` | OOM | 10.50 GB / 162 s |
| `orchestrator/wa_src_lane6_profile_reexport_spec.spl` | FAIL rc 1 | 4.62 GB / 165 s |
| `verify/fv2_wave6_orchestrator_spec.spl` | OOM | 10.50 GB / 148 s |

The runner log of an rc 1 FAIL only says `Process exited with code 1`; the two
cited FAILs that were rerun with `run` both stopped on a comparison with a nil
operand, so the 10 inventory FAILs are probably the same defect (not proven
per spec).

`test/03_system` inventory (99 specs): **NOT ATTEMPTED (time).** A static
`grep -L '@cover'` shows 103 of the 108 listed `test/03_system` specs (cited +
inventory) have no `# @cover` header; on this runner each is refused with rc 2
before executing (proven on the two cited ones). The 5 with `@cover` are the
4 cited OOM specs above and `caret_configured_ssh_gateway_spec` (TODO 487).

### 489 / 487

- 489 was not started: the runner's ssh phase first builds the peer with
  `native-build src/app/orchestrator/main.spl`, which on P4 needs more than
  the 18 GiB this host allows (see table). Running it through the runner with
  `ORCH_QUAL_MEM_MAX=0` would also put the peer build in its own uncapped scope.
- 487 (request half): `caret_configured_ssh_gateway_spec.spl` with no peer and
  no gateway fixture, direct `test`: OOM at 10 GiB (10.50 GB / 159 s);
  18 GiB retry OOM (18.87 GB / 684 s). The round-trip half is blocked as 489.

### 485 / 486 (guest rows) — not run

`check-linux-orchestrator-host-qemu.shs --run-specs` caps the guest at
`QEMU_MEM=8G` (hard cap 8G). The consumer specs need more than that on this
binary: `linux_agent_attachment_v6_spec` (485) OOMs at 10 and 18 GiB on the
host, and `linux_service_native_identity_v3_spec` (486) needed 12.3 GB to
reach its first error. The installed unit also carries no `SIMPLE_*`
environment (owner decision 2026-11-28), so the MC/DC knob cannot be applied
in the guest. Their result on `final5` is predictable (OOM) and would cost a
guest provision for no new signal.

## Real failures and blockers found (for later)

- **F1 SCV staging reaper kills its own directory (binary, `final5`).**
  Every command fails admission in a fresh tree. Strace: `kill(31006960, 0)`
  for pid 3875870 (8x), then `rmdir` of `.tmp.3875870.*`. Evidence appended to
  `doc/08_tracking/bug/scv_first_chunk_staging_removed_p4_2026-12-01.md`.
  Which value is mis-tagged, and whether `final5` carries 39faf6bdd6a, are
  not established. The clean-P4 tree orders recover before staging.
  Update 2026-12-04: the mis-tagged value is `parse_i64()` + `!`
  (`rt_unwrap_or_self` returns the tagged word). The fix is `f763c570503`,
  which is on `release/1.0.0` and NOT in the clean-P4 tree `fb57212a678`. See
  the bug doc section "Root cause located". `final5` does not carry
  39faf6bdd6a: its reaper has no `getpid` call.
- **F2 MC/DC manifest blows the cap (binary, `final5`; TODO 510).**
  `host_identity_v1_spec`: 10 GiB OOM, 18 GiB OOM (16.8 GB, runner's 16 GB
  per-test limit), 4.5 GB with `SIMPLE_MCDC_INCLUDE=no/such/dir`. Fixed in the
  clean-P4 tree's source.
- **F3 Spec closures larger than 10 GiB even without the manifest.** 21 of 35
  executed specs OOM at 10 GiB with the knob; the 4 cited system specs still
  OOM at 18 GiB except `linux_service_native_identity_v3_spec` (12.3 GB).
  Related: `doc/08_tracking/bug/orchestrator_spec_closure_18gb_2026-12-03.md`.
  On the clean P4 measure the peak first; if it still exceeds 10 GiB this is
  the blocker for TODO 488, not a spec failure.
- **F4 Runner reports a memory kill as `NOT_RUN` (harness).**
  `classify()` in `scripts/check/run-orchestrator-native-qualification.shs`
  returns `NOT_RUN` for `outcome=NOT_RUN` before it looks at rc, and `NOT_RUN`
  does not fail the run. A row whose every spec was OOM-killed would exit 0. A `TERMINATED:` rc 5 should
  count as FAIL (or a distinct `RESOURCE` class). Not changed here.
- **F5 103 of 108 listed `test/03_system` specs have no `# @cover` header**
  and are refused before execution (rc 2, `COVER ADMISSION FAILED`). This
  blocks a clean 488 PASS on any binary until the headers are added or the
  list is narrowed. First seen: `simple_container_api_v2_spec.spl`,
  `oci_execution_options_effects_spec.spl`.
- **F6 `invalid operands for <` / `<=` before the first `describe`**
  (`host_identity_v1_spec`, `server_ssh_v1_spec`; likely all 10 inventory
  `host_identity_*` FAILs). Matches
  `doc/08_tracking/bug/p4_interpreter_orchestrator_rows_runtime_errors_final6_2026-12-01.md`
  (module constant `identity_linux_pid_v1 = getpid()`, `rt_getpid` unbound in
  the P4 interpreter, bound upstream by #13657). Expect it gone on the clean P4.
- **F7 `runtime_host_pane_target_release_v6_spec` hits the runner's 900 s
  aggregate lane budget at 18 GiB** (`reason=aggregate-lane-timeout`).
- **F8 `test_db_lane_main: for loop over a non-iterable value`** on every run
  (side lane; does not change the verdict; already noted in
  `p4_test_runner_rejects_green_spec_no_summary_2026-12-01.md`).
- **F9 P4 interpreter: `unresolved method call: is_err (receiver kind result)`**
  at `test/03_system/tools/linux_service_native_identity_v3_spec.spl:90:8`
  (`service_identity_pair_available_v3().is_err()`), reached at 18 GiB only.
  No exact bug match found; nearest are
  `doc/08_tracking/bug/p3_wa_generic_receiver_2026-10-25.md` and
  `phase2_mir_trait_return_untyped_2026-10-25.md`. Recheck on the clean P4
  before filing.

## Rerun on the clean P4 (TODO 508) — one command per row

From a fresh `release/1.0.0` worktree, with `<P4>` the admitted clean binary,
and available memory checked first. Run WITHOUT the deltas above; add one back
only if the clean run reproduces its symptom, and say so in the row.

```sh
# 488: the plain runner. MemoryMax defaults to 60% of available (min 30G);
# under the 10G host rule pass ORCH_QUAL_MEM_MAX=10G (per-spec scope, no swap cap).
SIMPLE_TIMEOUT_SECONDS=0 ORCH_QUAL_MEM_MAX=10G \
  sh scripts/check/run-orchestrator-native-qualification.shs --no-ssh --no-guest <P4>

# 489 (and the 487 round trip): needs a compiled peer; build it once where the
# memory budget allows, then pass it with --peer so the runner does not rebuild.
SIMPLE_TIMEOUT_SECONDS=0 \
  sh scripts/check/run-orchestrator-native-qualification.shs --only ssh --no-guest \
  --peer <compiled simple-orchestrator> <P4>

# 485 / 486: guest wrapper (QEMU_MEM hard cap 8G)
QEMU_MEM=8G sh scripts/check/check-linux-orchestrator-host-qemu.shs --run-specs <P4>
```

Before trusting a row: grep the logs under `build/orch-native-qual/logs/` for
`TERMINATED:` (F4) and `COVER ADMISSION FAILED` (F5). If the clean P4 still
fails admission with `snapshot-chunk-publish-failed`, apply delta 1 and say so;
for the guest that is `ORCH_SCV_PRESEED=1`.

Scratch evidence for this run (not in git): per-spec logs under
`build/orch-native-qual-diag-{cited,invunit}/logs/` of the worktree
`/home/yoon/dev/simple-orch-qual-20261204`.

## 2026-12-05 rerun on the hand-linked P4 `takeover12` (DIAGNOSTIC)

**DIAGNOSTIC ONLY. No row here is a qualification result.** The binary was
hand-linked with `--unresolved-symbols=ignore-all`. 88 symbols resolve to
address 0: Vulkan/CUDA, `rt_rwlock_*`, `rt_thread_local_{get,set}`, and
`rt_cli_run_tests`. One object, `interpreter_calls`, carries a 3-instruction
presence-bit patch; the source fix is PR #14269. The other 1,939 P4 objects
are unpatched.

| item | value |
|---|---|
| exe | `/home/yoon/dev/p4clean-lane-20261201/build-p4-0353/p4-from-p3b/handlink-takeover12/simple-debug.DIAGNOSTIC` (aarch64, 83,508,352 B, static Simple part) |
| exe sha256 | `2d91ca436993902faf239dad324e44a1cd0957766a77c2b0cce9dcfe4168f414` |
| P4 source | `0353b6db094` (release/1.0.0); has the linear MC/DC manifest; does NOT have `text_accum_release_v1` (16a982f54bb) |
| source tree (cwd) | fresh `release/1.0.0` worktree at `5f73c81b490` |
| env | `SIMPLE_CACHE_SCOPE=p4diag`, `SIMPLE_TIMEOUT_SECONDS=0`; no SCV pre-seed and no `SIMPLE_MCDC_INCLUDE` knob (neither was needed: admission passed and the manifest is linear) |
| cap | every run in ONE `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, started only with `free -g` available >= 30 G, under an outer `timeout` |

**Two memory columns.** `proc` is GNU time's largest single process
(`%M`), which includes the `run` child. `cgroup` is the outer scope's
`memory.peak`. That column does NOT include the test child: `simple test`
starts its `run` child in its own sibling scope (it copies the ancestor's
`MemoryMax=8G` and `swap.max=0`, verified live), so for `test` rows only the
`proc` column is the spec's peak. For `run` rows both columns cover the
process. `oom_kill` was 0 for every run below unless stated.

### The six previously capped rows

On P4 `final5`/`final6` each of these was OOM-killed or errored at 10-18 GiB.
On `takeover12` every one finishes under the 8G cap: largest process 1.6-4.9 GB (pipeline_runner 4.9 GB), none OOM-killed.

| row | spec | verdict | proc / cgroup peak | wall | cause |
|---|---|---|---|---|---|
| pipeline_runner | `test/02_integration/app/ci/pipeline_runner_spec.spl` | **FAIL** 6/8 | 4.89 GB / 1.97 GB | 222 s | (a) `cleanup_container_runtime_state` on a regular-file path reports cleanup success (expected `create failed; runtime-state-cleanup-failed`); (b) native-container job receipt is `BLOCKED`, attempt 0, exit -1, although `probe_container_lane()` on the same binary says `available=true reason=podman present, its rootless user namespace maps subordinate ids`. Host privilege was also checked: `podman run --rm --memory 64m --cpus 0.5 busybox:1.36` inside the same kind of 8G scope printed `mem=67108864 cpu=50000 100000`, rc 0, so cgroup delegation for the limits works and this is not host privilege |
| oci_runtime_v1 | `test/01_unit/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1_spec.spl` | **FAIL** 7 pass, then file error | 1.75 GB / 1.97 GB | 173 s | `run`: `Interpret error ...: invalid operands for + at :0:0` after example 8 (seed 27/27 on 2026-12-03, per the TODO 194 doc; not re-run at 5f73c81b) |
| oci_restart_recover_live | `test/02_integration/lib/container/oci_restart_recover_live_spec.spl` | **FAIL** 0/1 | 1.98 GB / 1.97 GB | 196 s | `run`: `panic: path_absolute: cannot make '/proc/self/exe' absolute: current directory unreadable` — `rt_path_absolute` (`-> text?`) returns nil for an absolute path. Tree skew: the interpreter `rt_path_*` arms landed in 19fe45a9aab, after the binary source 0353b6db094 (seed 4/4 on 2026-12-03) |
| caret_controller_cli_acceptance | `test/03_system/app/orchestrator/feature/caret_controller_cli_acceptance_spec.spl` | **BLOCKED** 6/6 (fixture) | 1.93 GB / 1.99 GB | 200 s | `compiled llm_caret + simple_orchestrator acceptance inputs unset: SIMPLE_CARET_ACCEPTANCE_BINARY, ..._SHA256, SIMPLE_ORCHESTRATOR_ACCEPTANCE_BINARY, ..._SHA256, ..._ARTIFACT_ROOT`. The final6 `field access on non-struct value` is gone |
| caret native loopback | `test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl` | **BLOCKED** 1/1 (fixture) | 1.60 GB / 2.07 GB | 443 s | `supervised native orchestrator, same-host server SDN and isolated controller required`. Was an 18.5 GB OOM |
| host_identity_v1 | `test/01_unit/app/orchestrator/host_identity_v1_spec.spl` | **FAIL** 0/1 | 2.10 GB / — (`run`: 1.63 GB / 1.64 GB) | 285 s (`run` 89 s) | `unwrap of Err at :27:29`; the Err is `host-identity-public-encoding`, because `base64_encode_bytes` returns nil: `rt_bytes_to_text` returns nil on this binary for every input (see N1) |

None of the failures is a crash at address 0 (no LINK GAP). All are
interpreter-level nil results or wrong results.

### TODO 510 — memory

Command: `simple test <tiny_spec>` (2 examples, the lane's
`evidence/tiny_spec.spl`) from the git worktree. The row's check names
`MemoryMax=24G --max-mem=22`; this run used the 8G no-swap scope (deviation,
stricter).

| binary | test child | tree | verdict |
|---|---|---|---|
| P4 final5/final6 (2026-12-01) | 11.05 GB, then 3.29 GB after the manifest fix | 6.37 GB (test-db side lane 6.3 GB) | 2/2 |
| `takeover12` (this run) | **0.97 GB** (runner `peak_rss=968144KiB`) | outer scope 2.05 GB (excludes the child, which runs in a sibling scope) plus child 0.97 GB: upper bound **about 3.0 GB** | 2/2, `outcome=OK`, 124 s |

The six capped rows that needed ~18 GB now finish under 8G (largest process
1.6-4.9 GB), but other orchestrator specs reach 5.7-7.6 GB (cited and inventory
tables below), and the specs that hit the lane timeout did not report their
child peak. The "near 3 GB" acceptance for tiny_spec is met on this binary
(upper bound about 3.0 GB). The row stays
open: the binary is diagnostic, and the `text_accum_release_v1` class fix is
not in its source, so that fix's native RSS is still unmeasured.

### TODO 194 — fsync floor

The collector (`oci_scripted_churn_collector_spec.spl` via `run`, N=300)
stops before its first attempt on this binary in all three modes, with
`invalid operands for + at :0:0` (the same class as oci_runtime_v1):

| mode | verdict | proc / cgroup peak | wall |
|---|---|---|---|
| persisted journal | **FAIL** (no attempt) | 1.65 GB / 1.66 GB | 87 s |
| persisted + `strace -f -T -e fsync,...` | **FAIL** (no attempt) | 1.65 GB / 1.67 GB | 92 s |
| `SIMPLEORCH_CHURN_JOURNAL=memory` | **FAIL** (no attempt) | 1.65 GB / 1.66 GB | 83 s |

The strace run caught two `fsync` calls (both on fd 4 of the main process; the file behind fd 4 was not identified, and they happen before any churn attempt) before the error: 3.48 ms and
3.62 ms, inside the 3.6-5.4 ms band the row records. Binary-independent host floor, measured in the same session (load
average 2.4-3.0): `dd bs=4k count=500 oflag=dsync` into a fresh `/tmp` dir on the
same ext4 root, 3 runs: 1.97 s, 2.11 s, 2.13 s, that is **3.9-4.3 ms per synchronous 4 KiB write**.
This confirms the row: at 4 fsyncs per create, the durable journal alone costs about 16 ms, over
the 5 ms p95 budget on this host.
No host capability is missing (the journal is a user temp dir on ext4). The
re-measure is blocked by the binary.

### TODOs 485-489 — `run-orchestrator-native-qualification.shs` (post-#14200 classes)

The runner ran inside the one 8G scope with `ORCH_QUAL_MEM_MAX=0`. The test
runner copies the ancestor `MemoryMax=8G` / `swap.max=0` into its own child
scope (verified live on the cited child), so every spec child was capped at
8G with no swap. The runner's `peak_rss_kb` is the largest process GNU time
saw.

**488 cited** (`--only cited --no-ssh --no-guest`, 6213 s): runner verdict
`FAIL — 9 verdict(s): pass=0 fail=9 blocked=0 not_run=0 oom=0`.

| spec | class | peak_rss_kb | wall | note |
|---|---|---|---|---|
| `host_linux_provision_startup_v3_spec` | CRASH rc 124 | 1,521,892 (test parent; the `run` child was seen live at 7.1 GB) | 973 s | `aggregate-lane-timeout budget_ms=900274` |
| `linux_agent_attachment_v6_spec` | CRASH rc 124 | 1,518,032 | 972 s | same lane timeout |
| `linux_service_native_identity_v3_spec` | FAIL rc 1 | 5,663,308 | 474 s | child error not captured by the runner log |
| `enrolled_host_signed_fixture_spec` | CRASH rc 124 | 1,520,232 | 973 s | same lane timeout |
| `smux/runtime_host_pane_target_release_v6_spec` | CRASH rc 124 | 1,520,468 | 971 s | same lane timeout |
| `simple_container_api_v2_spec` | FAIL rc 1 | 6,556,948 | 717 s | now executes (no `COVER ADMISSION FAILED`; F5 gone for this spec) |
| `oci_execution_options_effects_spec` | FAIL rc 1 | 7,577,080 | 740 s | now executes (F5 gone) |
| `host_identity_v1_spec` | FAIL rc 1 | 1,692,404 | 195 s | N1 (`unwrap of Err`, `host-identity-public-encoding`) |
| `server_ssh_v1_spec` | FAIL rc 1 | 1,539,372 | 175 s | child error not captured |

`CRASH` here is the runner's class for rc 124 (timeout), not a signal. For a
timed-out spec the reported `peak_rss_kb` (~1.52 GB) is the test PARENT only:
the `run` child's peak is lost (one was seen live at 7.1 GB and still growing),
so a timeout may hide an approach to the 8G cap (N7). No
spec was OOM-killed (on final5, 21 of 35 were). No crash at address 0.

**488 inventory (census, NOT complete): 6 of 127 run** (unit lines first, one
runner call per spec, 90 min cut-off; `inv/cutoff.txt` = `CUTOFF at index 6`).
One failing cited spec already makes 488 FAIL, so this is a census only.

| spec (`test/01_unit/app/orchestrator/`) | class | peak_rss_kb | wall |
|---|---|---|---|
| `agent_run_plan_v1_spec` | CRASH rc 124 (lane timeout) | 1,519,236 | 997 s |
| `caret_session_protocol_v1_spec` | CRASH rc 124 | 1,517,668 | 996 s |
| `container_plan_prepare_v1_spec` | FAIL rc 1 | 6,625,184 | 701 s |
| `controller_agent_pane_author_v4_spec` | CRASH rc 124 | 1,517,520 | 996 s |
| `controller_authority_host_action_v1_spec` | CRASH rc 124 | 1,519,704 | 992 s |
| `controller_authority_issue_v1_spec` | CRASH rc 124 | 1,524,128 | 993 s |

All 6 OOM-killed at 10 GiB on final5. On takeover12 none is OOM-killed
(the CRASH rows' `peak_rss_kb` is the test parent only, see N7), but
the interpreter is too slow for the runner's 900 s aggregate lane budget
(N6 below). 121 specs were not run.

**489 SSH loopback** — **FAIL_OOM (peer build).** The peer build, the
runner's own command (`SIMPLE_BOOTSTRAP=1 native-build
src/app/orchestrator/main.spl --threads 4`), ran in a named 8G/no-swap
scope. After source closure (1006 files) it reached the cap
(`memory.peak` = 8,589,934,592) and was killed at 130 s, rc 143. There is no
compiled peer, so the ssh round trip was NOT RUN.

**487 Caret SSH inspect request** — request half: **FAIL (timeout).**
`caret_configured_ssh_gateway_spec` run directly hit
`aggregate-lane-timeout budget_ms=900302` (rc 124, 978 s; 1.52 GB is the test parent, the child peak was not captured).
It was not OOM-killed at 8G (final5: OOM at 18.87 GB). The round-trip half is blocked as 489.

**485 / 486 guest** (`check-linux-orchestrator-host-qemu.shs --run-specs`,
`QEMU_MEM=6G` so QEMU fits inside the 8G scope, `ORCH_SPEC_TIMEOUT=900`,
reusing the provisioned overlay; 3256 s, scope peak 8.34 GB, `oom_kill=0`):
`SUMMARY pass=0 fail=6 blocked=0 error=1`. **FAIL.** The signed-fixture
generator (the P4 binary in the guest) was `Killed` (in-guest OOM at 6G), so
it never printed `FIXTURE DONE`. Without fixtures, every consumer spec
failed: `enrolled_host_signed_fixture`, `podman_shared_api_live`,
`linux_agent_attachment_v6` (485), `caret_configured_ssh_gateway`, and
`linux_service_native_identity_v3` (486) are FAIL;
`host_linux_provision_startup_v3` is ERROR (no verdict line, rc 1). No host
privilege was refused: KVM, podman and the guest all worked.

### New findings (not fixed here)

- **N1 `rt_bytes_to_text` returns nil on `takeover12` for every input.**
  Repro (from a release/1.0.0 checkout):

  ```
  extern fn rt_bytes_to_text(data: [u8]) -> text
  extern fn rt_text_to_bytes(s: text) -> [u8]
  val b = rt_text_to_bytes("hi")          # len 2, correct
  print((rt_bytes_to_text(b) == nil).to_text())   # true on takeover12; false on the Rust seed
                                                   # (bin/local/simple, same tree 5f73c81b, measured this run)
  ```

  The arm exists in the binary source 0353b6db094 (`interpreter_bytes_to_text_abi`; there it walks `Value.Array` items, returns `Value.Nil` on a non-`Value.Int` element, then matches `bytes_to_text_checked`). 80f2e139347 later rewrote it with `_interp_abi_bytes(..) ?? return`, which the binary does not have. The symbol is defined in the binary (`T rt_bytes_to_text`), so this
  is not a link gap. Not root-caused: the candidates are an element-kind mismatch and a native miscompile of the `Result` match (the #14269 family). Not explained by tree skew. Effect: every `base64_encode_bytes` returns nil, so the
  host_identity family fails.
- **N2 `rt_path_absolute("/proc/self/exe")` returns nil** (`-> text?`
  extern), so `path_absolute` panics "current directory unreadable". Breaks
  `oci_restart_recover_live`. **Tree skew, not a new bug:** the interpreter
  `rt_path_*` arms were added by 19fe45a9aab, after the binary source
  0353b6db094. Expect it gone on a P4 rebuilt from current source.
- **N3 `invalid operands for + at :0:0`** (no source position) stops
  `oci_runtime_v1_spec` after example 8 and the churn collector before its
  first attempt. Most likely a nil text from N1/N2-class externs reaching a
  `+`; not isolated.
- **N4 pipeline_runner native-container job `BLOCKED`** while the lane
  probe on the same binary says available. The receipt reason is not
  captured by the runner output; not isolated.
- **N5 `cleanup_container_runtime_state` on a regular-file path reports
  success** (pipeline_runner example 2): the retained-path branch is not
  taken. Not isolated.

- **N6 900 s aggregate lane timeout is now the dominant class.** 9 of the
  15 runner-driven specs (4 cited, 5 inventory) plus the 487 spec stop at
  `aggregate-lane-timeout budget_ms=~900300` with no OOM. One child was seen
  live at 7.1 GB and still CPU-bound at 13 min. Seed wall times for these specs were not
  measured in this run. This is the interpreter-throughput side of the P4
  binary, not a spec failure. Compare with the seed per spec before raising
  the budget.

- **N7 (harness) the runner's `peak_rss_kb` under-reports on a lane
  timeout.** It reports ~1.52 GB, the `simple test` parent, while the `run`
  child (in its own sibling scope) was seen live at 7.1 GB; on rc 124 the
  child's rusage never reaches GNU time. #14200 added `peak_rss_kb` to make
  memory verdicts trustworthy, so on a timeout the field should say
  `unknown` or read the child scope's `memory.peak`.

N3-N5 may also be tree skew: four interpreter-ABI commits landed between the
binary source 0353b6db094 and 5f73c81b490 (0672fac55db, 499091aad37,
80f2e139347, 19fe45a9aab, which also adds StructLit defaults and `text*int`).
Recheck them on a P4 rebuilt from current source before filing a bug. Only N1
is confirmed as P4-only at the same tree by a seed control.

Logs (not in git): `/home/yoon/dev/p4diag-rows-logs-20261205/` (`*.res`
per run, `*.log`, `*.cg`, runner out-dirs `orchqual_*`).
