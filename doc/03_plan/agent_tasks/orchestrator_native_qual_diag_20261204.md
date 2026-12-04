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
