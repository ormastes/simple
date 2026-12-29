# BuildRunner Local Scheduler Specification

> The BuildRunner local scheduler coordinates one shared CPU and RAM budget per user and enforceable resource domain across concurrent builds, worktrees, and early-bootstrap P1/P2 steps. CPU-bound work saturates available effective cores, RAM-bound work runs at the highest safe useful concurrency using remaining growth accounting, and aged memory-heavy actions receive Slurm-style reserved drain windows with duration-verified backfill.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# BuildRunner Local Scheduler Specification

The BuildRunner local scheduler coordinates one shared CPU and RAM budget per user and enforceable resource domain across concurrent builds, worktrees, and early-bootstrap P1/P2 steps. CPU-bound work saturates available effective cores, RAM-bound work runs at the highest safe useful concurrency using remaining growth accounting, and aged memory-heavy actions receive Slurm-style reserved drain windows with duration-verified backfill.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/buildrunner_local_scheduler.md |
| Plan | doc/03_plan/compiler/build_system/buildrunner_local_scheduler_and_memory_pressure_plan_2026-12-29.md |
| Design | doc/05_design/buildrunner_local_scheduler.md |
| Research | doc/01_research/local/buildrunner_local_scheduler.md |
| Source | `test/03_system/app/buildrunner/feature/buildrunner_local_scheduler_spec.spl` |
| Updated | 2026-12-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The BuildRunner local scheduler coordinates one shared CPU and RAM budget per
user and enforceable resource domain across concurrent builds, worktrees, and
early-bootstrap P1/P2 steps. CPU-bound work saturates available effective cores,
RAM-bound work runs at the highest safe useful concurrency using remaining
growth accounting, and aged memory-heavy actions receive Slurm-style reserved
drain windows with duration-verified backfill.

## Examples

```simple
var st = local_scheduler_new_v1(scheduler_config_default_v1(), 1, "user|cgroup|v2")
val sub = scheduler_submit_action_v1(st, action, now_ms)
expect(sub.1.outcome).to_equal("granted")
```

- Use `buildrunner scheduler-daemon --dir <path>` to start the singleton daemon.
- Use `buildrunner run --local-scheduler-dir <path>` to opt an invocation into
  shared local scheduling without changing default direct-dispatch runs.
- Use `buildrunner scheduler-grant` and `buildrunner scheduler-release` from
  early-bootstrap P1/P2 shell wrappers before native BuildRunner is available.

## Recovery and troubleshooting

- If `scheduler-grant` returns `unknown_capacity_wait`, verify `/proc/meminfo`
  and cgroup readability and confirm the daemon probe is fresh.
- If a task returns `structurally_impossible`, inspect `reason` and
  `lower_memory_hint`; reduce worker concurrency or switch to a lower-memory
  route rather than overriding the hard memory cap.
- If the daemon restarts after a crash, `leases.sdn` retains grants whose
  client PID is still alive, reclaims dead-PID orphans, and bumps
  `daemon_generation` so stale receipts cannot release newer allocations.

## Security and Isolation Guarantees

- Each action's output root lock excludes conflicting cross-session writers.
- Cancelling one session never cancels or releases another session's grants.
- Single-victim emergency eviction selects only replayable top-level grants
  and waits for full reap confirmation before issuing another eviction.
- No direct `rt_env_get` or `rt_process_*` calls bypass the runtime facades.

## Scenarios

### BuildRunner local scheduler system flows

#### coordinates multiple competing builds on one shared CPU and RAM budget

- Register two independent build worktrees against the shared daemon
- Worktree 1 saturates 8 CPU / 12 GiB; Worktree 2 receives the remaining 8 CPU / 8 GiB
   - Expected: r1.response.get_field("outcome") equals `ADMIT_GRANTED`
   - Expected: r1.response.get_field("cpu_slots") equals `8`
   - Expected: r2.response.get_field("outcome") equals `ADMIT_GRANTED`
   - Expected: scheduler_active_cpu_slots_v1(ds.core.active_grants) equals `16`
- A third allocating job waits cleanly instead of overflowing memory
   - Expected: r3.response.get_field("outcome") equals `ADMIT_QUEUED`
- Daemon persists leases.sdn and reports diagnostics via status query
   - Expected: st.response.get_field("active_grant_count") equals `2`
   - Expected: st.response.get_field("queued_action_count") equals `1`
   - Expected: file_exists(local_scheduler_journal_path_v1(tmp_dir)) is true
- Completing worktree 1 releases capacity and launches the queued compile
   - Expected: rd.response.get_field("ok") equals `true`


<details>
<summary>Executable SSpec</summary>

Runnable source: 76 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tmp_dir = secure_temp_dir_raw("/tmp", "bls-sys-multi-")
var ds = local_scheduler_daemon_state_new_v1(tmp_dir, scheduler_config_default_v1(), "user|sys|v2", false, 1000)
ds.core = scheduler_update_capacity_v1(ds.core, _sys_cap(16, 40, 28, 8, 9999999999999), 1000).0

step("Register two independent build worktrees against the shared daemon")
var reg1 = daemon_request_new(SCHED_REQ_REGISTER_SESSION)
reg1.set_field("protocol_version", SCHED_PROTOCOL_VERSION_V1)
reg1.set_field("session_id", "worktree-1")
reg1.set_field("client_pid", "{getpid()}")
ds = local_scheduler_handle_request_v1(ds, reg1).owner

var reg2 = daemon_request_new(SCHED_REQ_REGISTER_SESSION)
reg2.set_field("protocol_version", SCHED_PROTOCOL_VERSION_V1)
reg2.set_field("session_id", "worktree-2")
reg2.set_field("client_pid", "{getpid()}")
ds = local_scheduler_handle_request_v1(ds, reg2).owner

step("Worktree 1 saturates 8 CPU / 12 GiB; Worktree 2 receives the remaining 8 CPU / 8 GiB")
var s1 = daemon_request_new(SCHED_REQ_SUBMIT_ACTION)
s1.set_field("session_id", "worktree-1")
s1.set_field("action_id", "p1-seed")
s1.set_field("action_class", ACTION_CLASS_CODEGEN)
s1.set_field("min_cpu_slots", "1")
s1.set_field("max_cpu_slots", "8")
s1.set_field("est_ram_kib", "{12 * GIB}")
s1.set_field("has_estimate", "true")
val r1 = local_scheduler_handle_request_v1(ds, s1)
ds = r1.owner
expect(r1.response.get_field("outcome")).to_equal(ADMIT_GRANTED)
expect(r1.response.get_field("cpu_slots")).to_equal("8")

var s2 = daemon_request_new(SCHED_REQ_SUBMIT_ACTION)
s2.set_field("session_id", "worktree-2")
s2.set_field("action_id", "p2-native")
s2.set_field("action_class", ACTION_CLASS_CODEGEN)
s2.set_field("min_cpu_slots", "1")
s2.set_field("max_cpu_slots", "8")
s2.set_field("est_ram_kib", "{8 * GIB}")
s2.set_field("has_estimate", "true")
val r2 = local_scheduler_handle_request_v1(ds, s2)
ds = r2.owner
expect(r2.response.get_field("outcome")).to_equal(ADMIT_GRANTED)
expect(scheduler_active_cpu_slots_v1(ds.core.active_grants)).to_equal(16)

step("A third allocating job waits cleanly instead of overflowing memory")
var s3 = daemon_request_new(SCHED_REQ_SUBMIT_ACTION)
s3.set_field("session_id", "worktree-2")
s3.set_field("action_id", "extra-compile")
s3.set_field("action_class", ACTION_CLASS_PARSE)
s3.set_field("min_cpu_slots", "1")
s3.set_field("max_cpu_slots", "1")
s3.set_field("est_ram_kib", "{2 * GIB}")
s3.set_field("has_estimate", "true")
val r3 = local_scheduler_handle_request_v1(ds, s3)
ds = r3.owner
expect(r3.response.get_field("outcome")).to_equal(ADMIT_QUEUED)

step("Daemon persists leases.sdn and reports diagnostics via status query")
val st = local_scheduler_handle_request_v1(ds, daemon_request_new(SCHED_REQ_QUERY_STATUS))
ds = st.owner
expect(st.response.get_field("active_grant_count")).to_equal("2")
expect(st.response.get_field("queued_action_count")).to_equal("1")
expect(file_exists(local_scheduler_journal_path_v1(tmp_dir))).to_equal(true)

step("Completing worktree 1 releases capacity and launches the queued compile")
var done1 = daemon_request_new(SCHED_REQ_COMPLETE_ACTION)
done1.set_field("daemon_generation", r1.response.get_field("daemon_generation"))
done1.set_field("grant_id", r1.response.get_field("grant_id"))
done1.set_field("exit_code", "0")
done1.set_field("termination_cause", "exited")
done1.set_field("peak_ram_kib", "{10 * GIB}")
done1.set_field("duration_ms", "3000")
val rd = local_scheduler_handle_request_v1(ds, done1)
ds = rd.owner
expect(rd.response.get_field("ok")).to_equal("true")
val _ = dir_remove_all(tmp_dir)
```

</details>

#### prevents memory overflow through pressure states, recovery window, and nested P2 grants

- Probe-absent state blocks allocation fail-closed
   - Expected: wait_unk.1.outcome equals `ADMIT_UNKNOWN_CAPACITY_WAIT`
- Admit coarse P2 reservation and subdivide a nested child without double-counting RAM
   - Expected: coarse.1.outcome equals `ADMIT_GRANTED`
   - Expected: nested.1.outcome equals `ADMIT_GRANTED`
   - Expected: scheduler_remaining_growth_kib_v1(st.active_grants) equals `g_before`
- Verify pressure transitions through Constrained -> Drain -> Emergency -> Recovery -> Normal
   - Expected: p1.1.new_state equals `PRESSURE_CONSTRAINED`
   - Expected: scheduler_probe_cadence_ms_v1(p1.1.new_state) equals `250`
   - Expected: p2.1.new_state equals `PRESSURE_DRAIN`
   - Expected: p3.1.new_state equals `PRESSURE_EMERGENCY`
   - Expected: p3.1.evict_grant_id equals `coarse.1.grant_id`
   - Expected: p4.1.new_state equals `PRESSURE_RECOVERY`
   - Expected: p5.1.new_state equals `PRESSURE_NORMAL`
   - Expected: scheduler_probe_cadence_ms_v1(p5.1.new_state) equals `1000`
- Verify missing PSI degrades cleanly to -1 and oversized actions refuse cleanly
   - Expected: scheduler_parse_psi_memory_v1("").0 equals `-1`
   - Expected: ov.1.outcome equals `ADMIT_STRUCTURALLY_IMPOSSIBLE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 77 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var cfg = scheduler_config_default_v1()
cfg.recovery_stable_ms = 2000
var st = local_scheduler_new_v1(cfg, 1, "user|sys|v2")
st = scheduler_register_session_v1(st, SchedulerSessionV1(
    session_id: "p2-chain", client_pid: getpid(), worktree_root: "/p2",
    output_root: "/out-p2", producer_id: "seed", weight_x100: 100,
    threads_cap: 0, registered_at_ms: 1000, closed: false), 1000)

step("Probe-absent state blocks allocation fail-closed")
val wait_unk = scheduler_submit_action_v1(st, SchedulerActionSpecV1(
    action_id: "cold", session_id: "p2-chain", idempotency_key: "cold",
    action_class: ACTION_CLASS_BOOTSTRAP_COARSE, min_cpu_slots: 1, max_cpu_slots: 4,
    est_ram_kib: 8 * GIB, expected_duration_ms: 60000, has_duration_evidence: true,
    link_slots: 0, priority: 5, output_lock_key: "", parent_grant_id: "",
    replayable: true, has_estimate: true, producer_id: "seed", backend: "llvm",
    target: "host", profile: "rel", size_bucket: "lg", lower_memory_hint: "use --jobs=1",
    submitted_at_ms: 1000), 1000)
expect(wait_unk.1.outcome).to_equal(ADMIT_UNKNOWN_CAPACITY_WAIT)

step("Admit coarse P2 reservation and subdivide a nested child without double-counting RAM")
st = scheduler_update_capacity_v1(st, _sys_cap(8, 28, 24, 4, 1000), 1000).0
val coarse = scheduler_submit_action_v1(st, SchedulerActionSpecV1(
    action_id: "p2-outer", session_id: "p2-chain", idempotency_key: "p2-outer",
    action_class: ACTION_CLASS_BOOTSTRAP_COARSE, min_cpu_slots: 4, max_cpu_slots: 4,
    est_ram_kib: 8 * GIB, expected_duration_ms: 60000, has_duration_evidence: true,
    link_slots: 0, priority: 5, output_lock_key: "", parent_grant_id: "",
    replayable: true, has_estimate: true, producer_id: "seed", backend: "llvm",
    target: "host", profile: "rel", size_bucket: "lg", lower_memory_hint: "use --jobs=1",
    submitted_at_ms: 1000), 1000)
st = coarse.0
expect(coarse.1.outcome).to_equal(ADMIT_GRANTED)
val g_before = scheduler_remaining_growth_kib_v1(st.active_grants)
val nested = scheduler_submit_action_v1(st, SchedulerActionSpecV1(
    action_id: "p2-inner", session_id: "p2-chain", idempotency_key: "p2-inner",
    action_class: ACTION_CLASS_PARSE, min_cpu_slots: 2, max_cpu_slots: 2,
    est_ram_kib: 2 * GIB, expected_duration_ms: 5000, has_duration_evidence: true,
    link_slots: 0, priority: 1, output_lock_key: "", parent_grant_id: coarse.1.grant_id,
    replayable: true, has_estimate: true, producer_id: "seed", backend: "llvm",
    target: "host", profile: "rel", size_bucket: "sm", lower_memory_hint: "",
    submitted_at_ms: 1100), 1100)
st = nested.0
expect(nested.1.outcome).to_equal(ADMIT_GRANTED)
expect(scheduler_remaining_growth_kib_v1(st.active_grants)).to_equal(g_before)

step("Verify pressure transitions through Constrained -> Drain -> Emergency -> Recovery -> Normal")
val p1 = scheduler_update_capacity_v1(st, _sys_cap(8, 28, 16, 4, 1250), 1250)
st = p1.0
expect(p1.1.new_state).to_equal(PRESSURE_CONSTRAINED)
expect(scheduler_probe_cadence_ms_v1(p1.1.new_state)).to_equal(250)
val p2 = scheduler_update_capacity_v1(st, _sys_cap(8, 28, 14, 4, 1500), 1500)
st = p2.0
expect(p2.1.new_state).to_equal(PRESSURE_DRAIN)
var em = _sys_cap(8, 28, 12, 4, 1750)
em.cgroup_oom_events = 1
val p3 = scheduler_update_capacity_v1(st, em, 1750)
st = p3.0
expect(p3.1.new_state).to_equal(PRESSURE_EMERGENCY)
expect(p3.1.evict_grant_id).to_equal(coarse.1.grant_id)
val p4 = scheduler_update_capacity_v1(st, _sys_cap(8, 28, 26, 4, 2500), 2500)
st = p4.0
expect(p4.1.new_state).to_equal(PRESSURE_RECOVERY)
val p5 = scheduler_update_capacity_v1(st, _sys_cap(8, 28, 26, 4, 4600), 4600)
st = p5.0
expect(p5.1.new_state).to_equal(PRESSURE_NORMAL)
expect(scheduler_probe_cadence_ms_v1(p5.1.new_state)).to_equal(1000)

step("Verify missing PSI degrades cleanly to -1 and oversized actions refuse cleanly")
expect(scheduler_parse_psi_memory_v1("").0).to_equal(-1)
val ov = scheduler_submit_action_v1(st, SchedulerActionSpecV1(
    action_id: "too-big", session_id: "p2-chain", idempotency_key: "too-big",
    action_class: ACTION_CLASS_LINK_LTO, min_cpu_slots: 1, max_cpu_slots: 2,
    est_ram_kib: 40 * GIB, expected_duration_ms: 20000, has_duration_evidence: true,
    link_slots: 1, priority: 1, output_lock_key: "", parent_grant_id: "",
    replayable: true, has_estimate: true, producer_id: "seed", backend: "llvm",
    target: "host", profile: "rel", size_bucket: "xl", lower_memory_hint: "use --jobs=1",
    submitted_at_ms: 4700), 4700)
expect(ov.1.outcome).to_equal(ADMIT_STRUCTURALLY_IMPOSSIBLE)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/buildrunner_local_scheduler.md`
- **Plan:** `doc/03_plan/compiler/build_system/buildrunner_local_scheduler_and_memory_pressure_plan_2026-12-29.md`
- **Design:** `doc/05_design/buildrunner_local_scheduler.md`
- **Research:** `doc/01_research/local/buildrunner_local_scheduler.md`


</details>
