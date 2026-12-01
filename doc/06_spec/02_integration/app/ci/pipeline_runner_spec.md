# pipeline_runner_spec

> This is the CI application of the orchestration model. It EXECUTES: each job launches a real host process and the receipt carries that process's real exit code and real stdout. A fresh nonce is minted per run and must appear in the job's output, so a receipt cannot be satisfied by fabricated text (research §13.4).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# pipeline_runner_spec

This is the CI application of the orchestration model. It EXECUTES: each job launches a real host process and the receipt carries that process's real exit code and real stdout. A fresh nonce is minted per run and must appear in the job's output, so a receipt cannot be satisfied by fabricated text (research §13.4).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | doc/01_research/os/container/simple_orchestrator_and_container_2026-09-06.md |
| Source | `test/02_integration/app/ci/pipeline_runner_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This is the CI application of the orchestration model. It EXECUTES: each job
launches a real host process and the receipt carries that process's real exit
code and real stdout. A fresh nonce is minted per run and must appear in the
job's output, so a receipt cannot be satisfied by fabricated text (research
§13.4).

Process jobs run on the `native-process` lane, which is a host process with
only the advertised process controls — NOT a container. A `native-container`
job runs in a real rootless Podman container when the host lane probes
available, and is otherwise refused as BLOCKED with the probe's reason — never
quietly downgraded to a process (research §4.1, ORCH-006). The probe itself is
checked against a direct Podman launch, so a false "unavailable" cannot hide
behind a refusal that looks honest.

## Examples

A nonce round-trip, an upstream failure that stops its dependent while an
independent job still runs, a `native-container` job that runs contained (or
is refused on a host without the lane), and the probe-versus-launch oracle.

## Scenarios

### Simple CI runs a pipeline on this host

#### deletes state after proven pre-execution failure but retains uncertain create state

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val pre_exec = RuntimeOperationV1(status: RUNTIME_STATUS_REJECTED,
    operation: "create", command: runtime_command_empty(),
    state: runtime_state_empty(), exit_code: -1, stdout: "", stderr: "",
    reason: "intent-journal-write-failed")
expect(container_runtime_state_requires_recovery(pre_exec)).to_equal(false)

val uncertain = RuntimeOperationV1(status: RUNTIME_STATUS_REJECTED,
    operation: "create", command: runtime_command_empty(),
    state: runtime_state_empty(), exit_code: 125, stdout: "", stderr: "",
    reason: "native-create-failed")
expect(container_runtime_state_requires_recovery(uncertain)).to_equal(true)
```

</details>

#### cleans temporary container runtime state and reports no stale path

<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val state_dir = match secure_temp_dir("/tmp", "simpleorch-cleanup-spec-"):
    case Ok(path): path
    case Err(_): ""
expect(state_dir.len()).to_be_greater_than(0)
val receipt = JobReceiptV1(job_name: "boxed", attempt: 1,
    runtime_class: "native-container", verdict: VERDICT_FAIL,
    reason: "create failed", exit_code: -1, stdout: "",
    node_boot_id: "boot-1", native_id: "",
    provider_generation: 1, operation_id: "create-1",
    runtime_state_dir: state_dir)
val cleaned = cleanup_container_runtime_state(receipt, state_dir)
expect(cleaned.verdict).to_equal(VERDICT_FAIL)
expect(cleaned.reason).to_equal("create failed")
expect(cleaned.runtime_state_dir).to_equal("")
expect(file_exists(state_dir)).to_equal(false)

val blocking_file = match secure_temp_dir("/tmp", "simpleorch-cleanup-fail-"):
    case Ok(path): path
    case Err(_): ""
expect(file_write(blocking_file + "/regular", "owned")).to_equal(true)
val retained = cleanup_container_runtime_state(receipt,
    blocking_file + "/regular")
expect(retained.verdict).to_equal(VERDICT_FAIL)
expect(retained.reason).to_equal("create failed; runtime-state-cleanup-failed")
expect(retained.runtime_state_dir).to_equal(blocking_file + "/regular")
val final_cleanup = cleanup_container_runtime_state(retained, blocking_file)
expect(final_cleanup.runtime_state_dir).to_equal("")
```

</details>

#### runs every job in order and each receipt carries that run's fresh nonce

- Mint a nonce for this run
- Build three jobs that each echo the nonce with their own name
- Run a pipeline where c waits for a and b
- Confirm the whole run passed and produced three receipts in order
   - Expected: run.verdict equals `VERDICT_PASS`
   - Expected: run.jobs.len() equals `3`
   - Expected: run.jobs[0].job_name equals `a`
   - Expected: run.jobs[1].job_name equals `b`
   - Expected: run.jobs[2].job_name equals `c`
- Confirm each receipt reports a real exit code AND the nonce in real output
   - Expected: r.verdict equals `VERDICT_PASS`
   - Expected: r.exit_code equals `0`
   - Expected: r.runtime_class equals `native-process`
   - Expected: r.attempt equals `1`
- Confirm the receipts are bound to this node's boot instance


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Mint a nonce for this run")
val nonce = "SIMPLEORCH-" + current_time_ms().to_text()

step("Build three jobs that each echo the nonce with their own name")
var t: Dict<text, JobV1> = {}
t["a"] = shell_job("a", "echo " + nonce + "-a")
t["b"] = shell_job("b", "echo " + nonce + "-b")
t["c"] = shell_job("c", "echo " + nonce + "-c")

step("Run a pipeline where c waits for a and b")
val p = pipeline_from(node("a", "a", "", "") + node("b", "b", "", "") +
                      node("c", "c", "a, b", ""))
val run = run_or_empty(p, t, "run-nonce")

step("Confirm the whole run passed and produced three receipts in order")
expect(run.verdict).to_equal(VERDICT_PASS)
expect(run.jobs.len()).to_equal(3)
expect(run.jobs[0].job_name).to_equal("a")
expect(run.jobs[1].job_name).to_equal("b")
expect(run.jobs[2].job_name).to_equal("c")

step("Confirm each receipt reports a real exit code AND the nonce in real output")
for name in ["a", "b", "c"]:
    val r = receipt_for(run, name)
    expect(r.verdict).to_equal(VERDICT_PASS)
    expect(r.exit_code).to_equal(0)
    expect(r.runtime_class).to_equal("native-process")
    expect(r.attempt).to_equal(1)
    expect(r.stdout).to_contain(nonce + "-" + name)

step("Confirm the receipts are bound to this node's boot instance")
expect(receipt_for(run, "a").node_boot_id.len()).to_be_greater_than(0)
```

</details>

#### stops a dependent after its upstream fails while an independent job still runs

- Build a failing job, its dependent, an independent job, and an always-run collector
- Run the pipeline
- Confirm the failing job reports its real non-zero exit code and its output
   - Expected: f.verdict equals `VERDICT_FAIL`
   - Expected: f.exit_code equals `3`
- Confirm the dependent never ran and says which upstream stopped it
   - Expected: d.verdict equals `VERDICT_NOT_RUN`
   - Expected: d.exit_code equals `0`
   - Expected: d.stdout equals ``
- Confirm the independent job still ran and passed
   - Expected: i.verdict equals `VERDICT_PASS`
   - Expected: i.exit_code equals `0`
- Confirm the always-policy collector ran despite the upstream failure
   - Expected: col.verdict equals `VERDICT_PASS`
- Confirm collecting diagnostics did not turn the run green
   - Expected: run.verdict equals `VERDICT_FAIL`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a failing job, its dependent, an independent job, and an always-run collector")
val nonce = "SIMPLEORCH-" + current_time_ms().to_text()
var t: Dict<text, JobV1> = {}
t["fails"] = shell_job("fails", "echo " + nonce + "-fails; exit 3")
t["dependent"] = shell_job("dependent", "echo " + nonce + "-dependent")
t["independent"] = shell_job("independent", "echo " + nonce + "-independent")
t["collector"] = shell_job("collector", "echo " + nonce + "-collector")

step("Run the pipeline")
val p = pipeline_from(node("fails", "fails", "", "") +
                      node("dependent", "dependent", "fails", "") +
                      node("independent", "independent", "", "") +
                      node("collector", "collector", "dependent", "always"))
val run = run_or_empty(p, t, "run-failprop")

step("Confirm the failing job reports its real non-zero exit code and its output")
val f = receipt_for(run, "fails")
expect(f.verdict).to_equal(VERDICT_FAIL)
expect(f.exit_code).to_equal(3)
expect(f.stdout).to_contain(nonce + "-fails")

step("Confirm the dependent never ran and says which upstream stopped it")
val d = receipt_for(run, "dependent")
expect(d.verdict).to_equal(VERDICT_NOT_RUN)
expect(d.exit_code).to_equal(0)
expect(d.stdout).to_equal("")
expect(d.reason).to_contain("fails")

step("Confirm the independent job still ran and passed")
val i = receipt_for(run, "independent")
expect(i.verdict).to_equal(VERDICT_PASS)
expect(i.exit_code).to_equal(0)
expect(i.stdout).to_contain(nonce + "-independent")

step("Confirm the always-policy collector ran despite the upstream failure")
val col = receipt_for(run, "collector")
expect(col.verdict).to_equal(VERDICT_PASS)
expect(col.stdout).to_contain(nonce + "-collector")

step("Confirm collecting diagnostics did not turn the run green")
expect(run.verdict).to_equal(VERDICT_FAIL)
```

</details>

#### runs a native-container job contained when the lane probes available, else refuses it

- Probe the host container lane
- Run a pipeline with one native-container job and one process job
   - Expected: b.runtime_class equals `native-container`
- Available lane: confirm the job ran contained, passed and was destroyed
   - Expected: b.verdict equals `VERDICT_PASS`
   - Expected: b.attempt equals `1`
   - Expected: b.exit_code equals `0`
   - Expected: b.runtime_state_dir equals ``
   - Expected: podman_container_exists_rc(b.native_id) equals `1`
   - Expected: run.verdict equals `VERDICT_PASS`
- Unavailable lane: confirm the job was refused with the probe's reason
   - Expected: b.verdict equals `VERDICT_BLOCKED`
   - Expected: b.attempt equals `0`
   - Expected: b.exit_code equals `0`
   - Expected: b.stdout equals ``
   - Expected: b.reason equals `probe.reason`
   - Expected: run.verdict equals `VERDICT_BLOCKED`
- Confirm the independent process job still ran for real
   - Expected: plain.verdict equals `VERDICT_PASS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Probe the host container lane")
val probe = probe_container_lane()
val image = local_busybox_digest_ref()
if probe.available and image == "":
    pending("BLOCKED: container lane available but " + LOCAL_BUSYBOX +
        " is not in local Podman storage; pre-pull it (this spec never pulls)")
    return

step("Run a pipeline with one native-container job and one process job")
val nonce = "SIMPLEORCH-" + current_time_ms().to_text()
val script = "test -f /run/.containerenv && echo " + nonce +
    "-contained; touch /simpleorch-ro-probe 2>/dev/null || echo " + nonce + "-readonly; " +
    "echo mem=$(cat /sys/fs/cgroup/memory.max) cpu=$(cat /sys/fs/cgroup/cpu.max)"
var t: Dict<text, JobV1> = {}
t["boxed"] = container_script_job("boxed",
    if image != "" then image else "docker.io/library/busybox@sha256:" +
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    script)
t["plain"] = shell_job("plain", "echo " + nonce + "-plain")
val p = pipeline_from(node("boxed", "boxed", "", "") + node("plain", "plain", "", ""))
val run_id = "run-ctr-" + current_time_ms().to_text()
val run = run_or_empty(p, t, run_id)
val b = receipt_for(run, "boxed")
expect(b.runtime_class).to_equal("native-container")

step("Available lane: confirm the job ran contained, passed and was destroyed")
if probe.available:
    expect(b.verdict).to_equal(VERDICT_PASS)
    expect(b.attempt).to_equal(1)
    expect(b.exit_code).to_equal(0)
    expect(b.stdout).to_contain(nonce + "-contained")
    expect(b.stdout).to_contain(nonce + "-readonly")
    # 64Mi and 500m from the Job's limits, read back inside the cgroup.
    expect(b.stdout).to_contain("mem=67108864 cpu=50000 100000")
    expect(b.native_id.len()).to_be_greater_than(0)
    expect(b.runtime_state_dir).to_equal("")
    # Bound to the receipt's own native id: exit 1 is "no such container".
    expect(podman_container_exists_rc(b.native_id)).to_equal(1)
    expect(run.verdict).to_equal(VERDICT_PASS)

step("Unavailable lane: confirm the job was refused with the probe's reason")
if not probe.available:
    expect(b.verdict).to_equal(VERDICT_BLOCKED)
    expect(b.attempt).to_equal(0)
    expect(b.exit_code).to_equal(0)
    expect(b.stdout).to_equal("")
    expect(b.reason.len()).to_be_greater_than(0)
    expect(b.reason).to_equal(probe.reason)
    expect(run.verdict).to_equal(VERDICT_BLOCKED)

step("Confirm the independent process job still ran for real")
val plain = receipt_for(run, "plain")
expect(plain.verdict).to_equal(VERDICT_PASS)
expect(plain.stdout).to_contain(nonce + "-plain")
```

</details>

#### never reports the lane unavailable when a rootless Podman launch succeeds

- Probe the lane and launch a container directly
- Confirm a successful launch implies an available rootless Podman lane
   - Expected: probe.engine equals `ENGINE_PODMAN`
   - Expected: probe.privilege equals `PRIVILEGE_ROOTLESS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Probe the lane and launch a container directly")
val probe = probe_container_lane()
val image = local_busybox_digest_ref()
var launched = false
if image != "":
    val r = process_run_timeout("podman", ["run", "--rm", "--pull=never",
        image, "/bin/true"], 60000)
    launched = r.2.to_i64() == 0

step("Confirm a successful launch implies an available rootless Podman lane")
expect(probe.reason.len()).to_be_greater_than(0)
if launched:
    expect(probe.available).to_be(true)
    expect(probe.engine).to_equal(ENGINE_PODMAN)
    expect(probe.privilege).to_equal(PRIVILEGE_ROOTLESS)
```

</details>

#### runs the qualification pipeline fixture from disk end to end

- Read the committed pipeline fixture
   - Expected: p.meta.name equals `orchestrator-qualification`
   - Expected: p.jobs.len() equals `4`
- Bind its four template references to the committed process-lane Job
- Run it
- Confirm all four jobs ran in dependency order and the run passed
   - Expected: run.verdict equals `VERDICT_PASS`
   - Expected: run.jobs.len() equals `4`
   - Expected: run.jobs[0].job_name equals `build-linux`
   - Expected: run.jobs[1].job_name equals `build-probe`
   - Expected: run.jobs[2].job_name equals `publish`
   - Expected: run.jobs[3].job_name equals `evidence`
- Confirm the receipts name this pipeline and carry this run's nonce
   - Expected: run.pipeline equals `orchestrator-qualification`
   - Expected: r.verdict equals `VERDICT_PASS`
   - Expected: r.exit_code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the committed pipeline fixture")
val p = fixture_pipeline("ci_pipeline.sdn")
expect(p.meta.name).to_equal("orchestrator-qualification")
expect(p.jobs.len()).to_equal(4)

step("Bind its four template references to the committed process-lane Job")
val nonce = "SIMPLEORCH-" + current_time_ms().to_text()
var t: Dict<text, JobV1> = {}
for ref_name in ["echo-linux", "echo-probe", "echo-publish", "echo-evidence"]:
    t[ref_name] = fixture_job("ci_job_process.sdn", ref_name, nonce)

step("Run it")
val run = run_or_empty(p, t, "run-fixture")

step("Confirm all four jobs ran in dependency order and the run passed")
expect(run.verdict).to_equal(VERDICT_PASS)
expect(run.jobs.len()).to_equal(4)
expect(run.jobs[0].job_name).to_equal("build-linux")
expect(run.jobs[1].job_name).to_equal("build-probe")
expect(run.jobs[2].job_name).to_equal("publish")
expect(run.jobs[3].job_name).to_equal("evidence")

step("Confirm the receipts name this pipeline and carry this run's nonce")
expect(run.pipeline).to_equal("orchestrator-qualification")
for r in run.jobs:
    expect(r.verdict).to_equal(VERDICT_PASS)
    expect(r.exit_code).to_equal(0)
    expect(r.stdout).to_contain(nonce)
```

</details>

#### reports the container engine and its privilege as separate facts

- Probe the container lane on this host
- Confirm an unavailable lane claims no engine and no privilege
   - Expected: probe.engine equals ``
   - Expected: probe.privilege equals `PRIVILEGE_UNKNOWN`
- Confirm the default available lane names Podman
- Confirm an available lane states root or rootless, never unknown
- Confirm a rootless claim is never made for docker's root daemon
   - Expected: probe.privilege equals `PRIVILEGE_ROOT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Probe the container lane on this host")
val probe = probe_container_lane()

step("Confirm an unavailable lane claims no engine and no privilege")
if not probe.available:
    expect(probe.engine).to_equal("")
    expect(probe.privilege).to_equal(PRIVILEGE_UNKNOWN)
    expect(probe.reason.len()).to_be_greater_than(0)

step("Confirm the default available lane names Podman")
if probe.available:
    expect([ENGINE_PODMAN].contains(probe.engine)).to_be(true)

step("Confirm an available lane states root or rootless, never unknown")
if probe.available:
    expect([PRIVILEGE_ROOTLESS, PRIVILEGE_ROOT].contains(probe.privilege)).to_be(true)

step("Confirm a rootless claim is never made for docker's root daemon")
if probe.engine == ENGINE_DOCKER:
    expect(probe.privilege).to_equal(PRIVILEGE_ROOT)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Research:** `doc/01_research/os/container/simple_orchestrator_and_container_2026-09-06.md`


</details>
