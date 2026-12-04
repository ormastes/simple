# Linux OCI provider: `intent-journal-update-failed` on 15 of 10,000 churn attempts

Date: 2026-12-03
Status: PARTIAL — the provider residue leak is FIXED for every rejection before the native call (2026-12-04 follow-up); the trigger was EXTERNAL (host-wide ENOSPC on `/` at 09:43:17); lock files are retained by design. See "Follow-up 2026-12-04" and "Still open".
Component: `src/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1.spl`
(`_write_intent_journal`, `_save_intent`)
Found by: `test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl`
(TODO 194)

## Observation

The run was the scripted no-container churn: one provider, with the journal
persisted to a private `/tmp/simpleorch-churn-collector-*` directory, doing
create, recover and destroy for each of 10,000 attempts. It used the Rust
seed interpreter (diagnostic, sha256 `35d215c03762…ff80`) and was capped
with `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`.
`/usr/bin/time -v` reported a maximum RSS of 291044 KiB.

- 9,985 attempts completed and 15 failed.
- The first failure was attempt 4229. `create` returned
  `intent-journal-update-failed; cleanup: scripted-command-not-found`.
  The native (scripted) create had succeeded, and then the second journal
  write, which records the native ID, returned false. As designed, the
  provider tried to destroy the container it had just created.
- The failures began when the host load average rose from about 15 to
  35-51 on 20 cores, caused by other lanes running native builds. Per-op
  latency rose with the load at the same time. The run took 2 h 06 min.
- At that point the journal directory held about 12,700 entries: each
  attempt leaves the journal, `.lock` and `.create.lock`.

The failing step returns false from one of these, and the run did not record
which:
`file_lock(path + ".lock", 5)` (a 5 s timeout), the re-read
`_read_bound_intent` check, `file_atomic_write_mode`, or
`directory_fsync(state_dir)`.

## Why it matters

A journal update that fails under load leaves a created native workload
without a durable native ID. The provider then cleans it up, so nothing
leaks, but the attempt fails. A durable runtime journal must not lose writes
because the host is busy.

## Next step (superseded by the investigation below)

Make `_write_intent_journal` say which step failed in the reason, for example
`intent-journal-update-failed: lock-timeout`. Then run the collector again
under the same load:

```sh
SIMPLE_TIMEOUT_SECONDS=0 SIMPLEORCH_SCRIPTED_CHURN_N=10000 SIMPLEORCH_CHURN_RECEIPT_DIR=<dir> \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  bin/simple run test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl
```

Also bound or prune the per-attempt `.lock` and `.create.lock` files, so a
long-lived state directory does not grow without limit.

## Investigation 2026-12-03 (follow-up)

### What the samples show

`churn10k/samples_us.txt` holds one create/recover/destroy sample per
attempt. All 15 failures are consecutive attempts, 4229 through 4243, inside
about 3.7 s of wall time. None of the other 9,985 attempts failed, although
the mean latency peaked later, around attempts 6000-6500.

- **4229** failed late. Its create sample (464 ms) and recover sample (62 ms)
  are normal: the first save, the native create and the inspect all ran. The
  CREATED update failed. Destroy's DESTROYED update then failed too.
- **4230-4243** failed fast. Every one has recover at 11.5-12.2 ms and destroy
  at 22.5-23.1 ms, against a run median of about 62 ms and 200 ms.
- **Executor calls** were `30000 − 29973 = 27` short. Each follow-on made
  exactly one call, recover's by-name inspect, which was unscripted and so
  unmatched. Attempt 4229 made one call more than normal, the unscripted
  cleanup destroy. So `14 × 2 − 1 = 27`.
- **Retained states** ended at 78 against 64 intents. The difference is the
  14 PREPARED states that the follow-ons left behind. A clean run ends at
  64/64.

So each follow-on got through `.create.lock` and `prepare_pod`, which means
creating an empty lock file in the state directory worked. Each one then
failed its PREPARED save (`intent-journal-write-failed`). For a fresh pod
UID, every pre-write exit of that save is unreachable. The failing step was
therefore one that writes data: the staged write, the publish or the
directory fsync.

### Ruled out

- **Lock timeout.** The largest sample in the run is 2.5 s, below the 5 s
  `file_lock` timeout, and the failing ops are the fastest in the file. The
  `.lock` and `.create.lock` paths are unique per attempt, and only this
  process uses them.
- **Directory growth.** The directory went from about 12.7k entries at the
  burst to about 30k at the end with no further failures. Three files per
  attempt (the journal, `.lock`, `.create.lock`) is unbounded growth for a
  long-lived state directory, but it is a separate retention issue and not
  the cause. It is still open.
- **Temp-name collision.** The seed's interpreter `rt_file_atomic_write_mode`
  stages through `tempfile::NamedTempFile`, which uses random names with
  `O_EXCL` and retries. Two other runtimes stage as `<path>.tmp.<pid>.<seq>`:
  the C runtime retries 16 times on `EEXIST`, and the Rust runtime
  (`file_ops.rs` `atomic_write_path_bytes`) does not retry at all. That gap
  is latent and did not occur in this run.
- **A provider cascade.** This was tested directly. A diagnostic build made
  `_write_intent_journal` return false once, on the CREATED update of attempt
  270, in an N=300 run with the same seed (sha256 `35d215c0…`). Result:
  `failures=1`, `executor_calls=901`, `retained_states=64`, and that
  attempt's destroy succeeded (`.../recovered/destroyed`). One failed update
  causes exactly one failed attempt. It does not cause 14 more.
- **Memory.** Our process peaked at 291 MB inside an 8 GiB scope. `sar -r` at
  09:40 and 09:50 shows 57-77 GB available on the host.

### What is left

The burst was a host-side window of about 4 s. During it, data writes into
`/tmp/simpleorch-churn-collector-*` failed, while creating empty files there
still worked. `/tmp` is on the root ext4 volume, not tmpfs. The pattern fits
a transient `ENOSPC` on data blocks, but nothing here proves it: the errno
was never surfaced, and `sar -F` was not collected.

From the run start at 09:07:10 plus the summed samples, the burst fell at
about 09:43:05-09:43:45. The only host event near that time is a run of
`NVRM ... Out of memory [NV_ERR_NO_MEMORY]` kernel lines at
09:42:53-09:43:05, from other lanes' GPU memory specs. That event is
adjacent to the burst; nothing shows it caused the burst.

A short retry inside the provider would not cover a 4 s window, and the
errno is unknown, so no retry was added. Failing closed is the correct
behaviour.

### Fix in this change: step diagnostics

- `_write_intent_journal` now returns the failing step, or "" on success:
  - `lock-unavailable`
  - `reread-rejected`
  - `stage-write-failed`
  - `publish-target-exists`
  - `publish-failed`
  - `write-failed`
  - `dir-fsync-failed`
  - `binding-remember-failed`
  - the pre-write rejections
- `_save_intent` records the step, and
  `LinuxOciRuntimeProviderV1.last_journal_failure_v1()` returns it.
- `intent-journal-update-failed` carries the step as a suffix
  (`intent-journal-update-failed: write-failed`). Create captures it before
  its cleanup destroy runs, because that destroy resets the step.
- `intent-journal-write-failed` stays byte-exact, because
  `pipeline_runner.spl:380` and `oci_request_binding_spec` match it.
- The churn collector now logs every failure as
  `index:create/recover/destroy/step=<step>`, up to 32 of them, in
  `failure_log=`. It no longer logs only the first.
- Errno is still not surfaced. Doing that needs a new `rt_*` extern, which
  the dual-implementation and unbacked-extern ratchets would flag, so it is
  left as the remaining gap.

### Evidence

The spec is
`test/01_unit/lib/nogc_async_mut/container/providers/linux/oci_journal_failure_step_spec.spl`.
It has three examples, each forcing one step with a filesystem fixture:

- A 0500 state directory on destroy gives `write-failed`.
- Pre-created lock files plus a 0500 directory on create give
  `stage-write-failed`.
- A directory at `<journal>.lock` gives `lock-unavailable`.

Each example then lifts the condition and asserts the next operation
succeeds, so one failure does not poison the provider.

- **Red:** 0/3 on the base, because `last_journal_failure_v1` is not found.
- **Green:** 3/3.

The red-to-green proves the diagnostic. It does not fix the external
trigger.

Regressions, all on the Rust seed (`35d215c0…`, diagnostic):

| Spec | Result |
|---|---|
| `oci_runtime_v1_spec` | 27/27 |
| `oci_request_binding_spec` | 14/14 |
| `pipeline_runner_spec` | 8/8 |
| `pipeline_runner_resume_spec` | 7/7 |

### 2,000-attempt churn, A/B (Rust seed `35d215c0…`, diagnostic)

The base is `82c2471fa81`, run from its own worktree. The runs went in the
order fix1, base1, fix2, base2. Each was capped at `MemoryMax=8G`, and
latency is in µs.

| run | start load | failures | op p50 | op p95 | peak RSS KiB | wall |
|---|---|---|---|---|---|---|
| fix1 | 21.0 | 0 | 231060 | 605446 | 288432 | 25:18 |
| base1 | 17.7 | 0 | 196899 | 592013 | 291472 | 25:20 |
| fix2 | 27.7 | 0 | 177679 | 392206 | 271316 | 17:54 |
| base2 | 11.5 | 0 | 172283 | 221383 | 291680 | 15:39 |

CPU user time was 1235 s and 1005 s on the fix (mean 1120 s) against
1403 s and 857 s on the base (mean 1130 s), so on average the two sides cost
the same. The change adds no I/O and returns a text value instead of a
bool. The latency spread, including the fix2 against base2 p95 gap, follows
host load (start load ranged from 11 to 28), not the side. Peak RSS did not regress. Neither side failed. The original run
passed 4,228 attempts before its burst, so 0 failures over 2,000 attempts
is a no-regression result and not proof of a fix.

**Trap:** `scripts/resource/kill_simple_monitor.shs` is running on this
host. It SIGTERMs any `bin/simple run` that stays CPU-hot for more than
900 s. It killed base1 at 17:14 and fix2 at 17:50 on the first attempt
(`/tmp/kill_simple_monitor.log`, `reason=cpu measured=1069 limit=900`).
Run long churns with `SIMPLE_TIMEOUT_SECONDS=0` in the victim's
environment, which opts that process out of the CPU guard; the RSS guard
still applies.

## Root cause 2026-12-04

### Trigger: host-wide ENOSPC on `/`, corroborated

The host journal holds 5,404 rsyslogd lines `OS error: No space left on
device` for `/var/log/auth.log` and `/var/log/syslog`, all stamped
`Dec 03 09:43:17`. They are the only ENOSPC lines on Dec 3 and Dec 4
(`journalctl --since "2026-12-03 00:00" | grep "No space left"`). The
timestamp falls inside the 09:43:05-09:43:45 burst estimate above.
`/var/log` and `/tmp` are both on `/dev/nvme0n1p2` (`findmnt -T /var/log`,
`df /tmp`), so the churn's state directory sat on the volume that was full.
This matches the failure pattern: creating an empty lock file needs only an
inode (6% used), while staged data writes need blocks. `sar -F` was not
collected, so the size of the transient fill and the process behind it are
still unknown. The disk shows 2.5T free now.

### Failing steps (inferred: the 10k run predates the step diagnostics)

- **Attempt 4229.** The CREATED update is not a first record. It failed at
  `file_atomic_write_mode(path, ...)` -> `write-failed`
  (`oci_runtime_v1.spl:1800`), or at the barrier (`:1803`). Its DESTROYED
  update failed the same way.
- **Attempts 4230-4243.** The PREPARED first record failed at the staged write
  -> `stage-write-failed` (`:1798`). The create made no native call.
- **The follow-ons' destroys (22 ms, no executor call)** were never journal
  failures. They returned `invalid-state-for-destroy-prepared` (`:1360`).

The provider failed closed during the window, which is correct. These 15
failures would recur by design under the same ENOSPC. No retry was added, and
neither fsync nor atomic rename was relaxed.

### Provider defect: a failed first record leaked its prepared state

`create` on an unprepared attempt prepares it implicitly. That pushes a
PREPARED state (`:945`) and a request binding (`:940`). When the PREPARED save
then failed, `_save_intent` popped only its intent and `create` returned
`intent-journal-write-failed` with the state and binding still held. Nothing
can ever reclaim that state:

- destroy rejects PREPARED (`:1356-1361`);
- `_evict_oldest_destroyed` (`:1889`) takes DESTROYED entries only.

That residue is the 78 retained states against 64 intents at the end of the
10k run. On a long-lived provider it grows without limit. Once 256 accumulate
(`OCI_MAX_RETAINED_RECORDS`), every new prepare returns
`state-capacity-exhausted` (`:926`), permanently, even after the disk
recovers.

**Fix.** When `_create_owned` made the prepare itself (`index < 0`) and no
durable record existed before the save (`saved_intent.operation_id == ""`), a
failed PREPARED save now drops that attempt's PREPARED state and binding
through `_forget_prepared_attempt_v1` (`:1024-1028`, `:1929`). Disk stays
authoritative, so even if bytes reached disk (`dir-fsync-failed`), the next
operation re-reads and reconciles them. That case was established by reading
the code; no example exercises it. The fix does not apply in two cases:

- After an explicit `prepare_pod`, the PREPARED state is kept, because
  recover reconciles from that binding.
- An already-durable record keeps its loaded state and binding.

### Evidence (Rust seed `bin/local/simple`, sha256 `1d9d1ae141b9…`; no self-hosted binary is deployed on this host)

Spec: `test/01_unit/lib/nogc_async_mut/container/providers/linux/oci_journal_failure_step_spec.spl`.
The 0500 directory with pre-created lock files reproduces the ENOSPC shape:
lock files open, data writes fail.

- **Red (base):** 5/6. "releases the implicit prepare..." fails with
  `expected 1 to equal 0` and `expected prepared to equal unknown`.
- **Green:** 7/7. A seventh example was added after the A/B table below, and
  the fix passes 7/7.
- **The durable-record guard is load-bearing.** If the
  `saved_intent.operation_id == ""` condition is removed, the seventh example
  ("keeps a durable record's loaded state...") fails 6/7: the state is lost and
  the retried create is rejected.
- **Negative cases kept green:**
  - an explicit prepare keeps its PREPARED state;
  - garbage journal bytes are rejected, the bytes are unchanged, and there are
    0 executor calls;
  - a journal from another boot is rejected, the bytes are unchanged, and
    there are 0 executor calls.

Regressions and A/B timing. Every run used the same seed, under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` with
`SIMPLE_TIMEOUT_SECONDS=0`, serially, with host load at 17-24. Wall time is in
seconds.

| Spec | base | fix |
|---|---|---|
| `oci_journal_failure_step_spec` run 1 | 5/6, 6.21 s | 6/6, 5.86 s |
| `oci_journal_failure_step_spec` run 2 | 5/6, 3.09 s | 6/6, 2.65 s |
| churn N=300 (fix ran first) | 0 failures, 55.99 s, p95 200 ms | 0 failures, 81.27 s, p95 249 ms |
| churn N=300 (base ran first) | 0 failures, 46.26 s, p95 113 ms | 0 failures, 41.31 s, p95 79 ms |
| `pipeline_runner_resume_spec` | 7/7, 70.71 s | 6/7 then 7/7, 51.97 s |
| `oci_runtime_v1_spec` | — | 27/27 |
| `oci_request_binding_spec` | — | 15/15 |
| `pipeline_runner_spec` | — | 8/8 |

- Peak RSS was 304-306 MB on both sides in every run.
- The churn timing gap follows run order, not the side. The new code runs
  only after a failed PREPARED save, which a clean churn never reaches.
  Retained states stay at 64/64 on both sides.
- The one resume failure on the fix side came from the live rootless-Podman
  SIGKILL mid-wait example (`native-wait-failed`). The create journal path is
  not involved, and the example passed when re-run.

### Still open

- **Under ENOSPC the provider still fails these attempts, by design.** It
  fails closed, and a new ENOSPC window will produce the same failures. The
  fix removes the residue, not the failures.
- **The churn process's own errno was never observed.** Surfacing it needs a
  new `rt_*` extern. The ENOSPC trigger is corroborated by rsyslogd on the
  same volume, not measured in this process.
- **Per-attempt files grow without bound.** Each attempt leaves `.lock` and
  `.create.lock`, and nothing prunes them. Retained by design until the lock
  primitive can revalidate its inode; see "Lock files" below.
- **`previous-native-workload-missing` keeps its state.** It fires only when
  the durable record is past PREPARED or carries a native ID, so a native
  create may have happened and the state is kept (see below). Whether
  destroy can then reclaim that in-memory state was not established here.
  It is bounded by durable journal records, not by failed attempts.

## Follow-up 2026-12-04: every pre-native rejection, and lock files

### Per-site decision in `_create_owned` (line numbers on this change)

One predicate, `owns_implicit_prepare = index < 0 and saved_intent.operation_id == ""`
(`oci_runtime_v1.spl:998`): this create prepared the attempt itself and no
durable record exists. The three pre-native rejections now leave through one
exit, `_refused_before_native_v1` (`:1042`, defined `:1942`), which calls
`_forget_prepared_attempt_v1` (`:1951`) only under that predicate.

| Site | Decision | Why |
|---|---|---|
| `attempt-already-destroyed` (durable DESTROYED) | keep | Durable record. Also unreachable after an implicit prepare: `_prepare_pod_owned` rejects it first. |
| `recover` result / `previous-native-workload-missing` (`:1025`) | keep | Only reached when `saved_intent.operation_id != ""`: a durable record exists, and recover may have inspected the engine. `previous-native-workload-missing` further requires a phase past PREPARED or a native ID. Never released. |
| command-build error (`command.0 != ""`) | release | No durable record, no native call. By code reading only, no example: `validate` repeats the builder's request checks and rejects runc outright, and both containment-policy constructors (`new_with_containment_policy_v1`, `scripted_with_containment_policy_v1`) fix the engine to podman, so `containment-podman-required` is unreachable through them. No fixture was found that reaches this site. |
| blocked lane (`not live_enabled`) | release | No durable record, no native call. Matches the existing contract above `create`: a BLOCKED result "cannot mutate the state table". |
| failed first PREPARED save | release | Unchanged from #14179, now through the same exit. |
| everything from `_execute` on | keep | The PREPARED record is durable before any native call. |

An explicit `prepare_pod` (`index >= 0`, e.g. `pipeline_runner.spl:501`) keeps
its state on every path, as before.

### Evidence (Rust seed `bin/local/simple`, sha256 `1d9d1ae141b9…`, diagnostic; no self-hosted binary deployed on this host)

Every run was serial under `systemd-run --user --scope -p MemoryMax=8G
-p MemorySwapMax=0`, `SIMPLE_TIMEOUT_SECONDS=0`, host available memory 73-77G,
load 8-10. Four examples were added to `oci_journal_failure_step_spec`:

- releases the implicit prepare of a blocked create (state count, binding
  count, `state_for`, no journal written);
- capacity: `OCI_MAX_RETAINED_RECORDS + 4` blocked implicit creates leave 0
  states and 0 bindings, and a fresh `prepare_pod` is OK;
- negative: an explicit prepare followed by a blocked create stays PREPARED;
- negative: a durable record reopened on a non-live provider keeps its
  PREPARED state, binding and journal bytes after a blocked create.

- **Red (base):** 9/11. The capacity example blocks only 256 of 260 creates,
  then `prepare_pod` returns `state-capacity-exhausted`.
- **Green:** 11/11.
- **Mutation:** dropping `saved_intent.operation_id == ""` from the predicate
  fails "keeps a durable record's loaded state when its retry cannot journal"
  (10/11), so the durable-record guard is still load-bearing.

| Spec | base | fix |
|---|---|---|
| `oci_journal_failure_step_spec` | 9/11, 6.97 s / 6.79 s | 11/11, 6.33 s / 6.33 s |
| `oci_runtime_v1_spec` | 27/27, 23.02 s | 27/27, 22.61 s |
| `oci_request_binding_spec` | 15/15, 3.62 s | 15/15, 3.55 s |
| `pipeline_runner_spec` | 8/8, 9.42 s | 8/8, 9.90 s |

Peak RSS was 305-306 MB on both sides. The change adds no I/O; the release
path runs only on a refused create.

### Lock files: retained by design

`.lock` and `.create.lock` are not removed, and no delete was added. Removal
is unsafe under the current lock primitive:

- Every `rt_file_lock` lane is `open(O_CREAT)` + `flock` with no post-lock
  check that the path still names the locked inode: the Rust runtime
  (`value/sffi/file_io/file_ops.rs` `rt_file_lock`), the C runtime
  (`runtime_native.c` `rt_file_lock`) and the interpreter
  (`interpreter_extern/file_io.rs` `rt_file_lock`).
- Unlink-while-held then breaks mutual exclusion. A waiter that already
  opened the old inode acquires it after the holder unlinks and unlocks, while
  a newcomer creates a fresh inode at the same path and locks that. Both
  "hold" the lock.
- The journal's DESTROYED tombstone is never removed, so no point exists at
  which no other process (a restarted provider, recover) can open the lock
  path. Destroy-complete eviction only drops in-memory state.
- The lockless-by-default rule (`concurrency_architecture.md`) argues against
  adding a second lock to guard the first.

Pruning needs an inode-revalidating lock (lock, then `fstat(fd)` against
`stat(path)`, retry on mismatch) in all three runtimes, plus a tombstone
retention policy. The rationale is recorded at `oci_runtime_v1.spl:959`.
