# Linux OCI provider: `intent-journal-update-failed` on 15 of 10,000 churn attempts

Date: 2026-12-03
Status: OPEN (trigger is external and unidentified; the provider cascade is ruled out and step diagnostics are fixed — see "Investigation 2026-12-03")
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
