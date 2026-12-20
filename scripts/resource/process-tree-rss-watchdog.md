# Sampled bootstrap RSS guard

## Bounded latency diagnostics (explicit opt-in)

`--observation-failure-mode=diagnostic --independent-cgroup=PARENT` permits a
**completed, validated Linux `/proc` observation** to exceed its duration budget.
The default remains `enforce`. Malformed or incomplete observations, helper
integrity failures and admission failures remain fatal. The completed sample
still feeds RSS enforcement and session-escape detection, and the main loop
still checks its elapsed timeout before accepting child completion. Thus a
completed child observed after the timeout returns 124 under the existing rule.
This option does not change a running watchdog: arguments/environment are read
at startup and HUP cancels the workload.

The option requires enforced RSS, a positive timeout, an unprivileged supervisor
without effective/permitted capabilities, and a root-provisioned finite common
parent of **both** supervisor and worker. To provision that topology on a future
invocation, the existing `stage3-cgroupfs.py root-run --bound-supervisor` option
sets `memory.max` to the same `--maximum` MiB on the fresh private parent,
enables parent `memory.oom.group=1`, verifies both before spawning, and retains
the existing worker limit. The privileged cleanup owner remains outside.
Existing root-run callers retain their worker-only topology unless they select
the new flag. Both outer and inner watchdogs must explicitly select diagnostic
mode and the same parent path; the worker path alone is refused. The parent is
`dirname "$SIMPLE_BOOTSTRAP_STAGE3_CGROUPFS_WORKER"`; the environment name is
only a path hint, never admission evidence.

Admission verifies the real cgroup2 root mount, root-controlled directories,
domain types, enabled memory controller, protected finite parent cap no larger
than the configured RSS cap, and group OOM policy. The root's `cgroup.procs`
must remain protected: cgroup-v2 migration outside this direct child requires
write access to that common ancestor, which the dropped workload lacks. Both
fixed leaf directories are protected from workload-created subgroups. Each
waiver repeats these checks, verifies the parent device/inode and limit remain
unchanged, and checks the supervisor and selected live members are in the two
bounded leaves. Unknown membership fails closed. Checks use bounded in-process
reads; they add no shell-outs or whole-tree scans. This is the existing
cooperative unprivileged launch contract, not protection against a user
deliberately invoking privileged software to escape it.

On an otherwise ordinary completion with at least one timing waiver, the receipt
says `status=diagnostic-incomplete`, `measurement_budget_complete=0` and retains
the real child exit/signal code, measured peak and observation durations.
`observation_complete=1` means the sample's data were validated; it does **not**
repair the timing failure. Cap, session, timeout and integrity failures retain
their failure statuses. `observation_failure_mode`, `independent_cgroup`,
`independent_cgroup_checks`, `independent_memory_max_bytes` and
`independent_oom_kills` make the opt-in/proof explicit. The watchdog still reports
`hard_memory_limit=0`; the independent cgroup is the kernel limit. No diagnostic
receipt is phase completion or measurement PASS evidence.

The root provisioner retains the child's raw wait result separately and reads
the parent's hierarchical `memory.events` OOM-kill counter after cleanup. A
positive delta converts a zero leader result to 137; existing nonzero results
remain unsuccessful. Missing/decreasing counters fail closed. This covers a
leader-zero/member-OOM race. The surviving diagnostic watchdog also checks the
parent OOM counter before its final receipt.

`sh test/01_unit/scripts/process_tree_rss_bounded_diagnostic_test.shs` exercises
production refusals, proof policy fixtures and real short shell children under
a private fault-injected copy, including cap, escape, timeout, partial reads,
proof mutation, child nonzero/signal and OOM result handling. These fixtures do
not themselves qualify privileged provisioning or real kernel OOM behavior.
Separate root-owned cycles have since passed containment/cleanup and the real
leader-zero/member-OOM case. The final nested cycle also passed: both watchdogs
preserved child exit 7, enforced RSS and verified cleanup while reporting
`diagnostic-incomplete` and incomplete measurement timing. All three kernel
criteria cumulatively passed within the three-cycle cap; earlier failures
remain retained. See the
[dated evidence and root-interface correction](../../doc/08_tracking/bug/watchdog_observation_latency_cancels_bounded_build_2026_10_19.md).

## Linux observation diagnostics

Linux `/proc` receipts add `observation_diagnostics=linux-proc-v1` and retain
the slowest completed observation, or the **first failed observation**, which
cleanup samples cannot replace. `observation_complete=0` identifies failure;
`observation_last_phase` names the phase active at that boundary. Other backends
and runs without an observation report `observation_diagnostics=unavailable`.

`observation_{proc,membership,helper,sessions,budget_check}_ms` are monotonic
elapsed durations for the retained sample. `observation_phases_completed` lists
completed phases in order; zero time in an unlisted phase means unobserved,
not a measured zero. `observation_elapsed_ms` is their sum. The original
`observation_budget_ms` remains the enforcement limit, with its existing policy.
`proc` includes enumeration, reads and parsing; `membership` includes selecting
live members; `helper` includes existing pinned helper integrity verification;
`sessions` validates session membership; `budget_check` checks elapsed policy.

`observation_cpu_ms` is the supervisor's user plus system CPU delta from Perl
`times`, excluding child CPU, at the host's accounting tick resolution. Zero
can mean less than one tick; unavailable readings use `unavailable`. Elapsed
minus CPU does not distinguish descheduling from blocked I/O or prove a cause.
`observation_process_count` counts accepted host `/proc` records; its
`observation_process_count_complete` flag distinguishes partial scans.
`observation_selected_count` counts existing live membership results, or is
`unavailable` when selection did not run. `observation_retained_group_count`
counts tracked groups at sample entry. No extra scans, shell-outs, or hashes
are performed by this telemetry. These fields do not themselves relax policy;
the separately admitted bounded latency option above controls timing waivers.

Run `sh test/01_unit/scripts/process_tree_rss_diagnostics_test.shs` for private
fixture delays, partial failure, CPU accounting, first-failure retention and
real workload cleanup. No compiler/bootstrap workload is involved.

`perl scripts/resource/process-tree-rss-watchdog.pl --max-rss-kib=5859375
--interval-ms=100 --timeout-seconds=660 --receipt=/absolute/run.rss.env
-- COMMAND ARGS...` supervises one command on macOS/Linux. The production
default is decimal 6 GB (5,859,375 KiB); the compiler-scope ceiling is
6,835,937 KiB (decimal 7 GB) for the existing macOS Stage 3 policy.
The ordinary compilation acceptance target remains **less than 1,000,000,000
bytes** (at most 976,562 whole KiB), assessed separately from this emergency guard.

## Deduplicated cap charge (shared/COW pages)

Summed RSS counts a shared or copy-on-write page once per process that maps it.
R9 run3 was killed at `peak_kib=45326808` while its cgroup peak was 34.5 GB;
a parent with 256 MiB touched and three forked readers sums to 1,056,692 KiB
for a real ~270 MiB. Summed RSS remains the per-sample trigger (no extra reads
below the cap). When it reaches an enforced cap, `charge_over_cap` confirms
with a deduplicated charge and kills only if that is also at or over the cap,
so a confirmation can veto a kill but never add one. Sources, first usable wins:

1. `cgroup` — the watchdog's own cgroup v2 `memory.stat` `anon + shmem + file_dirty + file_writeback`, only
   when it is dedicated: every live member is charged there, and it holds
   nothing else but the watchdog, its ancestor chain (launcher shells, outer
   watchdogs — an overcount, never an undercount), zombies and children forked
   by a member since the snapshot. Clean file pages are excluded on measurement: they
   are reclaimable and charged to whichever cgroup first read them (a scoped
   `bin/simple test` showed `file_mapped=0` with its binary text resident),
   while `anon` matched the tree (638,740 KiB anon vs 688,820 KiB summed RSS
   that includes shared text). `memory.current` was not used: it adds page cache.
2. `pss` — the sum over live members of `/proc/<pid>/smaps_rollup`
   `Pss_Anon + Pss_Shmem + min(Pss_File, Pss_Dirty)`: like the cgroup source,
   clean file pages are not charged (`min` bounds the dirty file share from
   above; mapped pages under writeback are not seen). Kernels without the split
   fields fall back to full `Pss`. Thor 2026-12-19: full `Pss` charged 63.7 GB
   while host used memory was ~38 GB (~55 GB page cache)
   (cgroup not dedicated, e.g. a nested `--scope-group=1` build beside siblings).
3. `summed-rss` — neither readable: today's behaviour (fail closed).

Measured per confirmation on a 4 GiB COW tree (8 GiB summed RSS): cgroup
<= 3.2 ms, Pss <= 97.7 ms. A confirmation runs once per sample only while summed
RSS is over the cap, outside the observation budget, so a sustained over-cap
Pss phase stretches the sampling interval by that cost (unbounded: it scales
with tree size, ~12 ms per GiB of mapped RSS). Receipt fields:
`charge_source`, `charge_metric`, `charge_last_kib`, `peak_charge_kib`,
`charge_confirmations`, `charge_vetoes`, `charge_confirm_max_ms`, `charge_error`
(last source that died, if any); `peak_rss_kib`
stays summed RSS. The kill verdict line appends
`charge_source=<s> charge_kib=<n>` after `peak_kib=`. Linux only; other hosts
always use `summed-rss`. Test: `test/01_unit/scripts/process_tree_rss_charge_source_test.shs`
(private `SIMPLE_RSS_WATCHDOG_TEST_CHARGE_SOURCES=pss|cgroup|none` needs
`SIMPLE_RSS_WATCHDOG_TEST_MODE=1`).

## Job-scaled compiler ceiling (`--compiler-jobs`)

A parallel compiler tree holds one in-flight module per worker, so its real
peak grows with `--threads`. Measured on the seed->Stage 2 native build
(Windows Job Object; sum of member working sets / peak job commit):

| workers | working-set sum | job commit |
|--------:|----------------:|-----------:|
| 19 | 2,984,068 KiB | 3,361,016 KiB |
| 40 | 4,222,672 - 4,620,996 KiB | 4,836,920 - 5,002,608 KiB |
| 80 | > 5,946,000 KiB (killed at the 5,859,375 KiB cap, exit 88) | - |

Commit exceeds the working-set sum, so the reading is real memory rather than
shared pages counted once per process: roughly 1.4-1.8 GiB fixed plus 57-76 MiB
per worker. A fixed 7 GB ceiling therefore cannot admit an 80-worker build.

With `--compiler-jobs=N` (1..128, compiler scope only) the hard ceiling is

    max(6,835,937, min(3,145,728 + N * 262,144, 3/4 of host physical RAM)) KiB

Host RAM comes from `/proc/meminfo` `MemTotal` (Linux, MSYS) or `sysctl
hw.memsize` / `hw.physmem`; when it cannot be read the ceiling does not move.
The constants are not configurable. The tunable budget that selects the actual
cap beneath this ceiling is `scripts/bootstrap/lib/tree-rss-policy.shs`
(`--selftest`, `--resolve JOBS`), driven by host config `tree_rss_base_mib`,
`tree_rss_per_job_mib` and `tree_rss_host_pct` (1..75). The receipt records
`compiler_jobs`, `host_total_kib`, `host_total_source` (`undeclared`,
`proc-meminfo`, `sysctl`, `unknown` or `fixture`) and, from the caller's
`--cap-source` / `--cap-bound`, `cap_source` (`explicit-env`, `env-knobs`,
`host-config`, `default`) and `cap_bound` (`explicit`, `budget`, `floor`,
`host-fraction`, `hard-ceiling`).

Host memory decides how far the ceiling may rise, so substituting it is a
**test-only** hook. `SIMPLE_PROCESS_TREE_RSS_MEMINFO_PATH` (watchdog) and
`BOOTSTRAP_TREE_RSS_MEMINFO_PATH` (shell policy) are honoured only together
with `SIMPLE_PROCESS_TREE_RSS_TEST_FIXTURE=1` / `BOOTSTRAP_TREE_RSS_TEST_FIXTURE=1`
and only in `monitor` mode. Set without the switch, or while the cap is
enforced, the fixture is a policy refusal with a reason - never ignored, and
never able to size a real limit. A fixture run is visible afterwards as
`host_total_source=fixture`.

A cap outside `1..ceiling` is a **policy refusal**: exit 125, reason on stderr,
and a receipt with `status=policy-refused` and `refusal_reason=...`, so a
file-reading stage diagnosis can report why nothing ran. On Windows the Job
Object helper no longer carries its own fixed 6,835,937 KiB bound (which
rejected every valid aggregate or job-scaled cap as `invalid --supervise
options`); it refuses only a cap at or above host physical memory (the largest
accepted value is one KiB below it), and says so.

## Explicit parallel-test aggregate budget

A parallel test coordinator and its workers need a distinct aggregate allowance:

```sh
perl scripts/resource/process-tree-rss-watchdog.pl \
  --budget-scope=aggregate-tests --aggregate-workers=20 \
  --max-rss-kib=26367177 --rss-cap-mode=enforce \
  --receipt=/absolute/tests.rss.env -- COMMAND ARGS...
```

This scope requires an explicit cap, 1–128 declared workers, and enforced mode.
Its maximum is the existing parent ceiling (6,835,937 KiB) plus 976,562 KiB
per worker: 26,367,177 KiB for 20 workers. This is a resource allocation, **not
measured worker usage or permission for any individual compiler to exceed its
ordinary target**. The caller must select a cap within available host capacity,
align the test runner's admission budget with it, and preserve parent/headroom
reserve. It is not inferred from the machine's total memory. For a 72 GiB VM,
the 20-worker maximum leaves about 46.8 GiB outside this tree allocation.

The receipt records `budget_scope`, `budget_ceiling_kib`, and `aggregate_workers`.
No aggregate setting is exported to nested compiler guards. Default compiler
caps, observation cadence, enforced termination and quiescence checks remain
unchanged. This remains sampled RSS protection (`hard_memory_limit=0`), not an
OS hard memory reservation. Process-tree RSS sums the resident pages reported
for each process, including shared pages in each process that maps them; it is
not unique physical memory usage. The explicit aggregate bound applies to that
sum. Duplicate options, missing workers/cap, unsupported
scope, monitor mode and out-of-range aggregate caps fail before workload launch.

Before workload launch the guard compiles `bootstrap-session-exec.c` into a
private retained directory beside its receipt (or in TMPDIR). Compilation is
bounded to 30 seconds. It pins the binary with an open file descriptor and
SHA-256, checks the path's identity and pinned contents before and after
observations, and warms executable admission before starting the sample clock.
The first helper observation has a five-second deadline for cold executable
admission on macOS; the workload does not exist during this warmup. A stalled
helper still fails installation with exit 89. Subsequent workload observations
have a separate one-second deadline. The configured sampling interval (at most
100 ms) is the target cadence, not a guaranteed observation completion time.
The helper and source SHA-256 values are included in the receipt.

On Windows, the guard runs under MSYS/Git-for-Windows Perl and compiles its
Job Object helper with Clang and LLD. The `clang` driver may target either GNU
or MSVC: the memoized `--version` target selects `-municode` only for GNU/MinGW
targets, whose CRT otherwise cannot resolve the helper's `wmain` entry point.
`clang-cl` and MSVC-targeting `clang` keep their existing startup flags. The
selected flags participate in the helper cache key, so GNU helpers built with
the corrected startup option cannot reuse an older cache entry. For the `clang`
driver, unsupported or missing targets fail before helper compilation. Run the portable selection
regression with `perl scripts/bootstrap/tests/windows-session-helper-target-test.pl`.
For a native GNU launch check, run the guard command above under MSYS with
`CC=clang` and a fresh POSIX-absolute `SIMPLE_BOOTSTRAP_SESSION_HELPER_CACHE`;
require a nonzero root PID, verified helper integrity, and quiescent completion
in the receipt. A second workload that checks `SIMPLE_BOOTSTRAP_SESSION_ID`
and `SIMPLE_BOOTSTRAP_SESSION_EXEC` and exits nonzero verifies contract delivery,
cache reuse, and exit propagation.

The canonical outer guard uses `--session-mode=new` and rejects any inbound
session pair. Nested timeout wrappers explicitly choose `--session-mode=inherit`,
which requires a live root, matching SID, helper SHA/source SHA, and a helper-
adjacent local admission receipt. The guard publishes its admission before
opening the workload gate. These local checks detect stale, malformed and
modified state; they do not authenticate against a caller deliberately forging
same-user files. Same-user emulation is outside this cooperative contract.

The child creates its session and waits on a pipe. Nested guards instead
create a process group in the inherited, authoritatively checked session.
Only a successful initial RSS and `getsid()` measurement releases exec.
The guard exports `SIMPLE_BOOTSTRAP_SESSION_ID` and an absolute
`SIMPLE_BOOTSTRAP_SESSION_EXEC` path to the workload. Both names are reserved
by the transcript writer, verifier, and final exporter; explicit environment
assignments cannot overwrite them. On Linux the persistent Perl supervisor
samples `ps` without shell pipelines. On macOS it compiles and pins the adjacent
`macos-process-observer.c` helper before workload creation, then keeps that
observer alive through private request/response pipes. `sysctl(KERN_PROC_ALL)`
provides one process metadata snapshot (PID, parent, group, zombie state and
microsecond birth identity). The supervisor applies the existing descendant,
retained-group and known-identity selection to that snapshot. Only selected
live members receive `libproc` RSS and `getsid()` queries, with birth identity
checked before and after each RSS read. Newly forked children are discovered
by the next snapshot; cleanup still freezes parents and takes another snapshot
before killing them. No host-wide RSS query or per-sample exec is used on macOS.

Guarded macOS portable-lock owner checks, including bootstrap EXIT cleanup,
also use the admitted observer path and SHA-256. They reject missing, symlinked,
privilege-bearing or hash-mismatched observers without falling back to setuid
`ps`. Two bounded `--identity` requests compare microsecond birth identity
around the kernel process-group query. The stored lock identity keeps the
existing C-locale `lstart` encoding, allowing guarded and standalone callers to
share locks. Each request has a five-second deadline and 256-byte output bound;
failed children are killed/reaped. Unguarded callers and Linux/MSYS retain their
existing identity backend, and stale-lock group recovery is unchanged. This
uses the progress watcher's trusted admission-directory model; checking a hash
before executing a path is not an atomic defense against same-user replacement.

The native protocol rejects incomplete/malformed/duplicate rows, caps each row
at 129 bytes including newline and the table at 131,072 rows, and validates PID
ranges. The kernel metadata allocation is independently bounded. A vanished
process is excluded only after ESRCH or a confirmed zombie; permission errors,
short reads, and changed birth identities fail the observation. Observer path,
binary/source SHA-256, denial-policy header SHA-256, backend,
starts/restarts/errors and last PID are receipted.
The session helper remains verified during native observations. Observer failure
kills/reaps the observer; a fresh observer may be started for cleanup only,
never to resume the workload. A persistently broken observer kills the anchored
root group and reports unverified quiescence. SIGPIPE is ignored before helper
admission so early pipe closure produces a caught exit 89 with a receipt; the
workload receives its original SIGPIPE disposition.

A denied libproc/session detail query receives up to three independent
`sysctl(KERN_PROC_PID)` checks. When a check finds the exact expected identity
still live, the observer waits 10 ms and checks again to cover a short-lived
process exiting between the detail error and proof. It is omitted only when a
successful query proves the PID absent, or returns the exact expected
PID/birth identity in zombie state. A persistent live process, reused PID,
short metadata reply, or denied metadata check still fails closed with exit
89. Denial diagnostics retain the original operation/errno and record the
probe count and final proof outcome. This does not make a live protected
process measurable or authorize ignoring denied RSS.

The denial policy has a deterministic fixture that exercises live-then-exit,
live-then-zombie, persistent live denial, PID reuse, unknown proof, and
immediate authoritative absence/zombie cases:

```sh
cc -std=c11 -Wall -Wextra -Werror \
  scripts/resource/macos-observer-denial-policy-test.c \
  -o /tmp/macos-observer-denial-policy-test
/tmp/macos-observer-denial-policy-test
```
Denial diagnostics also record bounded, whitespace-sanitized kernel command
name, parent/group/session IDs and effective/real UID. On detail EOF the
supervisor records its expected root/session, retained/current group anchor
identities, and the selected snapshot's ancestry (cycle checked, at most 32
rows). These are failure diagnostics, not a change to ownership selection or
permission handling. A failed `getsid` in the diagnostic is recorded as -1.

### FreeBSD ownership across PTY sessions

On FreeBSD, the pinned session helper has a persistent `--reaper-owner` mode.
It acquires kernel reaper ownership before forking the blocked workload. The
Perl guard retains RSS limits, timeout/grace policy and receipts; the native
owner supplies bounded process metadata and kernel descendant cleanup. Its
private control descriptors are closed in the payload before exec.

`containment_scope=freebsd-reaper-descendants` identifies this boundary. A PTY
child may create a new session while remaining owned. Session changes are
counted in `cross_session_owned_peak`; the owner must retain its admitted
session and birth identity. Sampling recursively includes nested reapers, uses
native microsecond birth identities and rejects incomplete metadata. Cleanup
uses `PROC_REAP_KILL` on the live owner, never cached descendant PIDs.

Control EOF, parent death and caught signals request native cleanup. Owner exit
alone does not prove cleanup. A killed/unresponsive owner produces unverified
quiescence and a nonzero result. Kernel syscalls may themselves stall; userspace
observation deadlines cannot turn that condition into verified cleanup. This
is resource supervision, not a sandbox against malicious privileged processes.
See [the bounded protocol](freebsd-reaper-protocol.md). The focused regression
harness requires FreeBSD and a real original-pane test command; missing that
test is reported `NOT_RUN`, never a complete qualification PASS.

Sampling failure, malformed output, or (under the default enforced observation
policy) a sample exceeding its observation budget causes exit 89. The default is five seconds on FreeBSD and one second
elsewhere. `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_MS` explicitly selects a
budget from 1000 through 60000 milliseconds on every platform; invalid values
fail closed. This changes the allowed observation duration, not the RSS cap
or 100 ms target cadence. Scheduling uses the remaining
interval budget, rather than adding a full sleep after measurement. Scheduler
delays are reported as `sample_gap_max_ms`; this is not a real-time guarantee.
Receipts also report `observation_budget_ms`, `sample_duration_max_ms` for
completed observations (including cleanup), and `sample_overruns` for those
exceeding the target cadence. No extra cadence sleep follows a slow sample.

RSS breach returns 88; timeout returns 124; observed session escape returns
90; installation, helper integrity or measurement failure returns 89.
Ordinary child status propagates.
Timeouts retain TERM and the supplied grace period, then force cleanup. RSS
breaches freeze observed members/groups immediately, rediscover descendants,
and kill repeatedly until three samples show no live observed members.
Observed escaped groups remain tracked after their leader exits, capturing
children forked between measurement and termination. Startup and each retry
produce independent receipts; Stage 2 archives the first receipt with its
before-cache-retry log. Phase verification receipts remain under its TMPDIR.

## Scope and limits

**This is emergency monitoring and sampled evidence, not a kernel memory
limit or a strict whole-tree containment guarantee.** A process can fork,
change session, and become reparented entirely between samples. Such an
unobserved process cannot be recovered portably from later `ps` ancestry.
Independent review reproduced this with an immediately exiting parent and
an escaped child. Supported launch paths now preserve the inherited session
contract and the guard rejects observed SID changes. This is detection and
cooperative launch admission, not OS enforcement against every `setsid()`
syscall. It requires binaries built from the updated process-launch sources;
old prebuilt Simple binaries can still create new sessions and be rejected.

`quiescent=1` means the observed descendants and retained process groups are
empty. It does not establish absence of all possible escaped descendants.
Receipts explicitly include `containment_scope=observed-descendants-and-process-groups`
and `hard_memory_limit=0`. The direct child remains unreaped until signaling
ends, anchoring the root process group against PID reuse. Escaped group signals
require a fresh, matching leader identity; other observed descendants are
signaled individually after validation. On Darwin, cleanup takes fresh sysctl
metadata snapshots without RSS or session-detail queries, so a persistent
detail permission failure still permits validated STOP/KILL of retained groups
and their descendants, including after the root dies. The failed measurement
still returns 89; successful cleanup may record `quiescent=1`. If metadata
itself remains unavailable, cleanup kills only the anchored root group because
cached escaped identities cannot be validated; it returns 89 and records
`quiescent=0`. A configured threshold also permits growth between samples.
Strict host protection needs an independently admitted OS containment mechanism
(for example, a kernel-enforced aggregate limit), not this receipt alone.

## Verification

The unit fixtures cover below/above cap, observed escaped groups, concurrent
forking, orphan cleanup, startup refusal, sampling failure while running,
invalid limits, preserved stdin, timeout/grace, retry receipt preservation,
PID/PGID reuse, retention of the root identity sentinel, installation failure,
helper replacement, SID evidence, nested groups, and reserved-name attacks.
Existing phase command-owner and Stage 1 native authority tests passed on
macOS arm64. The latter now canonicalizes its temporary path to account for
macOS `/var` versus `/private/var` aliases.

A 3,500-function `cc -O2 -c` fixture measured 4.810 s median without the guard
and 4.817 s with the initial 100 ms sampler (three runs each, +0.13%). This
is a historical **pre-helper** baseline, not integrated performance evidence.
An interleaved run after helper integration measured 2.0245 s plain versus
2.4075 s guarded (three each, **+18.9%**, approximately 383 ms per invocation).
The receipt recorded peak 296,320 KiB and 40 authoritative SID observations.
This is a material regression on that short native workload and is recorded in
`doc/08_tracking/bugs/bootstrap_rss_guard_helper_startup_overhead_20260921.md`.
No Simple bootstrap performance gate is claimed.

The 2026-09-22 native observer check measured 8.836 s plain versus 10.281 s
guarded median across three interleaved 3,500-function compilations on this
loaded host (+16.36%, including both helper builds/admission). The final receipt
had 96 samples, maximum sample duration 18.98 ms, maximum start gap 113.41 ms,
zero sample overruns, zero observer restarts/errors, and peak 308,208 KiB. This
does not resolve the invocation startup overhead report or establish bootstrap
performance. The measurement covers the native syscall backend while protocol
failure handling was being tightened; it is not an immutable release benchmark.

An integration attempt subsequently encountered an unresolved native detail
EOF before compiler work. The observer now logs syscall/short-read operation,
PID, return size and errno, or expected/actual birth identity; the supervisor
includes the requested PID/identity on EOF. This diagnostic-only change keeps
the same fail-closed policy. Deterministic syscall/exit-transition tests pass,
but the observed bootstrap EOF has not been reproduced or behaviorally fixed.

## Delivery state

Focused native cap/escape/fork/orphan/stdin, PID identity, session admission and
tampering, timeout/grace, slow/hung observer and protocol checks are recorded in
`doc/08_tracking/bugs/macos_watchdog_hostwide_ps_timeout_20260922.md`. No bootstrap
retry was run after its three-cycle limit. Source-matched bootstrap verification
remains required before claiming the original build failure resolved end to end.

The bootstrap Rust seed test runner suppresses its detached global kill monitor only
when the inherited managed session authority is valid: current/live-root SID,
same-owner regular no-symlink read-only admission, and pinned helper digest.
The process-tree guard remains enforcing; malformed or missing authority retains
ordinary monitor behavior. This applies only to bootstrap seed test dispatch.

## Completed observation budget overruns in monitor mode

A completed, validated sample exceeding its observation budget still fails with
exit 89 in enforce mode. Monitor mode continues with a warning emitted once,
`sample_budget_exceeded` counting overruns and `measurement_budget_complete=0`
qualifying the measured peak as incomplete budget evidence. The counter includes
cleanup samples. This does not relax missing/malformed observation failures,
observer protocol deadlines, identity/session validation, explicit timeout or
cancellation, or cleanup. No retries or additional sleeps are introduced.
Regression: `test/01_unit/scripts/process_tree_rss_monitor_budget_test.shs`;
defect: https://github.com/ormastes/simple/issues/3002.


### Optional Darwin charged-footprint supplement

RSS excludes compressed/swapped accounting that can dominate a native worker.
Darwin callers may explicitly add `--max-phys-footprint-kib=N`, or export
`SIMPLE_BOOTSTRAP_PROCESS_TREE_PHYS_FOOTPRINT_CAP_KIB=N` to the canonical
transcribed owner. Unset/zero retains the existing RSS policy and legacy observer
protocol. Positive values require Darwin and current `ri_phys_footprint` from
`proc_pid_rusage`; observation failure refuses execution rather than substituting
RSS or zero. The facade forwards an explicit option, so an older watchdog refuses
an unsupported request instead of silently ignoring a new environment variable.

The supplement sums current values from the same selected live process tree as
RSS, within the existing bounded, sequential observation window. It is sampled
protection, not an atomic snapshot or a kernel hard limit. `peak_phys_footprint_kib`
is the maximum observed current tree sum; `peak_single_phys_footprint_kib` is the
maximum observed single-process current value. Neither uses or sums per-process
lifetime peaks. RSS fields retain their original meaning and threshold. A footprint
breach reports `phys-footprint-cap-exceeded` (exit88), including during timeout
TERM drain and when RSS is monitored. Missing live measurements fail closed (89).
Receipts identify the additional metric/cap separately and report unavailable
rather than zero when no complete measurement exists.

Future owners must bind the new facade/watchdog/observer source and binary hashes,
require the footprint receipt fields and retain source/producer/runtime admission.
An environment variable alone does not upgrade old frozen helpers. Never mutate
an active/frozen guard; deploy reviewed changes in a new payload/owner transaction.
The small `scripts/test/test-darwin-footprint-guard.py --output FRESH_DIRECTORY`
fixture builds only standard C policy helpers, not the compiler or runtime.

RSS and charged footprint are different accounting measures, not strict bounds
for one another. Choose an explicit footprint cap from healthy phase measurements
and host reserve; do not automatically reuse an RSS cap's numeric value.
