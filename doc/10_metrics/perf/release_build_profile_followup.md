# Release build profiling follow-up

The full-matrix Hello profile measures subprocess elapsed time with a monotonic clock. It records peak child RSS in KiB and requires the Simple output to execute successfully and print the expected message. Phase rows contain the first and last trace markers relative to their producer's clock. They cannot account for whole-build wall time until the traces share an invocation clock and actual span boundaries.

The measurement change passed WSL shell syntax and focused runner checks for child exit status, launch errors, LF and CRLF, split output, and trace markers. Windows Git Bash parsed the script and ran its help route. The Windows Hello profile was unavailable at that point. The runner reports the same limitation when Python is absent. The existing SPipe peer budgets and admission classes are unchanged.

## Diagnostic pilot

The pilot used WSL Linux x86-64 and private RAM-backed checkout, output, and cache directories. The pinned Cranelift compiler came from revision 21e97c6330dab128fcd8e3716746bdba186857f1. Its SHA-256 was 7ac04df8c68871b413b06e8729a3f5bd395539997b53aa789efbdc58da5be7a9. It was a provisional seed-native rung 1 producer with admission none. Go 1.27.4 used module mode and cgo disabled and GOMAXPROCS=2.

Three distinct tracked Hello World fixtures and a seed fixture were created before warming. The seed used a different message. The Simple run used entry closure, the default prod profile, core-c-bootstrap, Cranelift, and two requested threads. Go used action logging. The timed command used GNU time. Each reported output was executed outside that timer and its exit status and message were checked.

Two preliminary attempts were excluded. The first hit a read-only worker spool directory. The second completed a worker link but failed to publish the native no-op receipt under the read-only user cache. The pilot used an isolated mount namespace with writable spool and cache directories. Admission controls stayed enabled.

| Producer | Scenario | Fixture | Wall seconds | Peak RSS KiB |
|---|---|---|---:|---:|
| simple | warmup | seed | 71.19 | 240312 |
| go | warmup | seed | 8.88 | 255884 |
| simple | cold-target | hello1 | 39.41 | 240368 |
| go | cold-target | hello1 | 0.31 | 61056 |
| simple | exact-warm | hello1 | 39.14 | 238692 |
| go | exact-warm | hello1 | 0.13 | 18524 |
| go | cold-target | hello2 | 0.32 | 60860 |
| simple | cold-target | hello2 | 40.09 | 240472 |
| simple | exact-warm | hello2 | 39.98 | 240148 |
| go | exact-warm | hello2 | 0.13 | 18464 |
| simple | cold-target | hello3 | 40.04 | 241572 |
| go | cold-target | hello3 | 0.32 | 59072 |
| simple | exact-warm | hello3 | 40.36 | 239092 |
| go | exact-warm | hello3 | 0.13 | 19164 |

The cold-target medians were 40.04 s for Simple and 0.32 s for Go.
The exact-warm medians were 39.98 s for Simple and 0.13 s for Go.

Go compiled only the project and linked on each fresh target. Its repeats invoked neither tool. Simple reported one rebuilt project unit and a relink on every invocation after warm-up, including exact repeats. Its first repeat reported a frontend cache hit and six inventory decode sequences. The worker link itself took 308 ms on the first cold target and 302 ms on its repeat. The remaining wall time is unattributed. Simple runtime-object reuse lacked an independent action count and remains unverified.

The Simple repeat missed the final-artifact reuse observed in the published baseline. These three diagnostic pairs establish the action difference and do not qualify as a baseline reproduction or a performance selection. Candidate ranking, full phase attribution, and an uninstrumented comparison remain open. Raw action logs and timing files were retained under the private WSL pilot directory during the run.

## Platform verification

| Host | Evidence to collect |
|---|---|
| Linux x86-64 | Run the matrix with a current admitted compiler, collect the process census, and pass the SPipe compile-pipeline peer specification. Explain the repeat miss before using the pilot for comparison. |
| Linux AArch64 | Run the same compiler, receipt, and executable checks on a native AArch64 host. Record its own runtime, linker, and cache identities. |
| Windows x86-64 and AArch64 | Exercise the native compiler with Git Bash and a Windows-native process timer and census. Verify the executable oracle, unchanged warm input, and junction retarget invalidation. The x86-64 timer now has native host coverage. The AArch64 compiler profile remains unavailable. |
| macOS x86-64 and AArch64 | Exercise the runner on each native target, confirm the RSS units, and collect a native process census when strace is absent. Check executable and cache publication. |
| FreeBSD | Run the existing FreeBSD QEMU bootstrap smoke check, then run the matrix and the SPipe peer spec with a qualified guest compiler and a supported process census. |

The release-head Phase Ladder run checked during this investigation was cancelled. The full SPipe peer gate still requires a current qualified producer and a matching receipt. This follow-up changes measurement only.

## Per-file worker routing experiment

Status is BENCHMARKED for the pinned provisional producer. Release selection remains open.

The tracked fixture checkout was 6cc714e13b8630958501048f7ca643f0c61ea158. The compiler, backend, runtime bundle,
target profile, host and requested threads matched the earlier WSL pilot. The pool opt-out
set SIMPLE_FILE_WORKERS=0. The default variant left it unset. Each variant used separate
project, final-artifact and user caches, and started with a copy of the same warmed runtime
cache. Each ran a different-message seed before the three measured fixtures. The first
and third pairs ran the default first. The second ran the opt-out first. A monotonic
subprocess timer measured the build, and the emitted binary was executed outside the timer.

| Fixture | Route | Scenario | Wall seconds | Peak RSS KiB | Worker link ms |
|---|---|---|---:|---:|---:|
| hello1 | Default pool | cold-target | 40.178389 | 241476 | 295 |
| hello1 | Default pool | exact-repeat | 41.337125 | 239616 | 313 |
| hello1 | Pool opt-out | cold-target | 14.311089 | 247712 | 290 |
| hello1 | Pool opt-out | exact-repeat | 4.149341 | 222428 | Skipped |
| hello2 | Default pool | cold-target | 39.310209 | 241436 | 309 |
| hello2 | Default pool | exact-repeat | 39.217513 | 239084 | 302 |
| hello2 | Pool opt-out | cold-target | 15.153638 | 248428 | 341 |
| hello2 | Pool opt-out | exact-repeat | 4.347949 | 221800 | Skipped |
| hello3 | Default pool | cold-target | 38.698272 | 241624 | 304 |
| hello3 | Default pool | exact-repeat | 40.779263 | 239500 | 300 |
| hello3 | Pool opt-out | cold-target | 16.112416 | 248824 | 306 |
| hello3 | Pool opt-out | exact-repeat | 4.044757 | 221624 | Skipped |

The cold-target medians were 39.31 s with the pool and 15.15 s with the opt-out.
The exact-repeat medians were 40.78 s and 4.15 s, respectively.
Every cold build emitted a project object and linked. The default rebuilt and relinked
every repeat. The opt-out restored the exact executable and skipped the worker every time.
Peak process RSS rose on cold targets with the opt-out and fell on exact repeats.
These samples screen the routing hypothesis. They do not establish p95 behavior,
independently confirm runtime dependency reuse, or isolate compiler work from setup.

A separate correctness check reused the first opt-out target's cache and output path. Editing the tracked message without changing the file's length or modification timestamp forced a rebuild and link. The new executable printed the edited message and exited zero.

Before changing routing defaults, qualify the policy using an admitted release producer, a tracked one-module closure, and a multi-module closure. Preserve explicit worker settings and leave incomplete closure evidence on the existing route. Run the bootstrap pure native build routing, capsule shard wiring, source authority roots, and native warm receipt SPipe specs on the selected compiler. Repeat the phase/action comparison separately on each supported host.

## Native Windows Hello timing

The full-matrix runner now profiles native Windows x86-64 Hello builds with the same compiler target and toolchain settings as its compile rows. The process timer preserves the compiler's exit code and merged output, records monotonic wall time, and collects peak working set from the actual Windows child. It reports RSS as unavailable if Windows cannot supply the counter. The runner checks the Simple and C executables before marking their profile rows complete.

The shared timer checks passed on native Windows x86-64 and WSL Linux. They start a real child and check process status, ordered stdout and stderr, arguments and paths containing spaces, peak RSS, and launch failure. Run them on other hosts with this command.

    python3 scripts/check/tests/test_profile_build_process.py

A native Windows clang compile also passed through the matrix timer. The emitted executable printed the expected message and exited zero. This was a timer smoke test. The local Windows Simple compiler reached SCV admission and returned compile-event-root-create-failed in the WSL-backed smoke checkout. Native Windows Simple build performance still needs a qualified compiler and a supported checkout. The Windows process census and native AArch64 compiler profile remain open.

## Two-module routing control

The pinned provisional compiler for the earlier WSL pilot built a separate tracked entry with a relative import from checkout 8c2e2d822a24f331a5f846d3275aad790fe8a792. A seed used the same imported module and printed a different message. Each route had private project and final-artifact caches and a copy of the earlier runtime cache. The cold target and exact repeat both ran their emitted executables. The following values are one screening pair and its warm-up runs.

| Route | Scenario | Wall seconds | Peak RSS KiB |
|---|---|---:|---:|
| Default pool | warmup | 113.361536 | 650076 |
| Default pool | cold-target | 42.085834 | 242844 |
| Default pool | exact-repeat | 41.266371 | 241220 |
| Pool opt-out | warmup | 48.442211 | 247596 |
| Pool opt-out | cold-target | 15.189268 | 247824 |
| Pool opt-out | exact-repeat | 4.709650 | 222924 |

The cold logs selected two source files for both routes. Each built both project units and linked. The default rebuilt both units and relinked the exact repeat. The opt-out restored the executable and skipped the worker. Runtime dependency reuse was not independently measured. These results add a multi-module control for the candidate and do not qualify a wider automatic cutoff.

## Process census evidence

The matrix retains the diagnostic build log and individual process traces in the artifact directory. It counts successful execve calls, including the traced root process. A failed diagnostic invocation or missing exec records makes the receipt census unavailable. Run the focused Linux test with strace installed or pass its executable as the first argument.

    sh scripts/check/tests/test_profile_build_children.shs

The Linux test counted two actual Python launches and excluded a failed execve. Its negative controls preserved the existing census after a failed diagnostic command and an invocation that produced no traces.

A separate traced two-module repeat captured 94 successful execs with the default pool and 9 with the opt-out. The compiler image launched 16 times and once, respectively. The default also launched clang four times. Each route made two Git status calls and one ls-files call. The sums of Git process durations were 10.453796 s and 10.785402 s under tracing. These are per-process diagnostic durations. The uninstrumented latency samples are in the preceding table. Raw per-PID logs and Git Trace2 events were retained in the WSL experiment directory.

## Go compiler and linker diagnostic

Go 1.27.4 ran on WSL Linux x86-64 with cgo and module mode disabled, a local
toolchain, and GOMAXPROCS=2. The Go command SHA-256 was
de0ae3e082ce7599eae4fb69fa2ef1e43b8f31ffd3fce62cdf81930aa9005050.
The tracked fixture checkout was 9247701ed34960aaac564e93d78f0c97778052dc,
based on release snapshot f47ed73a8d1822e14f85230033fcccee512763e2.

A different-message seed warmed the private Go cache. One fresh Hello target
used Go's tool-execution hook to time the actual compile and link processes
with a monotonic clock. It ran only one compile action for hello2.go and one
link. Its executable ran successfully and printed Hello, world!

| Tool | Start ns | End ns | Wall ms | Declared input files | Input bytes | Output bytes |
|---|---:|---:|---:|---:|---:|---:|
| compile | 15043985046469 | 15044005991670 | 20.945 | 4 | 13671849 | 18066 |
| link | 15044127551472 | 15044303813476 | 176.262 | 60 | 31091456 | 2363228 |

- Go link binary SHA-256 e2248a29fbbf15dac1fe72c9d646776dbcd38c9813b78182fe01a4a47f3299c3
- Go compile binary SHA-256 40307e5f5c65a4b4220bbf35dbe014348780589ea2964003f0bf318fa14640e1

The instrumented parent invocation took 835512 microseconds with 60408 KiB peak RSS. The inputs include the import configuration and the archives it names. The diagnostic retained both commands, their working directories, import configurations, and the Go work tree. A separate exact repeat of hello1.go invoked neither compile nor link and returned a runnable executable. The ordinary latency comparison uses separate uninstrumented runs.

A separate replay of both retained child commands used isolated output paths. Its executable printed the expected message and exited zero.

The matrix exposes this diagnostic directly. Supply a new output directory
and two distinct tracked Go files in the same checkout. The seed prints
Warm dependency seed and the target prints Hello, world! Each message has
a trailing newline.

    sh scripts/check/profile-cross-language-full-matrix.shs \
        --go-action-profile OUT_DIR SEED.go HELLO.go

The diagnostic keeps Go's work tree, both executable outputs, and per-action
SDN receipts with the tool, timestamps, arguments, working directory, and
declared input sizes. It requires one compile and one link on the fresh
target and zero of each on the exact repeat. The ordinary matrix and its
SPipe peer receipts use their existing measurement route.

The WSL Linux check used an output path containing spaces and passed the
executable oracles and action counts. The retained commands replayed with
new output paths. The diagnostic also refused an existing output directory
and an untracked target before building. Native Windows execution of this
Go diagnostic remains a separate platform check.
