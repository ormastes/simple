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

## Matched Linux x64 routing finalist

On 2026-12-01, the routing experiment in [PR #13282](https://github.com/ormastes/simple/pull/13282) completed 30 paired target-cold builds and 30 paired exact repeats. Both producers are provisional rung 1, seed-native, with release admission `none`.

| Producer | Source revision | Binary SHA-256 |
|---|---|---|
| [Baseline](https://github.com/ormastes/simple/actions/runs/46587091606) | `f47ed73a8d1822e14f85230033fcccee512763e2` | `abc3d48287bf3d095c1909fda9e9fa7103110e3a2b882900b835b9d9ce356174` |
| [Candidate](https://github.com/ormastes/simple/actions/runs/46587091670) | `ed09a1b0e6baab34d6084198e8db7b8cd4830349` | `dad03e8bdb34b4fe0893a385fd9acca250115c11c17e11336d093f0402fbcce8` |

| Whole invocation | Baseline median and range (s) | Candidate median and range (s) | Median paired reduction (95% interval) | Max RSS baseline / candidate (MiB) |
|---|---:|---:|---:|---:|
| Target cold, dependencies warm | 17.837 (16.723 to 18.619) | 8.439 (7.649 to 9.902) | 52.78% (52.28% to 53.51%) | 188.0 / 184.5 |
| Exact repeat | 17.830 (16.833 to 18.788) | 4.837 (4.513 to 6.246) | 72.94% (72.40% to 73.32%) | 188.0 / 184.0 |

Both intervals support the 5% local whole-build improvement gate. Each percentage uses `1 - candidate / baseline` within the pair. The percentile bootstrap resampled 10,000 times within the three observed sessions. The intervals describe this host and workload. Peak RSS is the Linux child-process resource high-water mark. Aggregate process-tree peak memory and tail latency remain unqualified.

The fixture adds 30 tracked single-file Hello targets at revision `23f65efd2ce92155959470c87d0b7ef6b4cfd52f` before either producer warms inventory or dependencies. Three test sessions each used a new user, project, runtime and temporary cache per producer. Each session warmed a distinct target with the same dependency configuration, then used alternating baseline/candidate order for both cold and repeat measurements. The host was WSL2 x86-64 with kernel 6.18.58.1, tmpfs for inputs and caches, two requested threads, Cranelift, the core-c-bootstrap runtime bundle, and the default target profile. The production memory reserve stayed enabled. The runner recorded `/proc/loadavg` before and after each pair. The table includes every sample.

All 60 target-cold invocations compiled and linked the project. Each emitted executable printed the expected message and exited successfully. The baseline used the file worker pool on all cold builds. The candidate skipped the pool and restored the output with its worker skipped in all 30 repeats. Runtime object and archive snapshots matched their respective warm seed state on each cold run. The earlier executable pilot also covered the multi-module and explicitly requested pool controls and a same-size edit with the mtime preserved.

State **BENCHMARKED** for the candidate named in the table. The revised candidate head, additional platforms, and standalone SPipe checks require separate evidence. The compile/link stage comparison with Go and the equivalent-source-consistency comparison remain open.

### Raw matched samples

Times are seconds. RSS columns are KiB. `B` denotes baseline and `C` candidate.

| Session | Target | First | B cold | C cold | B repeat | C repeat | B cold RSS | C cold RSS | B repeat RSS | C repeat RSS |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | finalist01 | baseline | 18.490175 | 9.901720 | 18.164430 | 4.915781 | 191100 | 187676 | 191348 | 188252 |
| 1 | finalist02 | candidate | 17.805038 | 8.421515 | 17.959181 | 4.734698 | 191960 | 187580 | 192536 | 187140 |
| 1 | finalist03 | baseline | 17.510088 | 8.215885 | 17.776234 | 4.901899 | 191540 | 188288 | 191468 | 187992 |
| 1 | finalist04 | candidate | 17.509433 | 8.317014 | 17.388857 | 4.780649 | 191236 | 187684 | 192128 | 188292 |
| 1 | finalist05 | baseline | 17.714869 | 8.014679 | 17.641362 | 4.866973 | 191956 | 187100 | 192036 | 188176 |
| 1 | finalist06 | candidate | 17.822139 | 8.315671 | 17.625417 | 4.945976 | 190700 | 187608 | 191504 | 187496 |
| 1 | finalist07 | baseline | 18.283598 | 8.711671 | 17.704915 | 4.902137 | 191848 | 187248 | 191496 | 187112 |
| 1 | finalist08 | candidate | 18.156376 | 9.770705 | 18.721018 | 6.246455 | 191544 | 188068 | 192188 | 188284 |
| 1 | finalist09 | baseline | 18.271337 | 8.511889 | 18.620870 | 4.839248 | 192112 | 188712 | 190412 | 188036 |
| 1 | finalist10 | candidate | 18.618577 | 8.637294 | 18.187940 | 4.908217 | 191816 | 187552 | 192184 | 187564 |
| 2 | finalist11 | baseline | 18.614751 | 9.003931 | 17.835141 | 5.037100 | 192092 | 187564 | 191668 | 187456 |
| 2 | finalist12 | candidate | 18.418728 | 8.283970 | 18.482997 | 5.105132 | 191676 | 187180 | 192136 | 187572 |
| 2 | finalist13 | baseline | 17.467635 | 8.692615 | 18.306606 | 4.635193 | 192256 | 186872 | 192116 | 188364 |
| 2 | finalist14 | candidate | 18.169438 | 8.564831 | 17.669342 | 5.031323 | 192196 | 188232 | 192252 | 187628 |
| 2 | finalist15 | baseline | 18.028462 | 8.696482 | 18.788407 | 4.932495 | 191952 | 187468 | 192116 | 186788 |
| 2 | finalist16 | candidate | 18.270665 | 8.398987 | 18.276364 | 4.825920 | 192152 | 186756 | 192048 | 187632 |
| 2 | finalist17 | baseline | 17.785746 | 8.662185 | 18.525713 | 4.757229 | 190216 | 187140 | 191360 | 187520 |
| 2 | finalist18 | candidate | 18.084400 | 8.596108 | 18.381099 | 5.094026 | 192528 | 186432 | 190224 | 187500 |
| 2 | finalist19 | baseline | 18.239288 | 8.086326 | 17.669750 | 4.562578 | 190624 | 188072 | 192036 | 186960 |
| 2 | finalist20 | candidate | 18.117608 | 7.961966 | 17.825107 | 4.827927 | 192108 | 187568 | 191520 | 186880 |
| 3 | finalist21 | baseline | 17.957276 | 8.417946 | 18.329827 | 4.880981 | 190320 | 188300 | 192168 | 188380 |
| 3 | finalist22 | candidate | 17.836282 | 8.524369 | 17.259477 | 4.835412 | 192264 | 188892 | 190744 | 187032 |
| 3 | finalist23 | baseline | 17.472407 | 7.868550 | 16.833443 | 4.799746 | 191864 | 187804 | 190920 | 186648 |
| 3 | finalist24 | candidate | 17.482643 | 8.457246 | 17.295675 | 4.513005 | 191536 | 187536 | 192196 | 186912 |
| 3 | finalist25 | baseline | 17.534100 | 7.883534 | 17.054045 | 4.975625 | 191936 | 188352 | 192016 | 187248 |
| 3 | finalist26 | candidate | 17.087856 | 8.576319 | 17.507426 | 4.679691 | 191284 | 186936 | 192068 | 187540 |
| 3 | finalist27 | baseline | 17.444888 | 8.255290 | 17.455357 | 4.694314 | 191628 | 188336 | 191592 | 188464 |
| 3 | finalist28 | candidate | 17.502316 | 7.923677 | 17.974303 | 4.822023 | 192048 | 187076 | 191776 | 187532 |
| 3 | finalist29 | baseline | 17.836764 | 8.585454 | 18.175827 | 4.794493 | 191312 | 188340 | 191500 | 187280 |
| 3 | finalist30 | candidate | 16.723075 | 7.649242 | 17.142662 | 4.637774 | 191244 | 187580 | 192012 | 187404 |

## Go ordinary builds and Linux linker replay

The same WSL2 x64 host ran three later Go sessions with 10 tracked Hello targets per session. The pinned producer was Go 1.27.4 (SHA-256 `de0ae3e082ce7599eae4fb69fa2ef1e43b8f31ffd3fce62cdf81930aa9005050`) and the fixture was `8214d676e0c0168f27862fa44f732bcd229f7434`. Each new tmpfs cache warmed dependencies by building a distinct seed. Both workload series requested two threads. Go ran with `GOMAXPROCS=2`, `CGO_ENABLED=0`, module mode off and `-buildvcs=false`.

| Whole invocation | Go median and range (s) | Go max RSS (MiB) | Earlier Simple routing candidate median (s) |
|---|---:|---:|---:|
| Target cold, dependencies warm | 0.489 (0.453 to 0.582) | 61.5 | 8.439 |
| Exact repeat | 0.310 (0.289 to 0.385) | 19.3 | 4.837 |

All ordinary Go invocations ran the resulting executable. Each cold target produced previously unseen compile and link action IDs in its session, and each repeat kept the same build ID. In a separate action diagnostic of the same fixture, the cold target compiled once and linked once. The repeat performed zero compile and link actions.

| Go diagnostic child | Elapsed (ms) | Output bytes |
|---|---:|---:|
| `compile` | 19.125 | 18,098 |
| `link` | 142.120 | 2,363,380 |

The ordinary measurements came from sequential series on a shared host, so this table describes the observed gap without paired cross-language uncertainty. Go used the tracked working tree and Simple used SCV admission. The equivalent-source-consistency comparison remains open.

The separate linker replay reused the tracked Simple `hello2` pilot's retained project object, cached startup object, runtime archive and exact LLD options. LLD reproduced the retained executable byte for byte before timing began. Both engines produced runnable Hello executables with their recorded inputs intact. Mold and LLD accepted the same options including `--icf=all`. GNU ld lacks that option and remains outside this matched replay.

| Replay engine | Median of three (ms) | Max RSS (KiB) | Executable size (bytes) |
|---|---:|---:|---:|
| Ubuntu LLD 18.1.3 | 41.343 | 62,088 | 19,432 |
| mold 2.30.0 | 25.895 | 11,200 | 41,584 |

Mold led each replay pair on latency and used less memory, while LLD emitted the smaller executable. State **BENCHMARKED** for this replay pilot. Production route, other workloads, and target qualification are still open.

### Raw replay observations

| Pair | Engine | Elapsed (us) | RSS (KiB) | Executable bytes |
|---:|---|---:|---:|---:|
| 1 | lld | 41251 | 62088 | 19432 |
| 1 | mold | 25895 | 11112 | 41584 |
| 2 | mold | 25910 | 11200 | 41584 |
| 2 | lld | 41883 | 60892 | 19432 |
| 3 | lld | 41343 | 60784 | 19432 |
| 3 | mold | 23447 | 11112 | 41584 |

### Raw ordinary Go observations

| Session | Target | Cold (s) | Repeat (s) | Cold RSS (KiB) | Repeat RSS (KiB) |
|---:|---|---:|---:|---:|---:|
| 1 | finalist01 | 0.470130 | 0.293277 | 61668 | 17888 |
| 1 | finalist02 | 0.465114 | 0.289107 | 61708 | 19168 |
| 1 | finalist03 | 0.460808 | 0.315553 | 62948 | 17888 |
| 1 | finalist04 | 0.495499 | 0.306570 | 60952 | 18528 |
| 1 | finalist05 | 0.460249 | 0.304080 | 62340 | 17888 |
| 1 | finalist06 | 0.494149 | 0.313076 | 62360 | 17888 |
| 1 | finalist07 | 0.477607 | 0.316545 | 62336 | 18528 |
| 1 | finalist08 | 0.498189 | 0.320196 | 60464 | 17128 |
| 1 | finalist09 | 0.501606 | 0.294792 | 61568 | 18468 |
| 1 | finalist10 | 0.487277 | 0.295220 | 60464 | 17888 |
| 2 | finalist11 | 0.487709 | 0.325432 | 59664 | 19168 |
| 2 | finalist12 | 0.458628 | 0.305837 | 61076 | 17828 |
| 2 | finalist13 | 0.467347 | 0.300866 | 61672 | 18528 |
| 2 | finalist14 | 0.483318 | 0.310032 | 61144 | 17768 |
| 2 | finalist15 | 0.477991 | 0.300777 | 60360 | 17888 |
| 2 | finalist16 | 0.453338 | 0.297832 | 60488 | 19808 |
| 2 | finalist17 | 0.469590 | 0.290993 | 61680 | 19168 |
| 2 | finalist18 | 0.469906 | 0.298527 | 61144 | 18528 |
| 2 | finalist19 | 0.499362 | 0.309742 | 61740 | 17248 |
| 2 | finalist20 | 0.511893 | 0.337699 | 60468 | 17828 |
| 3 | finalist21 | 0.476015 | 0.303321 | 61148 | 18528 |
| 3 | finalist22 | 0.490801 | 0.307212 | 59232 | 18528 |
| 3 | finalist23 | 0.496360 | 0.315754 | 62396 | 17888 |
| 3 | finalist24 | 0.522761 | 0.385277 | 62312 | 18528 |
| 3 | finalist25 | 0.518542 | 0.379549 | 59660 | 19168 |
| 3 | finalist26 | 0.528555 | 0.366566 | 62412 | 17248 |
| 3 | finalist27 | 0.582440 | 0.370192 | 59348 | 18468 |
| 3 | finalist28 | 0.530800 | 0.340350 | 59740 | 17888 |
| 3 | finalist29 | 0.535241 | 0.378965 | 61864 | 17828 |
| 3 | finalist30 | 0.551049 | 0.373297 | 62236 | 18528 |

## Frozen committed input pilot

Go 1.27.4 built from an archive of tracked fixture revision `8214d676e0c0168f27862fa44f732bcd229f7434`. The runner compared the extracted tree with the source manifest and mounted it read-only in a private build namespace. A separate write test failed with `Read-only file system`. The archive contains the clean committed fixture. Dirty working-tree capture and filesystem-watcher semantics remain outside this pilot.

Two isolated Go caches warmed the same dependencies with the distinct seed target. The prepared-input arm charged its capture separately and included read-only namespace startup in the timed build. The capture-included arm started timing before archive creation, extraction and digest checks. Each cold target had a distinct compile and link action ID in its cache, and every executable printed the expected output and exited successfully. The WSL2 x64 host and tmpfs storage were the same as the ordinary Go series.

| Frozen Go arm | Seed preparation (ms) | Cold median (ms) | Cold samples |
|---|---:|---:|---:|
| Prepared input | 29.388 | 404.274 | 3 |
| Capture included | 29.007 | 424.869 | 3 |


| Target | Prepared (ms) | Capture included (ms) | Prepared RSS (KiB) | Capture included RSS (KiB) |
|---|---:|---:|---:|---:|
| finalist01 | 412.308 | 424.869 | 11112 | 11148 |
| finalist02 | 404.274 | 437.086 | 11152 | 11188 |
| finalist03 | 401.346 | 412.496 | 11172 | 11236 |


The Simple inventory timing attempt stopped before the seed build with 23,880 MiB available against the 24,576 MiB memory reserve. Equal-guarantee Go and Simple comparison remains open. The three Go pairs qualify the measurement boundary for this clean fixture.

## Revised routing and platform qualification

The revised routing binary from source revision `15d1cf0ad294341f2608e71cf3ca20605f0481d1` differed from the 30-pair Linux producer. Its own matched pilot passed the single-file route, multi-module pool, explicit pool, exact artifact restore and same-size source-edit checks. Across three pairs, cold median was 18.784 s baseline and 8.509 s candidate. Exact repeat was 18.120 s baseline and 4.866 s candidate. The revised Linux result uses a separate 30-pair cohort. The memory refusal remains in its original logs.

The [Linux and Windows build](https://github.com/ormastes/simple/actions/runs/46596553114) produced verified x64 images and completed their CI smoke. The Windows executable also started locally on NTFS. The scoped Windows native-build acceptance check remains pending.

The [other platform run](https://github.com/ormastes/simple/actions/runs/46596870112) exposed these blockers on the same revision.

| Lane | First relevant failure |
|---|---|
| Linux RISC-V | GCC saw `uint8_t` without the fixed-width integer header in the Linux credential runtime. |
| FreeBSD x64 | The POSIX header view left `_SC_NPROCESSORS_CONF` unavailable to the topology code. |
| macOS ARM64 | The native archive needed CoreVideo display-link and Carbon keyboard symbols at final link. |

[PR #13331](https://github.com/ormastes/simple/pull/13331) addresses those three failures. The old credential source reproduced under cross GCC 13, and the fixed source passed syntax checking against the RISC-V headers. Both touched C runtime files passed native Linux syntax checking. End-to-end platform qualification remains in the [repair build](https://github.com/ormastes/simple/actions/runs/46604297222). The separately scheduled macOS Intel lane also remains open.

The [one-read SCV compiler](https://github.com/ormastes/simple/actions/runs/46600202329) at `3fdfa473de2ee72c7b3427a789f5b37c5dc780fd` passed the Linux rung-1 smoke. It keeps the verified inventory under the cold HIR receipt owner's scope. The paired timing and direct per-worker decode proof remain pending.

## Revised Linux routing finalist

The revised candidate was built from 15d1cf0ad294341f2608e71cf3ca20605f0481d1
with SHA-256 415e0049182093d0c3e032d4928a4f424e123ded74cf4a66ac540ab51b03009f.
The baseline was built from f47ed73a8d1822e14f85230033fcccee512763e2 with
SHA-256 abc3d48287bf3d095c1909fda9e9fa7103110e3a2b882900b835b9d9ce356174.
Both were provisional rung-1 producers measured on the WSL2 x64 host.

The benchmark retained four complete pairs from its first session. Pair
finalist05 was excluded after the baseline repeat failed memory admission
with 24,357 MiB available against the 24,576 MiB reserve. The resumed run
used fresh role caches for the second session, which covered pairs 5
through 10. The final two sessions covered ten pairs each. All completed
cold targets compiled, linked, and ran. The candidate restored all exact
repeats with the worker skipped. The fixture revision was
23f65efd2ce92155959470c87d0b7ef6b4cfd52f.

~~~
cold with 30 pairs
  baseline median 17.533 s, range 16.746 to 19.524 s, peak RSS max 188.3 MiB
  candidate median 8.100 s, range 7.810 to 9.059 s, peak RSS max 183.9 MiB
  median paired reduction 53.81%
  stratified paired 95% bootstrap interval 53.16% to 54.28%
  local material-improvement gate PASS
repeat with 30 pairs
  baseline median 17.483 s, range 16.882 to 18.698 s, peak RSS max 187.9 MiB
  candidate median 4.612 s, range 4.428 to 5.172 s, peak RSS max 184.4 MiB
  median paired reduction 73.51%
  stratified paired 95% bootstrap interval 73.24% to 73.73%
  local material-improvement gate PASS
~~~

The phase table is a partition of logged worker intervals. Parse and
surface work, plus checks and transformations, are grouped where their
internal timings overlap. The outside-worker interval remains unassigned.

~~~
source loading: median 150.500 ms, range 134.000 to 221.000 ms
parse and surface work: median 24.000 ms, range 21.000 to 28.000 ms
HIR through last lowered module: median 24.000 ms, range 21.000 to 27.000 ms
HIR tail: median 819.000 ms, range 766.000 to 954.000 ms
MIR: median 18.000 ms, range 16.000 to 21.000 ms
checks and transformation: median 1.500 ms, range 1.000 to 2.000 ms
native object cache: median 1.000 ms, range 1.000 to 2.000 ms
code generation: median 22.000 ms, range 14.000 to 41.000 ms
link: median 298.000 ms, range 285.000 to 326.000 ms
unattributed inside worker: median 16.500 ms, range 11.000 to 22.000 ms
outside logged worker: median 6713.193 ms, range 6467.487 to 7618.204 ms
outside worker share: median 82.97%, range 81.91% to 84.09%
~~~

| Session | Target | First | Baseline cold (s) | Revised cold (s) | Baseline repeat (s) | Revised repeat (s) | Baseline cold RSS (KiB) | Revised cold RSS (KiB) | Baseline repeat RSS (KiB) | Revised repeat RSS (KiB) |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | finalist01 | baseline | 18.483644 | 8.425543 | 17.526966 | 4.708549 | 192308 | 187324 | 190300 | 188320 |
| 1 | finalist02 | candidate | 18.335154 | 8.218146 | 18.014263 | 5.172269 | 192136 | 186920 | 191408 | 186428 |
| 1 | finalist03 | baseline | 18.219258 | 7.918207 | 17.375454 | 4.780004 | 191520 | 187968 | 192412 | 188272 |
| 1 | finalist04 | candidate | 18.534497 | 8.542945 | 17.941770 | 4.750663 | 192048 | 187564 | 192100 | 187976 |
| 2 | finalist05 | baseline | 17.854741 | 8.360207 | 16.882111 | 4.573973 | 191584 | 187776 | 191916 | 187552 |
| 2 | finalist06 | candidate | 17.496463 | 8.604711 | 17.107450 | 4.595257 | 192772 | 188208 | 192024 | 187480 |
| 2 | finalist07 | baseline | 17.756488 | 8.003498 | 17.512522 | 4.578064 | 191420 | 187624 | 191664 | 188300 |
| 2 | finalist08 | candidate | 17.618431 | 7.816487 | 17.305746 | 4.432515 | 191608 | 188284 | 192036 | 186992 |
| 2 | finalist09 | baseline | 16.983603 | 7.935961 | 17.328682 | 4.539240 | 191948 | 188284 | 191592 | 186736 |
| 2 | finalist10 | candidate | 18.611916 | 8.509402 | 18.697503 | 4.818746 | 192192 | 187828 | 191672 | 188644 |
| 3 | finalist11 | baseline | 16.970195 | 7.847940 | 17.377945 | 5.039613 | 192036 | 187128 | 192040 | 188116 |
| 3 | finalist12 | candidate | 19.524284 | 8.450569 | 17.135207 | 4.928262 | 190844 | 187856 | 192068 | 186760 |
| 3 | finalist13 | baseline | 17.032430 | 8.047875 | 17.913454 | 4.607243 | 190760 | 187560 | 191636 | 188344 |
| 3 | finalist14 | candidate | 17.814218 | 8.579404 | 17.660970 | 4.821661 | 191732 | 187464 | 192040 | 187484 |
| 3 | finalist15 | baseline | 17.622897 | 9.059204 | 17.675661 | 4.670921 | 191176 | 186848 | 191372 | 187100 |
| 3 | finalist16 | candidate | 17.569807 | 7.899782 | 17.555287 | 4.816496 | 192012 | 187100 | 192036 | 187416 |
| 3 | finalist17 | baseline | 17.481884 | 8.238490 | 17.542225 | 4.437910 | 191380 | 187664 | 191428 | 187536 |
| 3 | finalist18 | candidate | 17.321827 | 7.990574 | 17.507384 | 4.617071 | 192144 | 186416 | 192172 | 187940 |
| 3 | finalist19 | baseline | 17.743910 | 8.034243 | 17.767317 | 4.734896 | 191428 | 187708 | 192144 | 187804 |
| 3 | finalist20 | candidate | 19.080039 | 8.539919 | 17.455670 | 4.585604 | 192052 | 187684 | 191540 | 187480 |
| 4 | finalist21 | baseline | 17.415654 | 8.198242 | 17.194137 | 4.568489 | 191904 | 188312 | 192176 | 187556 |
| 4 | finalist22 | candidate | 17.111516 | 8.024116 | 17.270377 | 4.604165 | 192068 | 187512 | 192168 | 188796 |
| 4 | finalist23 | baseline | 17.404092 | 7.962323 | 17.609997 | 4.666269 | 192080 | 188156 | 191108 | 188372 |
| 4 | finalist24 | candidate | 17.086041 | 7.810045 | 16.903202 | 4.469255 | 192136 | 185968 | 192116 | 187652 |
| 4 | finalist25 | baseline | 17.015719 | 7.945500 | 17.203025 | 4.720527 | 191528 | 188296 | 191864 | 188328 |
| 4 | finalist26 | candidate | 16.746193 | 8.011487 | 17.172318 | 4.481332 | 192068 | 187932 | 192048 | 187512 |
| 4 | finalist27 | baseline | 16.910849 | 8.151889 | 17.090729 | 4.428204 | 192196 | 187552 | 191528 | 187640 |
| 4 | finalist28 | candidate | 17.153306 | 8.398139 | 17.729856 | 4.454652 | 192536 | 188220 | 191276 | 187588 |
| 4 | finalist29 | baseline | 17.656834 | 8.260655 | 17.457621 | 4.543925 | 192096 | 188304 | 190672 | 186872 |
| 4 | finalist30 | candidate | 17.337216 | 7.956050 | 17.990462 | 4.796220 | 190884 | 188268 | 191436 | 188340 |

## Cold HIR single-read pilot and follow-up checks

The single-read candidate from `3fdfa473de2ee72c7b3427a789f5b37c5dc780fd` used SHA-256 `e28f125caa8776fb778cd18aa65781c3a5d41aa50e48d02404e814d1bdda99d8`. Its immediate parent was the revised routing producer above. Both built and ran every cold target and restored the exact repeats.

| Target | Parent cold (s) | One-read cold (s) | Parent repeat (s) | One-read repeat (s) | Parent HIR tail (ms) | One-read HIR tail (ms) |
|---|---:|---:|---:|---:|---:|---:|
| hello1 | 7.917468 | 7.522739 | 4.345285 | 4.593187 | 755 | 379 |
| hello2 | 7.933243 | 7.943604 | 4.639932 | 4.734262 | 766 | 417 |
| hello3 | 7.975220 | 7.498119 | 4.516916 | 4.642277 | 761 | 391 |


The median paired HIR tail reduction was 48.62%. The cold whole-build median paired reduction was 4.99%, and exact repeats were 2.78% slower in this three-pair screen. The original same-size edit acceptance step stopped at automatic MIR admission. Merged output can reorder decode markers relative to progress. A separate process-local diagnostic with explicit in-process MIR stopped at the unchanged top-level memory reserve with 24,539 MiB available against 24,576 MiB. The direct decode proof and end-to-end qualification remain open.

The Windows native acceptance run reached the revised single-file route before the automatic MIR worker admission failed. The coordinator had 1,990,648 KiB available for the worker against a 9,000,000 KiB estimate. The [single-file MIR follow-up](https://github.com/ormastes/simple/actions/runs/46609115796) skips that automatic admission for a known one-file closure and retains explicit sharding and memory admission behavior. Linux and Windows verification are pending on that commit.

The [RISC-V repair job](https://github.com/ormastes/simple/actions/runs/46604297222) passed its cross-build emulator sanity check and emitted a verified RV64 image with SHA-256 `e73666bd90a6b3b2ceef03b191c1a5a60cc3cfdea675061c834e37e97d512c58`. The same image started under local QEMU with the RISC-V C++ runtime supplied in a scratch library directory. Full target test execution remains separate.

## Edited source and native platform checks

The Linux x64 compiler from 37faaaf3d51be124eb229693a4ce08d07df2935e
(provisional rung 1, SHA-256 8cdc378df0e8fd4108ade835a5e7082292c78734b3b4a819811f4939e99ada7d)
warmed its dependencies, built a tracked Hello, and rebuilt it after a same-size
edit with its mtime preserved. Default MIR settings selected zero shard workers for
the known single-file closure. The edited target compiled one module and linked.
The executable printed the edited text. Both x64 ladder jobs passed from this
revision. The local Windows acceptance and standalone SPipe evidence remain open.
[Phase ladder](https://github.com/ormastes/simple/actions/runs/46609115796)

The single-read SCV candidate 3fdfa473de2ee72c7b3427a789f5b37c5dc780fd
passed a separate Linux x64 same-size, preserved-mtime edit diagnostic using
the compiler digest from the pilot and fixture 6b43e3ed2b27e8411db83ba459aadaf0bd28468d.
With MIR sharding explicitly disabled for this diagnostic, the edited target
compiled, linked, and printed the changed text. Worker PID 1023 emitted one
ordered pair of direct stderr decode markers at rows 5,000 and 10,000 of 10,055
between final HIR module completion and the stage-completion marker. It emitted
one earlier decode before the module completed. Process-local syscall order gives
the count. The trace had an absolute clock discontinuity and supplies no timing
comparison. The previously reported three paired observations remain a pilot.
[Candidate build](https://github.com/ormastes/simple/actions/runs/46600202329)

The FreeBSD x64 VM built and ran Hello from repair revision
1f09ae35baa183a400e7f4a2af625aae5861a0a1. Its provisional rung-1
image was verified against the retained attempt and published asset. SHA-256
0cea7f15b1e5ed253659d29ebf5627bc9f23979b2e5be20b24756d9b3fa6f59a identifies
the image. [FreeBSD ladder job](https://github.com/ormastes/simple/actions/runs/46604297222/job/142493049136)

## Paired pilot on read-only tracked input

Three WSL2 Linux x64 pairs shared the verified checkout
6b43e3ed2b27e8411db83ba459aadaf0bd28468d. The harness compared all 10,975 tracked
files and modes with their Git blobs. The source and Git metadata mount was
read-only. A separate writable mount held Simple state under the untracked
build directory. Both output directories and dependency caches were outside
that source mount. The shared checkout preparation took 3.263242 s, including
copying, verification and mount setup. The table reports build-only time.
Separate capture-inclusive runs are pending.

Simple was provisional rung 1 from 37faaaf3d51be124eb229693a4ce08d07df2935e,
SHA-256 8cdc378df0e8fd4108ade835a5e7082292c78734b3b4a819811f4939e99ada7d,
with Cranelift, the default prod profile, core-c-bootstrap and two requested
threads. Go was 1.27.4, SHA-256
de0ae3e082ce7599eae4fb69fa2ef1e43b8f31ffd3fce62cdf81930aa9005050, with
GOMAXPROCS=2, module mode and cgo disabled, and VCS stamping disabled for the
timed builds. The two producers warmed their dependencies with a different
seed. Simple preserved the digests of all 54 cached runtime objects, and its
three targets compiled and linked. Each Go target produced a new executable
and main-package cache action. A separate tool-execution diagnostic on the
same frozen fixture captured one Go compile and one link for the cold target,
and zero of each for the exact repeat. All timed executables ran successfully.

| Pair | Order | Simple wall s | Simple peak RSS KiB | Go wall s | Go peak RSS KiB |
|---|---|---:|---:|---:|---:|
| hello1 | Simple, Go | 5.328326 | 160448 | 0.310629 | 59796 |
| hello2 | Go, Simple | 5.358002 | 160328 | 0.335168 | 59088 |
| hello3 | Simple, Go | 5.295669 | 160412 | 0.301640 | 59760 |
| Median | | 5.328326 | | 0.310629 | |

The last two pairs resumed with the same fixture and role caches after the
receipt collector was corrected. Separate timing and action diagnostics were
retained. This is a pilot on the shared prepared checkout.

## Additional platform blockers

On Windows x64 the exact routing candidate built and ran the tracked target,
and the exact repeat restored its executable with the worker skipped. A
same-size edit with preserved mtime then restored the previous executable.
The ordinary Git index returned an empty status for the edit. A private index
reconstructed from staged paths detected it without modifying the original
index. That whole-scope diagnostic took about 3.3 s for 10,970 paths.
The routing PR requires an ordinary Windows preserved-mtime regression pass.
[Routing review](https://github.com/ormastes/simple/pull/13282#pullrequestreview-6128977076)

On the verified RV64 compiler from aac8b4ecb536de0df50002670cf95e55df247de1,
an ordinary SMF compile produced architecture tag 4 and x86-64 code beginning
with bytes 50 48 8d 3d. In a separate diagnostic an explicit RV64 target
produced tag 4 and RV64 code beginning with bytes 41 11 06 e4. The default
Cranelift target mapping follow-up requires a new artifact and an ordinary
SMF test without a target override.
[RV64 follow-up](https://github.com/ormastes/simple/actions/runs/46625071404)

## Cold HIR single-read Linux finalist

The parent 15d1cf0ad294341f2608e71cf3ca20605f0481d1 and the candidate
3fdfa473de2ee72c7b3427a789f5b37c5dc780fd are the same provisional rung-one
producers as the three-pair pilot. This series used WSL2 Linux x64, Cranelift,
core-c-bootstrap, the default prod profile, and two requested threads.
Fixture revision 283aee2f4fc95de9285953c2b804a421cabe8e9a added 30 tracked
Hello variants before warm-up. Each of three cohorts initialized separate
checkout, inventory, project, and runtime caches for each role. A
different-message seed warmed dependencies. Producer order alternated by
pair. All cold targets compiled, linked, and ran with unchanged warm runtime
object digests. Every exact repeat restored the executable and skipped the worker.

| Scenario | Parent median | Candidate median | Median paired reduction | Paired 95% interval |
|---|---:|---:|---:|---:|
| Target cold | 5.209917 s | 4.741039 s | 8.11% | 6.70% to 10.46% |
| Exact repeat | 1.869401 s | 1.854575 s | 1.07% | -2.25% to 2.73% |

Target-cold ranges were 4.735355 to 5.538058 s for the parent and 4.316784 to
5.033812 s for the candidate. Peak compiler RSS was 161,144 and 161,160 KiB
respectively. Repeat ranges were 1.623781 to 1.987866 s and 1.628674 to
2.032834 s respectively. The paired interval resamples within each cohort.
The cold result passes the 5% material-improvement gate. The warm interval
includes zero.

The HIR tail marker was available for 29 parent and 16 candidate cold runs.
The respective available medians were 818 and 355.5 ms. Those subsets are
diagnostic observations. The median link interval was 278 ms for the parent
and 277 ms for the candidate, based on all 30 samples per role. Release-head
and cross-platform qualification remain separate from benchmark selection.

| Cohort | Target | Parent cold us | Candidate cold us | Parent repeat us | Candidate repeat us |
|---:|---|---:|---:|---:|---:|
| 1 | one_read_peer_01 | 5463442 | 4888226 | 1817351 | 1904915 |
| 1 | one_read_peer_02 | 5036788 | 4579369 | 1803701 | 1719958 |
| 1 | one_read_peer_03 | 4956235 | 4921156 | 1716478 | 1893404 |
| 1 | one_read_peer_04 | 5208164 | 4965574 | 1863628 | 1898557 |
| 1 | one_read_peer_05 | 4876414 | 4472538 | 1880332 | 1849915 |
| 1 | one_read_peer_06 | 5373437 | 5021165 | 1742010 | 1696526 |
| 1 | one_read_peer_07 | 4834614 | 4337776 | 1830730 | 1911150 |
| 1 | one_read_peer_08 | 5076812 | 4988801 | 1891836 | 1758692 |
| 1 | one_read_peer_09 | 5101931 | 4414483 | 1711876 | 1803736 |
| 1 | one_read_peer_10 | 5538058 | 4626147 | 1670079 | 1921805 |
| 2 | one_read_peer_11 | 5212193 | 4798338 | 1909533 | 1928659 |
| 2 | one_read_peer_12 | 5264923 | 5033812 | 1751323 | 1706304 |
| 2 | one_read_peer_13 | 5430196 | 4316784 | 1875175 | 1628674 |
| 2 | one_read_peer_14 | 4850910 | 4518162 | 1827669 | 1875802 |
| 2 | one_read_peer_15 | 5380208 | 4414592 | 1930283 | 1656549 |
| 2 | one_read_peer_16 | 5346796 | 4973015 | 1911844 | 1894082 |
| 2 | one_read_peer_17 | 5270771 | 4916918 | 1914172 | 1916132 |
| 2 | one_read_peer_18 | 5345934 | 4995575 | 1623781 | 1772005 |
| 2 | one_read_peer_19 | 5183673 | 4737422 | 1669488 | 1836310 |
| 2 | one_read_peer_20 | 4964579 | 4346314 | 1704970 | 1886634 |
| 3 | one_read_peer_21 | 5058552 | 4720153 | 1905463 | 1859236 |
| 3 | one_read_peer_22 | 5373622 | 4998894 | 1826708 | 1656702 |
| 3 | one_read_peer_23 | 5372522 | 4455639 | 1697115 | 1732532 |
| 3 | one_read_peer_24 | 5117250 | 4893762 | 1886284 | 1639408 |
| 3 | one_read_peer_25 | 5004105 | 4832076 | 1940275 | 2032834 |
| 3 | one_read_peer_26 | 4735355 | 4744656 | 1987866 | 1862957 |
| 3 | one_read_peer_27 | 5363801 | 4806424 | 1933535 | 1910248 |
| 3 | one_read_peer_28 | 5044766 | 4482726 | 1882656 | 1828382 |
| 3 | one_read_peer_29 | 5211671 | 4494831 | 1912250 | 1789690 |
| 3 | one_read_peer_30 | 5464181 | 4496211 | 1946027 | 1883141 |

## Exact coordinator timing diagnostic

The Linux x64 compiler from 31d033d8a28845cd52e865fbad126dca42e64d4a had
SHA-256 29d26f3df91fcaf843a4c100b6869a33e4f38ffc9c375115f08062bb77902584.
This provisional rung-one diagnostic disabled per-file workers to exercise
the coordinator and enabled build tracing. Both runs executed the expected
Hello. The cold target linked, and the exact repeat restored the artifact.
All producer spans fit within the measured parent interval on CLOCK_MONOTONIC.
Covered time is the union of those spans.

| Diagnostic mode | Wall ms | Coordinator coverage ms | Unattributed ms | Source admission ms | Receipt preparation ms |
|---|---:|---:|---:|---:|---:|
| Cold | 4762 | 843 | 3919 | 497 | 268 |
| Exact repeat | 1085 | 866 | 219 | 548 | 316 |

The traced repeat spent 1 ms restoring the executable. The cold remainder
includes worker startup, compilation, linking, and other work outside the
recorded intervals. The profile remains above the 5% unattributed target.
[Exact producer build](https://github.com/ormastes/simple/actions/runs/46616648725)

### Three-engine Linux common-option replay

LLD retained the inputs from a tracked Hello build using the provisional
seed-native compiler at 37faaaf3d51be124eb229693a4ce08d07df2935e from
[run 46609115796](https://github.com/ormastes/simple/actions/runs/46609115796).
The build first warmed the runtime objects using a different tracked seed.
All runtime-object digests remained unchanged during the measured target build.
Replaying LLD's original arguments reproduced the executable byte for byte.

The common replay used the same archive and flags for mold 2.30.0, LLD
18.1.3, and GNU ld.bfd 2.42, with a SHA-1 build ID and no identical code
folding. All search paths resolved under the archived sysroot. A separate
syscall run verified all three engines opened the same 18 files. Direct
calls to each linker measured process wall time and peak RSS. Three
rounds rotated engine order. All nine outputs ran Hello successfully
and each engine produced stable bytes across its three runs.

| Linker | Median wall ms | Wall range ms | Median peak RSS KiB | Executable bytes |
|---|---:|---:|---:|---:|
| mold | 24.649 | 21.901–25.613 | 11,152 | 41,584 |
| LLD | 40.241 | 36.501–45.070 | 60,972 | 19,432 |
| GNU ld.bfd | 41.017 | 40.176–41.829 | 13,884 | 36,768 |

Mold had the lowest median elapsed time and peak RSS. LLD emitted the
smallest executable. This screening result supports the existing mold
preference for Linux Hello. Larger workloads, other targets and ordinary
end-to-end linker selection retain their own qualification.

The first replay profile was excluded when the input census showed LLD
opening a host library through a relative search path. The final profile
used absolute archive-rooted search paths for all engines.

| Pair | Linker | Order | Wall µs | Peak RSS KiB | Executable bytes |
|---|---|---:|---:|---:|---:|
| 1 | mold | 1 | 21901 | 11152 | 41584 |
| 1 | lld | 2 | 45070 | 60972 | 19432 |
| 1 | bfd | 3 | 40176 | 13956 | 36768 |
| 2 | lld | 1 | 40241 | 61472 | 19432 |
| 2 | bfd | 2 | 41017 | 13884 | 36768 |
| 2 | mold | 3 | 24649 | 11120 | 41584 |
| 3 | bfd | 1 | 41829 | 13864 | 36768 |
| 3 | mold | 2 | 25613 | 11236 | 41584 |
| 3 | lld | 3 | 36501 | 60948 | 19432 |

## Release platform verification checklist

Keep each platform's results separate. These checks concern the exact integrated
compiler, using an immutable admitted generation for each invocation. Carry
prior qualification forward as evidence about its recorded producer.

| Platform | Recorded evidence | Outstanding check |
|---|---|---|
| Linux x86-64 | Tracked cold compile and link, verified output, and same-size edit; paired SCV results above. A diagnostic native classifier exercised six files, including ELF, valid PE, truncated PE, MZ without a PE header, wrong signature, and a missing file. | On the combined compiler, confirm cold compile and link, exact artifact restore, and changed output after a preserved-timestamp edit. Run native_build_worker_host_runnable_spec.spl and compile_snapshot_revision_reuse_acquire_spec.spl. |
| Windows x86-64 | With #13282 and #13387 integrated at 7bc9d444, the ordinary NTFS invocation compiled and linked Hello, restored the byte-identical executable on repeat, and rebuilt the changed output after an equal-length edit with its timestamp restored and Git status empty. The index remained unchanged. [Exact artifact and regression](https://github.com/ormastes/simple/pull/13387#pullrequestreview-6131919463) | Repeat the ordinary sequence on the combined performance finalists. Run inventory_content_refresh_spec.spl and native_build_worker_host_runnable_spec.spl through a working standalone CLI. |
| Linux RISC-V 64 | QEMU exercised the compiler. An explicit Cranelift target produced RISC-V instructions under the RISC-V SMF tag. The preceding default emitted x86-64 bytes despite carrying that tag. | On #13413, unset the target override, check the tag and actual emitted instruction bytes, reject invalid source, then link and execute the native result. |
| macOS ARM64 and Intel | Both hosted native Hello jobs produced the expected output and matching architectures in [run 46612752941](https://github.com/ormastes/simple/actions/runs/46612752941). | Repeat the native Hello checks and item4_macos_native_spec.spl on the combined compiler for both architectures. |
| FreeBSD x86-64 | Native VM Hello passed in [run 46604297222](https://github.com/ormastes/simple/actions/runs/46604297222). | Run the canonical check-freebsd-bootstrap-qemu.shs smoke and full modes and item4_freebsd_native_spec.spl on the combined compiler. |
| FreeBSD RISC-V 64 | Local canonical preflight reached the pinned toolchain checks after validating the host tools. The pinned nightly lacks rust-src, and the expected admitted 14.4 VM image is absent. | Provide the pinned rust-src component and admitted image, then run check-freebsd-riscv64-bootstrap-qemu.shs with --preflight, --smoke, --phase0, and --phase1. |

### Windows standalone test execution

The published MinGW Phase 4 CLI from rc-1.0.0-rc.73 launched and entered the
test runner on Windows x64. The tracked SPipe smoke fixture reported one
executed case, zero passes, and one error. Its compiler child exited with
access violation 0xC0000005. The Application event reported fault offset
0x1A981AF in the release executable. Its COFF symbol table resolves that
offset to HirLowering.lower_hir_expr. This verifies the failing owner and
leaves the source-level cause open. The native freshness sequence above
uses a different compiler and verifies native artifact invalidation.
[Phase 4 release and provenance](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.73)

### Linux warm snapshot cost

One native traced repeat on #13402 restored the exact executable with zero
snapshot materializations. Inventory read and validation took 350.712 ms,
selection 20.162 ms, manifest planning 0.095 ms, and verified reopen
0.386 ms. The encompassing snapshot interval was 371.996 ms. The
diagnostic ran with per-file workers disabled.
[Exact native observation](https://github.com/ormastes/simple/pull/13402#pullrequestreview-6131774009)

The earlier #13360 syscall trace opened the same 3,797,549-byte generation
twice and read 7,595,098 bytes over 38 calls. The recorded opens and reads
totaled 12.003 ms in syscalls. This trace and the subspan observation used
different producers. The syscall count identifies the repeated read and
leaves user-space hashing and decode cost to a separate measurement.

### Linux receipt I/O diagnostic

The traced Linux x86-64 invocation of the #13360 profiling compiler read the
same 62,993,728-byte executable twice. The worker format probe ran before
source admission, and receipt preparation hashed the compiler again. Receipt
preparation opened 839 runtime-source paths and read 13,001,050 bytes across
757 paths. These are diagnostic counts for the traced run. The format-probe
candidate in #13408 needs a matched latency comparison; runtime content and
membership validation still require their existing correctness checks.

## Capture-inclusive tracked Hello pilot

The paired pilot charged each invocation for a separate capture of the same
tracked fixture at 6b43e3ed2b27e8411db83ba459aadaf0bd28468d. Each capture cloned
and verified all 10,975 tracked blobs, file membership, and executable bits.
A private mount namespace made the checkout read-only and mounted a separate
writable build directory. Both tools used the same capture procedure. The host
was WSL Linux x86-64 with checkouts and caches in /dev/shm. Simple used two
requested threads, Cranelift, the default production profile, and
core-c-bootstrap. Go used GOMAXPROCS=2, with cgo, modules, and VCS stamping
disabled.

The Simple compiler was the provisional seed-native rung 1 from
[run 46609115796](https://github.com/ormastes/simple/actions/runs/46609115796),
source 37faaaf3d51be124eb229693a4ce08d07df2935e, admission none, SHA-256
8cdc378df0e8fd4108ade835a5e7082292c78734b3b4a819811f4939e99ada7d.
Go 1.27.4 had SHA-256
de0ae3e082ce7599eae4fb69fa2ef1e43b8f31ffd3fce62cdf81930aa9005050.

Preparation and build were timed separately. Dependency warm-up ran outside
both intervals. Each Simple view warmed its own runtime-object cache using a
different tracked seed, then proved every runtime-object digest remained
stable during the sample. The three timed Simple targets compiled and linked.
For Go, the cache census and the executable build ID established misses for
the project compile and link actions. Exactly one new Go object archive
belonged to the project compile. The other new records contained metadata.
All six executables printed the expected Hello output and exited successfully.

| Pair | Tool | Capture ms | Build ms | Sum ms | Build peak RSS KiB |
|---|---|---:|---:|---:|---:|
| hello1 | Simple | 3031.060 | 4646.598 | 7677.658 | 160080 |
| hello1 | Go | 3089.290 | 288.658 | 3377.948 | 62792 |
| hello2 | Go | 3150.658 | 293.919 | 3444.577 | 59636 |
| hello2 | Simple | 3082.033 | 5709.600 | 8791.633 | 160452 |
| hello3 | Simple | 3053.812 | 5010.667 | 8064.479 | 159068 |
| hello3 | Go | 3088.727 | 309.159 | 3397.886 | 60888 |

The median capture-plus-build sum was **8064.479 ms for Simple** and
**3397.886 ms for Go**. Median capture was 3053.812 ms and 3089.290 ms
respectively. Median build from these prepared views was 5010.667 ms and
293.919 ms. These are three matched pilot pairs, with timed builds ordered
Simple-first, Go-first, and Simple-first. The sum combines two measured
intervals around dependency-warm preparation. Comparison with ordinary
working-tree builds and the independent compile/link diagnostic retains its
own cache and source guarantees.

Three development runs were excluded before the final cohort. The first
exposed a Simple runtime cache keyed to the absolute checkout path. The next
two exposed overly strict Go cache-record and build-ID validation. The final
run seeded each Simple view in place and verified actual Go cache payload
types and action IDs.

## Worker executable probe finalist

The candidate replaces the full initial read used to detect a PE worker
executable with a two-byte check before the existing PE validation. The
Linux syscall diagnostic measured 62,993,728 bytes through source admission
for the control and two bytes for the candidate. Receipt preparation still
read and hashed each complete compiler. Both traced invocations restored
their exact executable. [Probe I/O evidence](https://github.com/ormastes/simple/pull/13408#pullrequestreview-6131183111)

The 30 paired timing samples used three independent cohorts of ten and
alternated role order. Both roles used matched runtime-object hashes, isolated
project caches, Cranelift, the production profile, and two requested threads.
Per-file workers were disabled for this Linux x86-64 diagnostic. Both
compilers were provisional seed-native rung 1 with admission none. Each cold
target compiled and linked. Every repeat restored the exact executable, and
the paired output digests matched. The input identities and all 120 timed
observations are in the [sample receipt](release_pe_probe_finalist_samples.sdn).

| Scenario | Control median ms | Probe median ms | Median paired reduction | 95% paired interval |
|---|---:|---:|---:|---:|
| Tracked target cold, dependencies warm | 4764.873 | 4552.011 | 3.872% | 1.8505.986% |
| Exact warm restore | 1064.808 | 921.407 | 13.091% | 10.98515.742% |

The interval resamples pairs within each cohort. Cold control times ranged
from 4426.786 to 5049.298 ms, and candidate times ranged from 4223.041 to
4828.553 ms. Warm control times ranged from 911.913 to 1181.106 ms, and
candidate times ranged from 807.459 to 1013.314 ms.

The candidate meets the agreed 5% warm-build selection threshold. The
measured cold improvement is below that threshold. This comparison leaves
ordinary routing and integrated release qualification open.
