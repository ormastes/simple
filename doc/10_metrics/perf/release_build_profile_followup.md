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

The revised routing binary from source revision `15d1cf0ad294341f2608e71cf3ca20605f0481d1` differed from the 30-pair Linux producer. Its own matched pilot passed the single-file route, multi-module pool, explicit pool, exact artifact restore and same-size source-edit checks. Across three pairs, cold median was 18.784 s baseline and 8.509 s candidate. Exact repeat was 18.120 s baseline and 4.866 s candidate. The revised Linux 30-pair run remains separate. A refused sample from the first attempt remains in its original logs.

The [Linux and Windows build](https://github.com/ormastes/simple/actions/runs/46596553114) produced verified x64 images and completed their CI smoke. The Windows executable also started locally on NTFS. The scoped Windows native-build acceptance check remains pending.

The [other platform run](https://github.com/ormastes/simple/actions/runs/46596870112) exposed these blockers on the same revision.

| Lane | First relevant failure |
|---|---|
| Linux RISC-V | GCC saw `uint8_t` without the fixed-width integer header in the Linux credential runtime. |
| FreeBSD x64 | The POSIX header view left `_SC_NPROCESSORS_CONF` unavailable to the topology code. |
| macOS ARM64 | The native archive needed CoreVideo display-link and Carbon keyboard symbols at final link. |

[PR #13331](https://github.com/ormastes/simple/pull/13331) addresses those three failures. The old credential source reproduced under cross GCC 13, and the fixed source passed syntax checking against the RISC-V headers. Both touched C runtime files passed native Linux syntax checking. End-to-end platform qualification remains in the [repair build](https://github.com/ormastes/simple/actions/runs/46604297222). The separately scheduled macOS Intel lane also remains open.

The [one-read SCV compiler](https://github.com/ormastes/simple/actions/runs/46600202329) at `3fdfa473de2ee72c7b3427a789f5b37c5dc780fd` passed the Linux rung-1 smoke. It keeps the verified inventory under the cold HIR receipt owner's scope. The paired timing and direct per-worker decode proof remain pending.
