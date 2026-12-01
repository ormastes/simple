# Release build profiling follow-up

The full-matrix Hello profile measures subprocess elapsed time with a monotonic clock. It records peak child RSS in KiB and requires the Simple output to execute successfully and print the expected message. Phase rows contain the first and last trace markers relative to their producer's clock. They cannot account for whole-build wall time until the traces share an invocation clock and actual span boundaries.

The measurement change passed WSL shell syntax and focused runner checks for child exit status, launch errors, LF and CRLF, split output, and trace markers. Windows Git Bash parsed the script and ran its help route. Its Hello profile reports unavailable. The runner reports the same limitation when Python is absent. The existing SPipe peer budgets and admission classes are unchanged.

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
| Windows x86-64 and AArch64 | Exercise the native compiler with Git Bash and a Windows-native process timer and census. Verify the executable oracle, unchanged warm input, and junction retarget invalidation. The current Hello profile reports unavailable. |
| macOS x86-64 and AArch64 | Exercise the runner on each native target, confirm the RSS units, and collect a native process census when strace is absent. Check executable and cache publication. |
| FreeBSD | Run the existing FreeBSD QEMU bootstrap smoke check, then run the matrix and the SPipe peer spec with a qualified guest compiler and a supported process census. |

The release-head Phase Ladder run checked during this investigation was cancelled. The full SPipe peer gate still requires a current qualified producer and a matching receipt. This follow-up changes measurement only.
