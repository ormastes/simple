# C4 — admitted Stage2 CLI startup baseline (not release qualification)

This is a measured baseline for the startup row of C4 and the direct-process timing policy in [the December 1 plan](../../compiler/startup_performance/minimal_binaries_startup_runtime_performance_2026-12-01.md). It is not a C-versus-Simple comparison, installed SDK qualification or minimal Hello benchmark. The measured producer is the already-admitted Stage2 binary from the sixth bootstrap attempt; its Stage3 successor failed qualification.

| Identity | Value |
|---|---|
| Review tree | `a81db26debebd13e4af03282ec3f4d30f6cc6ce8` |
| Compiler SHA-256 | `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464` |
| Admission source snapshot SHA-256 | `0b573ddca76f5568361227be7d9a31d74d0a8a9b61f5cceb56e861dd621656ab` |
| Admission runtime snapshot SHA-256 | `1711bd4fef82520aa69a6e0b18faa62f2a5a33a568448f91d2da4bd3c136e137` |
| Artifact bytes | 198,018,168 |
| Host | Linux 7.0.0-44-generic x86_64; Xeon E5-2683 v4 @ 2.10 GHz, 64 logical CPUs, SMT 2, schedutil governor, unrestricted 0–63 affinity |
| Command | Direct absolute-path execution of admitted `simple --version` in a fresh empty temporary directory, inherited environment |
| Correctness | All 60 invocations returned 0, stdout exactly `Simple v1.0.0-rc.1` plus LF, stderr empty |

A single prior version invocation and digest read preceded sampling, so this is a fresh-process, likely warm artifact-cache observation. Host load was uncontrolled; before/after load averages 7.06 / 9.00 / 9.70. No host cache drop, CPU isolation, thermal control or deployment closure measurement was performed. A host observation harness (not shipped release tooling) used a monotonic nanosecond clock immediately before subprocess creation, captured stdout/stderr, and stopped after process completion; each run had a 15-second timeout. A separate 30-process cohort used `/usr/bin/time -f %M` for maximum RSS, with the same output/exit assertion. Samples are in [the SDN receipt](../../../08_tracking/evidence/c4_stage2_startup_baseline_2026-12-09/samples.sdn).

| Cohort | Count | Median | Descriptive p95 (nearest rank) | Maximum |
|---|---:|---:|---:|---:|
| Direct process completion | 30 | 21.904 ms | 23.671 ms | See raw sample series |
| Peak RSS | 30 | 58,638 KiB | 58,684 KiB | 58,684 KiB |

Timing includes process creation, pipe collection and termination; it does not measure time to main or first useful output separately. RSS is maximum per process, not steady memory. No samples removed. The observed p95 is descriptive, not a production-tail estimate. No confidence bound for C parity can be computed from this single producer. C4 still requires matched semantics and controlled interleaved C/Simple cohorts, target-specific coverage, cold state, p95 latency, memory/allocation and strict confidence-bound acceptance before each replacement. The admitted binary must not be re-labeled as the installed SDK.
