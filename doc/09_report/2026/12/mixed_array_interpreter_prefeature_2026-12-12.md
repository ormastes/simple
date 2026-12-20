# Mixed numeric arrays on the seed interpreter

Release `3b8c08b77db` includes the numeric-array semantics from #16382, the interpreter optimization from #16425 and the follow-up coverage from #16432 and #16442. Against pre-feature release `20f157458ec`, scalar time was stable. Floating-array and class workloads took about 5% longer. Module loading took about 13% longer. This comparison measures all intervening release changes.

| Workload | Pre-feature wall time (s), three samples | Current wall time (s), three samples | Median max RSS (KiB), pre-feature → current |
| --- | --- | --- | --- |
| 250,000 scalar loop iterations | 6.17, 6.12, 6.11 | 6.18, 6.10, 6.06 | 47,228 → 47,772 |
| 50,000 mixed-array constructions and lookups | 1.55, 1.55, 1.57 | 1.64, 1.63, 1.63 | 47,484 → 49,268 |
| 20,000 scalar method calls through a free function | 3.47, 3.46, 3.55 | 3.64, 3.68, 3.65 | 49,300 → 49,604 |
| 15 separate processes loading a module with 256 functions | 1.17, 1.17, 1.16 | 1.32, 1.32, 1.32 | 51,612 → 53,216 |

The two AArch64 debug seeds used the same compiler package profile (debug information disabled), Clang linker and disabled incremental compilation. The pre-feature binary SHA-256 was `950fd09bf72b702b6ca3444f2ae44432661f74c4d2b9ffe81b969b6dd01f20e7`. The current binary SHA-256 was `797fa62cd4dcae5fb8709f7d6e2750259334921d917c5305042cd96e51e7966c`. Each interpreter ran on CPU 0 with a 6 GiB memory limit. The six samples ran in baseline, current, current, baseline, baseline, current order. Output matched byte-for-byte.

The scalar loop accumulates successive integers through 250,000. The array loop constructs `[1, 2.5]` and checks `a[1] == 2.5`. The class workload accumulates an `f64` field through a method call. Each function in the module-load workload returns `[9007199254740992, 0.5]` and the program prints the last array's length. An additional control replaced every large exact integer with `1`. Loading that module 20 times took 1.50–1.58 s on the baseline and 1.72–1.74 s on the current seed. Most of the startup difference persists with small literals.

Twenty loads of a minimal module containing only `print 2` took 0.46 s in both baseline samples and 0.50–0.53 s on the current seed. This accounts for some of the measured startup difference before array construction or precision diagnostics execute.

## Frame-local lookup experiment

Clock sampling of the array and class workloads found time in frame-local name lookups. A trial stored the first frame-local name and its mark inline. Against the unchanged current release, median scalar time changed from 6.06 to 6.08 s, array time from 1.60 to 1.63 s, class time from 3.59 to 3.55 s and module-load time from 1.28 to 1.31 s. All outputs matched. The class improvement came with slower array construction and startup, so the trial was rejected. The pre-feature timing comparison is complete. Recovery of the array, class and startup differences remains open under 1144.
