# Combined native-build finalist on Linux x86-64

The combined candidate met the 5% improvement threshold for both target-cold builds and exact repeats. It advances to platform qualification. This cohort uses provisional rung-1 seed-native compiler executables with admission class `none`. Release admission and the Go comparisons remain open.

| Scenario | Control median (ms) | Combined median (ms) | Control IQR (ms) | Combined IQR (ms) | Paired median improvement | 95% paired interval |
|---|---:|---:|---:|---:|---:|---:|
| Target cold, dependencies warm | 4763.459 | 4257.969 | 159.957 | 175.561 | 10.851% | 8.550% to 12.430% |
| Exact warm repeat | 1658.615 | 1498.133 | 75.063 | 93.526 | 8.492% | 6.393% to 10.876% |

Each measurement uses 30 pairs across three sessions, with ten pairs per session. The interval is a 10,000-draw percentile bootstrap of the median percentage improvement, resampled within each session. Raw observations, executable digests, and producer identities are retained with this report. [Raw paired samples](release_combined_native_build_finalist_samples.sdn)

## Producer and workload

| Role | Source revision | Compiler SHA-256 |
|---|---|---|
| Control | `7bc9d444f19a82bb6848e1c396ca484ff63e898f` | `b12bc54fd2b655ddfe71169aafa53e111d33467702dc4a8abbf98bb06f115fdb` |
| Combined | `ab64e24f712fbfcd9bf86fd50887d548fa10f6d8` | `c6017b9e37ecbc735bf54c1c0b431adbc731bbf5fd0855b0178db27b11539a7e` |

Both roles use the same single-file worker routing and Windows source freshness baseline. The combined compiler adds the bounded worker PE probe and reuses the admitted HIR source bytes in the cold semantic seed path. The experiment tests whether both savings persist together under normal worker routing. [Combined source diff](https://github.com/ormastes/simple/compare/7bc9d444f19a82bb6848e1c396ca484ff63e898f...ab64e24f712fbfcd9bf86fd50887d548fa10f6d8) [Control producer](https://github.com/ormastes/simple/actions/runs/46652942103) [Combined producer](https://github.com/ormastes/simple/actions/runs/46652932296)

The tracked Hello fixtures came from `6b43e3ed2b27e8411db83ba459aadaf0bd28468d`. Both roles used WSL Linux x86-64, a memory-backed workspace, Cranelift, the production target profile, `core-c-bootstrap`, and two requested threads. Guest available memory ranged from 62,445,108 to 63,844,084 KiB, and guest one-minute load ranged from 1.02 to 1.45.

Within each session, the roles had independent project, inventory, and runtime caches with equivalent dependency objects. The runner alternated order, used a fresh target identity in each pair, checked cold compile and link evidence, and required exact artifact restoration in every repeat. It verified identical executable SHA-256 within each role pair, ran each output for the expected Hello message, and checked the retained dependency objects against the warm-up baseline. All 120 observations passed the workload checks.

## Observed phases and memory

| Scenario | Control median peak RSS (KiB) | Combined median peak RSS (KiB) | Control max peak RSS (KiB) | Combined max peak RSS (KiB) |
|---|---:|---:|---:|---:|
| Target cold | 160512 | 132216 | 160812 | 132836 |
| Exact repeat | 160222 | 88224 | 160748 | 89296 |

The cold linker phase median was 264.5 ms for control and 263 ms for combined, with 30 observations per role. The logged HIR tail median was 737 ms for control (30 observations) and 346 ms for combined (26 observations). Four candidate observations lacked the HIR tail marker. They remain in the whole-build cohort and are marked unavailable for that phase. The HIR tail is a partial measurement of compiler work. A separate phase-accounting run is required for the source-to-object claim.

The Windows run of this exact combined revision completed dependency warm-up and hit the configured 24 GiB memory reserve on the first cold attempt. The preserved-timestamp regression and separate standalone SPipe qualification remain pending. This experiment establishes a Linux performance result for the combined changes and keeps release promotion gated on the outstanding checks.
