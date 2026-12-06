# Native algorithm comparisons for Stage 2 run 47627857821

The rejected Linux x86-64 compiler from commit `676eb35f` produced normal native applications for search, UTF-8 traversal, owned allocation, FP64 dot product and hosted pool reduction. Four workloads passed their correctness controls and proceeded to timing. The pool reduction produced incorrect sums in eight of 36 controls, so it has no performance result. These observations apply to this compiler and runtime on one WSL host. Current release qualification remains open.

## Largest measured whole-process workload per mode

| Workload | Input | Simple p50 ms | C p50 ms | Rust p50 ms | Simple/C | Simple/Rust |
|---|---|---:|---:|---:|---:|---:|
| A05 linear search | 10,000 keys, 1,000 queries | 47.214 | 4.328 | 4.564 | 10.91 | 10.34 |
| A05 binary search | 1,000,000 keys, 10,000 queries | 20.721 | 6.101 | 6.205 | 3.40 | 3.34 |
| A08 UTF-8 traversal | 1,000,000 fragments | 132.325 | 18.968 | 19.859 | 6.98 | 6.66 |
| A12 owned allocation | 100,000 iterations | 62.239 | 13.216 | 16.259 | 4.71 | 3.83 |
| A13 strict FP64 dot product | 524,288 elements | 80.548 | 10.540 | 10.761 | 7.64 | 7.49 |

Each row includes process startup, workload-specific preparation and output. Each language comparison uses the same workload arguments. Sample counts, pinning and timer implementation vary by workload. A12 and A13 also report separate task or prepared-kernel measurements. Ratios compare median elapsed times within the same row.

- [A05 search](a05/README.md) includes all six input/mode combinations, independent expected hit counts and digests, and the captured final linker arguments.
- [A08 UTF-8 traversal](a08/README.md) includes scalar counts, code-point hashes, hit positions and timing observations.
- [A12 owned allocation](a12/A12.md) includes standalone process, task-only and ownership-control evidence.
- [A13 strict FP64 dot product](a13/README.md) includes complete application measurements, separate prepared-kernel timing, input-bit and result checks.
- [A16 pool reduction](a16/failure.md) records the incorrect sums, their relationship to callback return handling and the runtime objects present in the final executable.
