# Integer quicksort: checked partition reuse

Date: 2026-12-06. Diagnostic native component, not a current release qualification.

The public common `algorithm_utils.quick_sort` makes a new working copy,
uses median-of-three Hoare partitioning, insertion sort below the existing
cutoff and smaller-first recursion. The partition scan used to perform two
checked reads again whenever a pair stopped the scans. It also performed two
writes for equal integer values. The candidate retains the checked values in
locals and changes neither pivot/partition movement nor signed comparisons.
Equal values require no writes. Bounds checks, ownership, public result and
existing instability semantics remain unchanged; this is not a new sorting
algorithm or a change to the matched A04 heapsort fixture.

## Evidence

Retained pure-Simple LLVM Linux P1 producer `0420ce10fabb92ca4660f73a8b7b8132feb39ee1`,
binary SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`.
Exact baseline source SHA-256 `963f7e91be642d9f470ce819a0bc02f5fbec3ec2cd1a0c915db3be2cb10ca545`;
candidate source `b4f5c12f622752afafed5eb5ff1f960fa40fa994957819d7727a83e123c8b15f`.
Both compiled into actual object `d8d17024d9aee2e5012b6941ce889e6d5440a9fa0a982376822360e7e6eda378`
and linked against the genuine previously retained native runtime units, not
a replacement array implementation. Each candidate was checked against C
`qsort` over all returned signed i64 elements, including the full signed
range endpoints, and compared against original input data. Output distinct
from input was required. 355 control inputs plus 15 timed fixture inputs
passed. There were 210 timed observations (seven interleaved repetitions per
size/distribution/lane, one process per size, CPU53, warm controller),
including preparation of the function-owned working copy but excluding
controller preparation/oracle and output release.

| Values | Distribution | Baseline p50 ms | Candidate p50 ms |
|---:|---|---:|---:|
| 256 | Random | 0.083 | 0.075 |
| 256 | Sorted | 0.029 | 0.028 |
| 256 | Reversed | 0.037 | 0.032 |
| 256 | Duplicates | 0.080 | 0.069 |
| 256 | All equal | 0.055 | 0.030 |
| 4096 | Random | 1.892 | 1.710 |
| 4096 | Sorted | 0.667 | 0.650 |
| 4096 | Reversed | 0.783 | 0.698 |
| 4096 | Duplicates | 1.491 | 1.009 |
| 4096 | All equal | 1.468 | 0.768 |
| 32768 | Random | 17.477 | 15.485 |
| 32768 | Sorted | 6.280 | 6.418 |
| 32768 | Reversed | 7.577 | 6.902 |
| 32768 | Duplicates | 15.849 | 9.574 |
| 32768 | All equal | 16.209 | 7.226 |

The largest sorted case shows a 2.2% higher median, within overlapping
observed ranges (baseline 6.004–7.378 ms; candidate 6.131–7.248 ms).
This small-sample diagnostic does not establish a statistically significant
regression or universal improvement. Duplicate-heavy and equal workloads
have clear 39.6% and 55.4% lower medians at 32,768 elements.

The staged final source was separately compiled at the canonical module
path into ELF object `618bcc2eac13caca876f2fbe93eb6d97c27b2d30a8f01f609812038fbd46aecc`.
A native public-method control exercised the same two new SSpec contracts
(including output mutation, signed extremes and all-equal partitions)
and exited 0 with empty stdout/stderr. Full current release SSpec execution
and target qualification are still pending.

Evidence root: `C:/dev/wt-perf/quick-sort-runtime-ab-20261206/`
(`source-revision.txt`, `src/`, `provenance.txt`, `hex.o`, `kernel.disasm`,
`timing.c`, `timing.sh`, `results.tsv`,
`implementation/{src,hex.o,public.sh,public.result,public.provenance}`).
