# Checked search library: one length and one checked midpoint read

**Date:** 2026-12-07. Scope: existing `std.common.algorithm_utils`
linear/binary search functions, not a change to matched A05.

The retained A05 matched diagnostic (PR #14904)
shows substantial overhead on checked generic array traversal. Its actual
normal matched object has repeated length and checked-get call sites.
The independent production library owner `src/lib/common/algorithm_utils.spl`
has a similar avoidable cost: `linear_search` evaluates the immutable input
length at every loop condition, and `binary_search` rereads the same midpoint
after a failed equality comparison. Neither function writes the array, calls
an application callback or changes its length. The change caches the length
once and the checked midpoint value once. It retains the ordinary checked
access and existing binary midpoint and branch order. No unchecked storage,
new ABI, compiler pass, sort or fixture modification is involved.

Linear search still returns the first index on duplicate input, and nil on
missing or empty input; binary search requires sorted input as before,
retains its existing duplicate midpoint hit and nil result. Both preserve
input contents. The library source-level proof applies only to these bodies,
not arbitrary aliasing or concurrency across unchecked foreign calls.

## Native retained-component A/B

The exact original functions are extracted from the frozen library source
`a7c88e26561ed65807802953bf7e9cb6d5ada9d9`. Renamed baseline/candidate bodies
and identical Optional-to-index wrappers (`?? -1`) are compiled together
with the retained Linux rejected Stage2 compiler ef38c164... from run
47627857821, source676eb35f. Compiler normal object-only LLVM production
standard profile, no delegate or stubs; same genuine 53 C objects from
the captured A05 normal final link (capture-1169), all hashes checked.
This is a manually relinked component, not current release admission.

| Identity | SHA-256 |
|---|---|
| exact original library source | `b4f5c12f622752afafed5eb5ff1f960fa40fa994957819d7727a83e123c8b15f` |
| extracted original functions | `dd20feac05a1b8066528f36fecf5c703aea0a0b6772fb96b7a740632e6790a7c` |
| A/B object | `57556adf17df9e215a8cfe2747c29dec6ec08ef60c94d65a176ee61e0e9a5bf7` |
| A/B ELF | `da5bbfb36d277dd77fd30011a645b8404223c3dc7485108fe57d93258d4391bb` |
| staged exact whole library source | `72b1edf455ecc1038a501fff3896042d25f4ab4c355132f678c83c21368b4a81` |
| public test source | `47a7002ec44e9e4d05e5aa41fccab491cac0592b96e893619d8368ae3b4cfc2d` |
| public test object | `2619a361e018b8fbc859ba04e0503466521bfeedddc8d99e1bf5f2120bc14fb6` |
| public test ELF | `bc63eafcadb92eb1a34430b76f9f5e33a2ad11cceadb7daee5c562e40de726c8` |

The independent Python oracle uses first occurrence for linear search and
the existing binary midpoint/branch policy for sorted inputs. Native C
prepares genuine runtime arrays from full-width signed integers and checks
all input values before and after every call batch using the checked getter.
Seventy-eight untimed cases cover empty, single, all-equal, duplicates,
negative, full signed extremes, and seeded random arrays/queries; 1,652
query outcomes per lane (3,304 total) are checked. Timing uses sorted even
keys and equally mixed hit/miss queries, fixed seeded input. All timed
outcomes are checked against the independent oracle outside the clock.

Each timed component cell uses three independent processes, one untimed
batch and seven timed batches per lane in alternating order, so 168
measured observations in total. Native C measures the complete batch of
calls, including Optional result conversion and storing the returned
indices; data preparation, verification and release are outside the
clock. CPU 49 and CLOCK_MONOTONIC. No process startup or reference-language
comparison is included.

| Algorithm | Elements | Queries/batch | Before ms | After ms | Reduction | Process-pair median reductions |
|---|---:|---:|---:|---:|---:|---|
| linear | 4096 | 64 | 1.6408 | 1.5652 | 4.61% | 4.78%, 5.58%, 4.54% |
| binary | 4096 | 2048 | 0.7423 | 0.5040 | 32.10% | 32.59%, 30.99%, 32.32% |
| linear | 65536 | 64 | 28.6788 | 27.4882 | 4.15% | 4.17%, 3.77%, 4.75% |
| binary | 65536 | 2048 | 1.0549 | 0.7847 | 25.61% | 29.41%, 25.51%, 25.44% |

Binary search showed substantial improvement in every process pair. Linear
search had a small consistent reduction in this read-only workload. These
measurements do not establish universal speedups or matched A05 parity.

## Emitted code and safety

Static relocation sites and emitted function bytes of the actual component
bodies (excluding identical wrappers). These are not dynamic call counts.

| Body | Length sites | Bounds slow-path sites | Array get sites | Raw i64 unbox sites | Function bytes |
|---|---|---|---|---|---|
| Linear baseline | 3 | 1 | 1 | 1 | 233 |
| Linear changed | 2 | 1 | 1 | 1 | 247 |
| Binary baseline | 3 | 2 | 2 | 2 | 410 |
| Binary changed | 2 | 1 | 1 | 1 | 276 |

The changed binary body retains its checked get/bounds path and removes
only the duplicate read and associated checks. Linear retains its
per-index check. The combined emitted bodies shrink 120 bytes (linear
+14, binary -134); this is not an overall ELF, deployment or memory
measurement. No blanket loop optimization or proof that arbitrary array
writes may be unchecked follows.

## Exact staged public-owner acceptance

The exact whole staged library file was copied unchanged to the native
fixture closure, using `std.common.algorithm_utils` imports and actual
retained compiler object emission. It was linked to the same 53 captured
C runtime objects. Fourteen exact public-path controls passed (exit 0,
empty stdout and stderr), including the duplicate behavior, signed
extremes, bounds of empty/absent search and unchanged input. The existing
`test/01_unit/lib/common/algorithm_utils_sort_search_spec.spl` adds
modern SSpec cases for these semantics. Integrated SSpec execution
and the current compiler/library release qualification remain pending
the admitted rebuild; this is the actual component acceptance, not a
relabeled SSpec test run.

Host evidence under `C:/dev/wt-perf/algorithm-search-library-current-ab-20261207/`:
`source-authority.json`, `original.txt`, `candidate.txt`, `src/bench.spl`,
`build.py`, `run.py`, `timing.c`, `execution/{invocation.json,artifact.json,
controls.json,disasm.txt,timing.tsv,medians.json}`, and
`public/{src,build.py,entry.c,execution/public-result.json}`.

No current product admission, other platform execution, RSS, full
deployment or cross-language A05 speedup is claimed.
