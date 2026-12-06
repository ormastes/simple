# Linalg matrix multiply — four checked output columns

Date: 2026-12-06. Historical retained Stage2 native component diagnostic,
not current release qualification. This measures the existing standard-library
`std.common.science_math.linalg.mat_mul` (idiomatic library lane); the matched
A14 blocked-matrix benchmark fixture was not modified.

## Semantics and optimization

The original row/column/k loop computes each output independently. The new
path keeps four scalar accumulators for adjacent output columns and reuses
each left-matrix element across those columns. The k order and multiply/add
operations for each individual cell are unchanged; there is no FP
reassociation or fast-math request. The original tail and fallback preserve
the preexisting checked access semantics.

The result allocation is exactly the original `alloc_f64(a.rows * b.cols)`
before the fast-path shape check. The block path requires positive row/inner
dimensions, at least four output columns, matching inner/row metadata,
and exact actual input/output backing lengths. Division checks prove the
positive products fit before they are used in the length comparisons;
`col <= cols - 4` avoids an overflowing upper-bound addition. Malformed,
nonmatching, short/trailing, zero-dimension, or refused output allocation
cases keep the original checked loop. The nominal Matrix.get access
remains; neither input array is copied and no transpose/scratch buffer is
allocated. Input ownership and fresh result semantics remain unchanged.

A rejected preceding experiment cached the fields as local arrays. Actual
emitted code made value-semantics copies using `rt_array_new/get/push`,
lost packed backing, and regressed packed 128³ from 18.473 to 87.4695 ms.
The final four-column variant does not use that direct-copy optimization.
The less strict preliminary four-column gate is retained separately for
evidence, but only the final exact-shape gate is reported below.

## Actual component and oracle

Retained rejected Linux Stage2 compiler/source `676eb35feeaf2c7c35576942681accd2d67ea7b5`,
SHA-256 `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`.
Exact baseline source SHA-256
`c27e887a282c941571fa4a6404e93bff06da78025fdc21ed52835462ad7eba25`,
final candidate `bae6b478250d7ea989a86a1a39569360edbdec206645803aa5fe7226dd21a1ef`.
The actual Simple-emitted aggregate A/B object was
`7ac138151b391e886f954239addaef57171d94fd77f3c93bcba1c216d338c80b`;
component executable SHA-256
`65d0908dd448e74841b134ea91594af616e5b531f4901839362994e9cc1c2933`.

The controller linked the 53 exact canonical C runtime objects captured
from that same producer/source's successful normal A14 link (all input
hashes verified; no old runtime or Rust/archive provider substitution).
The A/B C entry calls the Simple wrappers creating nominal Matrix values
with official mat_from/mat_mul and returning the actual resulting array.
The independent C oracle uses the original per-cell ascending k order,
compiled with FP contraction/reassociation disabled; every output value
is checked bitwise, except NaNs checked for NaN classification. This
includes cancellation, infinities, signed zero, all four packed/boxed
input combinations, rectangular and zero dimensions, and mismatched
metadata/trailing backing. Both input arrays are checked unchanged and
the result must be a distinct handle.

332 control inputs and 12 timed inputs passed in both lanes. Eight
separate malformed short-A/short-B child controls (including five-column
cases that could enter the fast path without the guard) had matching
exit 1 and exact canonical bounds-panic stderr, empty stdout. No bounds
check was removed.

The final staged source was also compiled separately at its canonical
module path into actual object
`3357e0b13bdf35993c26168a36a2f96eead23f6ae2c61b611935d71df50bd521`.
Its ordinary native public control (same-source canonical C objects)
exercised all four new SSpec contracts and exited 0 with empty streams,
including strict cancellation, tail columns, independent input storage,
huge metadata with zero-row result, skinny and malformed fallback.

## Measured component result and tradeoff

168 interleaved timing observations, seven repetitions per
shape/representation/lane, CPU49, one process per shape. The timed
boundary includes Matrix wrapper construction, result allocation and
the complete multiply; input construction, full oracle and result
release are outside timing. All four input representation combinations
were checked for correctness; timing rows distinguish both boxed and
both packed. No lifecycle RAM, allocation count or whole deployment
size is claimed.

| A rows × inner × B cols | Input backing | Baseline median ms | Final median ms |
|---:|---|---:|---:|
| 16 × 16 × 16 | Boxed | 0.1721 | 0.1099 |
| 16 × 16 × 16 | Packed f64 | 0.0585 | 0.0443 |
| 64 × 64 × 64 | Boxed | 9.2590 | 5.7509 |
| 64 × 64 × 64 | Packed f64 | 2.7763 | 1.8612 |
| 128 × 128 × 128 | Boxed | 101.3974 | 51.9542 |
| 128 × 128 × 128 | Packed f64 | 19.9302 | 14.0130 |
| 32 × 64 × 96 | Boxed | 6.8907 | 4.2072 |
| 32 × 64 × 96 | Packed f64 | 1.9476 | 1.3127 |
| 31 × 63 × 97 | Boxed | 6.6792 | 4.1010 |
| 31 × 63 × 97 | Packed f64 | 1.9142 | 1.2768 |
| 64 × 64 × 3 | Boxed | 0.3943 | 0.4374 |
| 64 × 64 × 3 | Packed f64 | 0.1278 | 0.1298 |

Ten of twelve medians improved. The 128³ boxed/packed reductions were
48.8% and 29.7%. The skinny three-column fallback medians rose 10.9%
and 1.6%; observed ranges overlap (boxed baseline 0.3758–0.5276 ms
vs 0.3683–0.5230, packed 0.1041–0.1741 vs 0.1092–0.1597). These
small-sample results establish neither universal improvement nor reliable
tail statistics.

Actual emitted multiply function code grew from 1,004 to 4,135 bytes
(+3,131 bytes) due to the four scalar lanes and retained original fallback.
Disassembly shows one result array allocation call and no generic
array-new/get/push copy sequence. This is an explicit speed/code-size
tradeoff for the linked matrix implementation, not proof of a smaller
application or of zero runtime allocation. No new runtime provider or
deployment dependency was added.

Evidence root: `C:/dev/wt-perf/linalg-matrix-direct-current-ab-20261206/`.
The root `execution/` preserves the rejected local-array-copy experiment;
`block-four/` is the preliminary guard; final evidence is
`block-four-final/{src,build.py,run.py,timing.c,execution/}`
with actual object, disassembly, source/tool invocation, 53 runtime input
hashes, oracle receipts, bounds controls and `results.tsv`.
`implementation/{src,execution/public-result.json,public.py}` is the
canonical native component. Full current release SSpec and target
qualification remain pending.
