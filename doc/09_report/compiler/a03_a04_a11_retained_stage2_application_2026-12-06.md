# A03 sieve, A04 heapsort and A11 CSR BFS — exact retained Stage2 diagnostics

Date: 2026-12-06. Linux x86-64 WSL. **Diagnostic only; not current
release admission or cross-target qualification.** These are the exact
existing matched fixtures, not substituted library implementations.

## Shared source and final-link authority

All three normal native-build application routes used the rejected
Stage2 candidate from smoke run `47627857821`, attempt 1, source commit
`676eb35feeaf2c7c35576942681accd2d67ea7b5`, candidate SHA-256
`ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`,
source snapshot
`95a260a2c64da5da27e0b787a2ac25acd6456908c2d50efe59ce19404a5da56e`,
matching diagnostic capsule
`8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`.
The producer remains rejected due to the CLI qualification timeout.

The normal routes selected LLVM, prod/standard, one-binary, entry
closure, one thread, explicit verified private `core-c-bootstrap`
runtime pair. All three capsule leaves were identity-verified; only the
native_all and compiler_backfill archives were staged for this route.
Their opens were observed, but **neither archive occurs in the actual
final mold linker argv**. Each captured final invocation has 89 arguments
and all 56 private .o input hashes: two app objects, generated entry
and 53 canonical same-source C runtime objects. A03's two process
observations of the same final invocation have identical output path
and input hashes. The exact same source archive and C cache were used
for all three, not the historical P1 runtime:

| Identity | SHA-256 |
|---|---|
| Exact source archive (runtime, backend_plugin/abi, counterpart/sdk/c) | `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480` |
| Retained canonical C object cache tar | `bea22b85403460861ca1ccb1e1587986e827b37476349b40b4d7ba778cf20c00` |
| Captured runtime_native.o | `7f3171588364e6d3d734a13339cb0a70e11eb02c7c15dc6223d7d444b4ee706e` |
| Captured runtime_core_intrinsics.o | `e82001091185b9a58344e9795c2bdab6f58158cda7366a8f78367ed76cfc64d7` |
| Captured runtime_legacy_core.o | `9e4bdc2bac8cd9f7f8d41dee6adb8b65005c130a5b9bc6c7801eaa2580d5cae0` |
| Captured simple_entry.o | `1430029f379c40d3ac03d9121f277aa29749b250baacbccd4a7551ffd41fab0a` |

The actual C runtime inputs define the used array primitives;
runtime_core_intrinsics defines the bounds-check intrinsic. In A03,
the final localized ELF symbols include repeat, set, len and byte get;
A04 and A11 final inputs likewise include the canonical C owner
(with array get/set/push and the actual generated app kernel).
The separate A04 kernel controller relinks its actual captured kernel
object with the 43 captured runtime-named C objects it needs, and
is not the normal CLI executable or a Rust runtime binding.

| Fixture | Exact kernel SHA-256 | Official Simple CLI source SHA-256 | Captured kernel object SHA-256 |
|---|---|---|---|
| A03 `matched_sieve_u8` | `0639f2ba7738fb15bc74672745d8041039c1465c6e5f0c8fbdd6aa53860ed1f7` | `44de147c3b7b0be0a9063e55a13ad3e03ad9f441042f573ec80ffffb1ffe774f` | `7de9766f41771da851d7666c21a1d3464529400fa831270752699f47f5835e32` |
| A04 `matched_sort_i32` | `6de443c434343a2f78f85803a898b828bebc59ffb56878dd110bc8fb98cab2a6` | `9d43ad4a0b5a144d51765e63ca77f1ae0e99b187625d9958e3e9f6033da6598b` | `548f13955bda1c9e1391f139bd1618a6fefdf9e4e00502bda7d69b797f31b41f` |
| A11 `matched_csr_bfs` | `7652ad03e17c485fa648ef5da6267fe8a51449401594e32c393f85cf15f67846` | `7c8efbbdda6a0c072e1b6e101fc1efefed1fdff8e851e249f970b8acadb4cd3a` | `6451ce0897297117b671a0f4133596f96a8770fa4927299c45f431bca05dfd96` |

C/Rust peer sources are their exact same-commit official
`test/05_perf/cross_language_suite/workloads/{sieve_u8,sort_i32,csr_bfs}`
fixtures:

| Fixture | C source SHA-256 | Rust source SHA-256 |
|---|---|---|
| A03 | `9dcc509bfc1251b0876ac9005b7425dda864acffc7fb0033642e8973944924c2` | `2a9678a7207d0163add60ba764447001fa3f142e04cab7f3aa9deab03ac94206` |
| A04 | `6f7b7a7928294c0f78c3da3ea319f859e932c064fe324126a2a91dd996381620` | `a75d64c7ca58458107a3abc99cf9a136bf234d32158b94471c638ddb1f46779e` |
| A11 | `f40a1f9dc4685d0c2d4d6f55584e8c5905e9e667a6f9225d0d5011bc8f10c32a` | `a40f8cc9e39758741bf5503d42208858fad065421fc80a030b925ca92895c4c3` |

Normal native-build invocation controller durations were A03 82.725 s
(bounded 180 s/4 GiB child, returned 0), A04 68.325 s and A11 62.081 s
(returned 0). These source/cache/runtime build diagnostics overlapped
other build work and are **not clean compile comparisons**.

## File size (not deployment/RAM)

Each CLI artifact was measured by exact file length; dependencies
are OS-provided shared libraries disclosed separately. Simple rows
have DT_NEEDED libc.so.6, ld-linux-x86-64.so.2 and libm.so.6; C rows
libc.so.6; Rust rows libgcc_s.so.1, libc.so.6 and ld-linux-x86-64.so.2.
No complete fresh-install union or lifecycle memory measurement is
claimed here.

| Fixture | Lane | File bytes | SHA-256 |
|---|---|---:|---|
| A03 | Simple | 82,856 | `4dd61a7e980fbcab26a4b74c9c9f021b1a24666d1b386650bcdc58d1cdbb6873` |
| A03 | C | 16,160 | `7ae899ac9684ffaf629b0e88eeda630e23aea0250980ae3ab95503b2c4278963` |
| A03 | Rust | 4,492,224 | `89f8fbba2be4f060dbb5c7aa301862b33d11e2c020cd56dedb726ba8601dbb5d` |
| A04 | Simple | 84,128 | `b9a24c81f2cc57e6bc037aee4a4d6d795cccd5a76639d9814b098095b36fdc59` |
| A04 | C | 16,160 | `e6142b8efff879dd2edb5178d370747445d5ccea64684f491b4e8c5624649003` |
| A04 | Rust | 4,493,928 | `ee4244359574ed9b42adf49d703a763e22cfed95596888cc75b173ac2066cc96` |
| A11 | Simple | 84,344 | `4f07f2c4eae25c692d62f6a49229dc1d0192583e0c85d4c66a79991864329dfa` |
| A11 | C | 16,160 | `e72ec5f930f8d67294baa11f0797d0b6d43dfd9e7b3ec4e1142f02368e0149e7` |
| A11 | Rust | 4,494,880 | `c162fe5036b653b75f102cf653be40a5a7182cbd08d3355b01f7cf7e514a6d09` |

Timing artifact bytes were copied to private Linux tmpfs or retained
in the original private build location, verified by artifact identity.
The three clean timing windows ran serially, A03 then A04 then A11,
after concurrent build/guard activity was released. A03/A04 configured
CPU49 affinity; the A11 controller does not record an explicit
affinity restriction. All task times are direct process launch through
exit, including input generation, algorithm, summary, stdout capture
and lifecycle overhead. They are not kernel-only or time to main.

## A03 inclusive byte-array sieve

Independent Python bitmap marking and fold yielded the full CLI
count/last/digest oracle. The executable exposes those three values,
not every returned bitmap cell; CLI correctness does not substitute
a full native per-cell oracle.

| limit | expected `sieve_u8=` payload |
|---:|---|
| 0 | 0,0,0 |
| 1 | 0,0,0 |
| 2 | 1,2,1 |
| 3 | 2,3,132 |
| 10 | 4,7,60898666 |
| 10,000 | 1229,9973,205314527 |
| 1,000,000 | 78498,999983,838267066 |
| 10,000,000 | 664579,9999991,790830398 |

All 24 valid and 21 invalid calls across the three languages passed:
valid exact payload + LF, exit 0, empty stderr; missing, empty, leading
zero, negative, above limit, plus-prefixed and excess arguments all
exit 2 with empty streams. The 81 timed calls had the exact same
output validation, nine rotating interleaved observations per
size/language.

| limit | Simple p50 ms | C p50 ms | Rust p50 ms | S/C | S/Rust |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 2.7543 | 1.4047 | 2.6469 | 1.961 | 1.041 |
| 1,000,000 | 49.0599 | 10.3406 | 10.9758 | 4.744 | 4.470 |
| 10,000,000 | 1634.8233 | 103.5015 | 103.8914 | 15.795 | 15.736 |

Largest observed min/max ms: Simple 1593.3797–1661.6829,
C 99.5281–105.0461, Rust 99.2039–108.5279. No reliable tail claim.
Actual emitted flag function (426 bytes) uses generic `rt_array_repeat`
and checked generic `rt_array_set`, plus guarded byte read fallback;
summary (319 bytes) includes byte getter fallback and repeated length
shape. This establishes an emitted representation/access cost candidate,
not dynamics of each fallback or an isolated causal speedup. Earlier
packed-byte diagnostic results remain separate; do not replace this
matched baseline or assume packed admission without actual compiler/
provider ownership proof.

## A04 matched i32 heapsort

The four fixed distributions are d0 pseudorandom 0..65535,
d1 increasing, d2 descending, d3 16 distinct values.
The independent Python sorted-vector fold generated digest and sum for
the normal CLI. 24 valid inputs (n0/1/2/17/257/4096, each d0..3) and
four invalid inputs (missing, negative n, invalid d, leading zero)
across three languages gave 84 exact raw control calls. Valid payload
prefix is `sort_i32=`, followed by the table's digest,sum and LF:

| n | d0 | d1 | d2 | d3 |
|---:|---|---|---|---|
| 0 | 0,0 | 0,0 | 0,0 | 0,0 |
| 1 | 63876,63876 | 0,0 | 0,0 | 4,4 |
| 2 | 7517252,120772 | 1,1 | 1,1 | 4,4 |
| 17 | 286052070,682209 | 147504206,136 | 147504206,136 | 623481881,113 |
| 257 | 156431172,9012927 | 3751060,32896 | 3751060,32896 | 435470774,1903 |
| 4096 | 97002751,134469983 | 493976001,8386560 | 493976001,8386560 | 3959809,30831 |

Valid exit 0, invalid exit 2, exact stdout/stderr were checked.
A separate captured-kernel relink used the actual normal sort object
and an independent C qsort full-vector oracle, checking all sorted
elements and original Simple input unchanged. Its 20 vector control
inputs (n0/1/17/257/4096, d0..3) passed all three implementations.
Kernel executable SHA-256
`7f9018e51c352d1f7ff971b5191ed706ff18233ef2d71de0c04f5bb0609b5fb9`.

For each task and kernel channel separately, one untimed warmup and
seven rotating-order observations per size/distribution/language:
168 measured samples each. The task controller checks exact digest,
sum, status and streams on every invocation before writing the timed
row; timed TSV retains durations, not the individual output bytes
(the 84 control outputs are retained). The relinked kernel controller
times creation of output copy plus matched heapsort, excluding input
generation and full element verification. Its Simple result handles
remain allocated until controller process exit; C/Rust release outside
the clock, so this is not a memory-policy parity experiment.

**Normal CLI task p50 ms**

| n | d | Simple | C | Rust | S/C | S/Rust |
|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 0 | 4.6105 | 1.7498 | 3.0637 | 2.635 | 1.505 |
| 4096 | 1 | 4.6918 | 2.4927 | 2.9027 | 1.882 | 1.616 |
| 4096 | 2 | 4.4254 | 2.6240 | 3.0060 | 1.687 | 1.472 |
| 4096 | 3 | 4.3352 | 2.6604 | 2.8264 | 1.630 | 1.534 |
| 65536 | 0 | 48.2703 | 10.8583 | 10.5890 | 4.445 | 4.559 |
| 65536 | 1 | 44.3617 | 7.3541 | 7.1513 | 6.032 | 6.203 |
| 65536 | 2 | 45.3635 | 8.5668 | 8.0968 | 5.295 | 5.603 |
| 65536 | 3 | 44.3214 | 8.1218 | 8.7762 | 5.457 | 5.050 |

**Captured-kernel relink p50 ms (different artifact/boundary)**

| n | d | Simple | C | Rust | S/C | S/Rust |
|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 0 | 2.0905 | 0.3521 | 0.3121 | 5.937 | 6.698 |
| 4096 | 1 | 2.1008 | 0.2389 | 0.2343 | 8.794 | 8.966 |
| 4096 | 2 | 1.8897 | 0.2328 | 0.2223 | 8.117 | 8.501 |
| 4096 | 3 | 1.9161 | 0.2820 | 0.2999 | 6.795 | 6.389 |
| 65536 | 0 | 43.4424 | 7.1513 | 7.0257 | 6.075 | 6.183 |
| 65536 | 1 | 42.1903 | 4.0152 | 4.0982 | 10.508 | 10.295 |
| 65536 | 2 | 38.3820 | 4.3275 | 3.9894 | 8.869 | 9.621 |
| 65536 | 3 | 38.8589 | 4.8228 | 4.3963 | 8.057 | 8.839 |

Do not subtract task and kernel medians as exact causal component
costs; they use different artifacts and controllers. The matched
heapsort is unchanged by separate standard-library quicksort/
matrix improvements.

## A11 deterministic CSR breadth-first traversal

Independent Python frontier-set traversal assigned every vertex its
expected distance, including -1 unreachable, then folded distances
in vertex order and calculated reachable count and max distance.
The CLI exposes only the resulting digest/count/max, not its full
distance array.

| vertices | degree | expected `csr_bfs=` payload |
|---:|---:|---|
| 1 | 1 | 1,1,0 |
| 8 | 1 | 371296339,7,6 |
| 17 | 16 | 905529408,15,2 |
| 1024 | 4 | 588626735,896,8 |
| 8192 | 8 | 728685984,7168,6 |

All 15 valid and 15 invalid control calls across the languages
passed. Missing, leading zero, zero vertices, degree 17 and extra
arguments returned 2 with empty streams. A first successful raw
control was retained when the initial controller's exclusive-create
receipt writer refused a second record; remaining controls and
timings reused exact retained executable bytes.

135 timed direct task launches, nine rotating observations per
input/language, exact expected stdout + LF, empty stderr and exit 0
each. No isolated BFS-kernel timing is claimed.

| vertices | degree | Simple p50 ms | C p50 ms | Rust p50 ms | S/C | S/Rust |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1.6463 | 1.3152 | 1.6136 | 1.252 | 1.020 |
| 8 | 1 | 1.6141 | 1.3732 | 1.6955 | 1.175 | 0.952 |
| 17 | 16 | 1.5224 | 1.3544 | 1.6957 | 1.124 | 0.898 |
| 1024 | 4 | 1.7456 | 1.4179 | 1.7290 | 1.231 | 1.010 |
| 8192 | 8 | 5.2056 | 2.3860 | 2.9073 | 2.182 | 1.791 |

Largest observed min/max ms: Simple 4.9681–5.7900,
C 2.0815–2.6501, Rust 2.7435–3.1141. Very small tasks include large
process overhead; two small Simple/Rust point medians are lower, not
proof of kernel superiority. No reliable tails.

## Evidence and next ownership

These three lanes establish actual current-source-rejected-producer
applications with exact outputs and real C final-link provider
identity, not current release parity. The strongest measured gap in
this sample is the 10m generic byte-array sieve task. A04's
element-wise relink further isolates a real checked-array heapsort gap;
A11's task gap requires a separate kernel/representation measurement
before causal attribution. Further optimizer changes must preserve
bounds, ownership, runtime authority and fallback semantics, not
delete benchmark work or substitute a different algorithm.

Raw roots (all under `C:/dev/wt-perf/`):

- `a03-matching-capsule-20261206/`: `normal.py`, exact
  `source-authority.json`, `execution/{verified.json,source-runtime.json,build-result.json,archive-opens.json,runtime-cache.json,capture-10183,capture-10195,final-input-symbol-owners.txt,final-elf-symbols.txt,kernel.disasm,artifacts.json,oracle.json,application-calls.ndjson}`.
  126 raw calls = 45 correctness + 81 timed.
- `a04-stage2-676eb35f/`: `run.py,normal.py,check.py,vector.py,task.py,measure.py,reference/timing.c,reference/timing.rs`;
  `normal-application/{verified.json,source-runtime.json,a04-normal-build.process.json,archive-opens.json,capture-16730,oracle-results.json,vector-control.txt,kernel.elf,task-timings.tsv,kernel-timings.tsv,task-medians.json,medians.json}`.
  84 raw task controls, 20 full-vector cases × three implementations,
  168 timed fresh process + 168 timed relinked kernel rows.
- `a11-csr-47627857821/`: `run.py,normal.py,execute.py`;
  `normal-application/{verified.json,source-runtime.json,a11-normal-build.process.json,archive-opens.json,capture-16575,artifacts.json,application-calls.json,correctness.jsonl,timing.jsonl}`.
  30 correctness + 135 timed exact task calls.

No full current release admission, cross-target or lifecycle memory
qualification is inferred from these diagnostics.
