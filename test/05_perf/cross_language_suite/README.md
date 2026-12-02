# Expanded Cross-Language Benchmark Suite

17 checksum-verified workloads across Simple (`simple_native`, `simple_smf`, optional `simple_interp`), C, Rust, Go (`bench.go`), Node.js, Bun (same `bench.js`), Python, and Java (Java 8 `.class` generator + `javac` when installed). Unavailable toolchains are skipped explicitly as `unavailable`.

## Workloads

- **Benchmarks Game:** `nbody`, `spectral_norm`, `fannkuch`, `binary_trees`
- **Kostya / General:** `json_parse_serialize`, `matmul`, `word_freq_hash`, `sort_int64`, `dijkstra_graph`, `sha256_throughput`
- **Are We Fast Yet:** `sieve`, `queens`
- **Loader vs Java 8:** `smf_mmap_vs_java8_jre` (uses `gen_java_class.py` to emit valid Java 8 `BenchLoader.class` bytecode without requiring `javac`)
- **I/O (File / Net / Term):** `file_mmap_vs_read`, `async_file_io`, `tcp_echo_loopback`, `terminal_ansi_throughput`

## Usage

```sh
sh test/05_perf/cross_language_suite/run_suite.shs --quick
sh test/05_perf/cross_language_suite/run_suite.shs --runs 5 --warmups 1 --only nbody,sort_int64,smf_mmap_vs_java8_jre
```

## Matched algorithm fixtures (opt-in)

The December 1 minimal binary/startup/runtime performance plan adds matched
kernels alongside the established suite. They do not yet join the default
17-workload peer ratchet. Case IDs include runtime input size. The suite pins
each independently calculated output oracle, checks the complete stdout line
(LF or CRLF terminator) and requires empty stderr and successful exit for
every measured run. An absent Python executable cannot weaken these oracles.

```sh
sh test/05_perf/cross_language_suite/run_suite.shs --only lcg_u32_10k,lcg_u32_1m,lcg_u32_10m,array_u32_16k,array_u32_256k,array_u32_8m --runs 3 --warmups 1
```

| Plan | Case ID | Runtime arguments | Expected line |
|---|---|---|---|
| A01 | lcg_u32_10k | 123456789 10000 | lcg_u32=730532261 |
| A01 | lcg_u32_1m | 123456789 1000000 | lcg_u32=3137965397 |
| A01 | lcg_u32_10m | 123456789 10000000 | lcg_u32=2950074261 |
| A02 | array_u32_16k | 123456789 4096 | array_u32=8722138007552,2088,4096 |
| A02 | array_u32_256k | 123456789 65536 | array_u32=140418704506880,32913,65536 |
| A02 | array_u32_8m | 123456789 2097152 | array_u32=4501846744891392,1048478,2097152 |

A01 uses state = (state * 1664525 + 1013904223) modulo 2^32. The
oracles were calculated by independent modular-affine exponentiation.
A02 generates an array using the same recurrence (store the next state,
not the input seed). Each reduction visits the generated array once and
returns its exact unsigned sum, count below 2^31, and nonzero count.
Independent exact integer arithmetic produced the three A02 oracles.
Peers use unsigned 32-bit storage or the language's wrapping/unsigned
equivalent. A02 maximum logical input is 8 MiB, so its maximum unsigned
sum is less than 2^53; the JS Number accumulator remains exact.
Simple physical packed/boxed representation needs its own emitted
artifact evidence before a matched-memory-layout claim.

Both fixtures require exactly two canonical nonnegative ASCII decimal
arguments, with no leading zeros except zero. Seed is in [0, 2^32-1];
A01 iterations in [0, 10000000] and A02 count in [0, 2097152]. Invalid
arguments exit 2 with no success output. Correctness SSpecs exercise the
actual Simple kernel functions, including zero length and unsigned
boundary input. The runner currently measures end-to-end process time
including input preparation, output and startup; these rows are not
kernel-only timings. Native/JIT mode admission, memory measurement and
target-specific budgets remain deferred until a rebuilt release artifact
can run the fixtures. The existing timing machinery applies its historical
cache/sample semantics.

### Existing workload crosswalk

The December 1 plan's A01/A02 IDs correspond to `PERF-A01` and
`PERF-A02` in the executable numerical SSpecs. The older suite remains
useful for correctness and existing ratchets, with these scope differences.

| Plan ID | Existing closest lane | Additional work needed for plan qualification |
|---|---|---|
| A01 recurrence | Matched lcg_u32 | Rebuilt native and JIT artifact timing/representation |
| A02 array reduction | Matched array_u32 | Rebuilt native typed array representation and timing |
| A03 sieve | sieve | Equivalent byte/bitset representation, size ladder, bitmap digest |
| A04 sorting | sort_int64 | Independent matched algorithm, distributions, permutation control |
| A05 search | No dedicated matched workload | Pinned binary/linear search and hit/miss corpus |
| A06 map | word_freq_hash | Matched integer/text key load-factor/probe semantics |
| A07 string building | No dedicated matched workload | Full-content byte consumption and fragment size ladder |
| A08 UTF-8 traversal | No dedicated matched workload | Unicode scalar/search semantics and valid-text corpus |
| A09 byte hash | sha256_throughput | Audit actual provider, match algorithms and size ladder |
| A10 structured parser | json_parse_serialize | Match schema, accepted/rejected inputs and outcomes |
| A11 BFS | dijkstra_graph (related) | BFS over deterministic CSR input with distances oracle |
| A12 allocation | binary_trees (related) | Live-set size, traversal/release and named memory metrics |
| A13 FP64 dot | spectral_norm (related) | Dedicated strict FP dot product and numeric oracle |
| A14 blocked matrix multiply | matmul | Matched tile/block sizes, strict FP policy |
| A15 recursion | queens and other recursive controls | Runtime-param recursion with declared call-count contract |
| A16 workers | check-cross-language-perf.shs fanout/worker controls | Fixed total work and deterministic scaling matrix |

The two executable numerical SSpecs live at
`test/05_perf/cross_language_suite/matched_lcg_u32_spec.spl` and
`test/05_perf/cross_language_suite/matched_array_u32_spec.spl`.
Their full execution and the end-to-end Simple fixture receipts require
the admitted rebuilt release runtime. An RC73 diagnostic run of the
standalone A01 kernel passed with an explicit interpreter receipt. RC73
crashed during HIR lowering of the standalone A02 source, so no A02
Simple result is yet qualified.
