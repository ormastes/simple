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
| A04 | sort_i32_1k | 1000 0 | sort_i32=680599310,32695031 |
| A04 | sort_i32_100k | 100000 0 | sort_i32=632159975,3279745263 |
| A04 | sort_i32_1m | 1000000 0 | sort_i32=37696466,32769289013 |
| A04 | sort_i32_100k_sorted | 100000 1 | sort_i32=325818768,4999950000 |
| A04 | sort_i32_100k_reversed | 100000 2 | sort_i32=325818768,4999950000 |
| A04 | sort_i32_100k_dupes | 100000 3 | sort_i32=419998599,750591 |
| A11 | csr_bfs_1k | 1000 8 | csr_bfs=150583494,875,5 |
| A11 | csr_bfs_100k | 100000 8 | csr_bfs=373171844,87500,8 |
| A11 capacity companion | csr_bfs_capacity_1k | 1000 8 | csr_bfs=150583494,875,5 |
| A11 capacity companion | csr_bfs_capacity_100k | 100000 8 | csr_bfs=373171844,87500,8 |
| A07 | string_bytes_10k | 10000 | text_bytes=21669 hash=293933419 |
| A07 | string_bytes_100k | 100000 | text_bytes=216669 hash=484439445 |
| A07 | string_bytes_1m | 1000000 | text_bytes=2166669 hash=778743294 |
| A08 | utf8_scalar_10k | 10000 | scalar_count=11667 hash=631155506 hits=1667 last=11664 |
| A08 | utf8_scalar_100k | 100000 | scalar_count=116667 hash=806221454 hits=16667 last=116664 |
| A08 | utf8_scalar_1m | 1000000 | scalar_count=1166667 hash=119414541 hits=166667 last=1166664 |

A11 capacity rows are a separately named Simple allocation-strategy companion: fixed n-length distance and queue arrays with a head/tail cursor. The original push-based Simple fixtures remain unchanged and the C/Rust/Go/JS/Python peer files and graph oracle are shared. Do not combine baseline and companion timings.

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
| A03 sieve | Matched sieve_u8 (legacy sieve separate) | Native byte storage proof and timing; bitset lane separate |
| A04 sorting | Matched sort_i32 (legacy sort_int64 remains separate) | Native layout, kernel-only measurements and scaling |
| A05 search | Matched search_i32 | Native dense i32 layout and kernel-only timing |
| A06 map | Matched map_i32 (word_freq_hash separate) | Idiomatic map and text key lane; measured representation |
| A07 string building | Matched string_bytes | Idiomatic String/rope lane, real materialization policy and timing |
| A08 UTF-8 traversal | Matched utf8_scalar | Physical runtime byte storage, invalid-text policy and timing |
| A09 byte checksum | Matched adler32_bytes (sha256_throughput separate) | Accelerated/cryptographic provider lanes separate |
| A10 structured parser | Matched json_records (json_parse_serialize separate) | Narrow generated record schema, exact input/output; general parser comparison pending |
| A11 BFS | Matched csr_bfs (legacy dijkstra_graph remains separate) | Large graph scaling, physical array representation and timing |
| A12 allocation | Matched alloc_u32_owned (binary_trees separate) | Single-owner C/Rust peer lane; native Simple release witness; larger live sets and memory metrics pending |
| A13 FP64 dot | Matched dot_f64 (spectral_norm separate) | Native representation and kernel-only timing; general inexact FP error policy separate |
| A14 blocked matrix multiply | Matched matmul_f64_blocked (matmul separate) | Physical FP64 layout, kernel timing, 512-dimension oracle not yet admitted |
| A15 recursion | Matched fib_i64 (queens separate) | Actual generated call path and native/JIT timing |
| A16 workers | Matched parallel_reduce_pool (fanout controls separate) | Native Simple provider witness and Go GOMAXPROCS 1/2/4; actual scaling qualification pending |

The original two executable numerical SSpecs live at
`test/05_perf/cross_language_suite/matched_lcg_u32_spec.spl` and
`test/05_perf/cross_language_suite/matched_array_u32_spec.spl`.
Their full execution and the end-to-end Simple fixture receipts require
the admitted rebuilt release runtime. An RC73 diagnostic run of the
standalone A01 kernel passed with an explicit interpreter receipt. RC73
crashed during HIR lowering of the standalone A02 source. Separately,
existing Linux P1 LLVM diagnostic object compilation and project-runtime
linking executed exact A01/A02 kernel controls successfully. This proves
component correctness, not admission of rebuilt release CLI artifacts.

### A03 and A05 matched complete-task rows

A03 `sieve_u8_10k`, `sieve_u8_1m`, and `sieve_u8_10m` use inclusive limits,
one byte per candidate, exactly one pass of Eratosthenes starting each composite
walk at p*p, followed by prime count, last prime and an ordered rolling digest
of all bytes (modulo 1,000,000,007). No unchecked Simple accesses. The legacy
fixed-size three-round sieve is not this lane.

A05 `search_i32_1k_linear`, `search_i32_1k_binary`,
`search_i32_100k_binary` and `search_i32_1m_binary` build ascending keys 2*i
and produce alternating exact-hit and adjacent odd-miss queries. Slot advances
by 48,271 modulo count. Both algorithms return the first matching index, or
-1. Compare equal input lengths/query counts before comparing algorithms or
languages; linear work is bounded at 100 million key/query pairs. Digest
encodes every returned index plus one in query order modulo 1,000,000,007.
Rust indexes checked slices, Simple uses ordinary checked array indexing.
C bounds and non-overflow follow from the loop guards; JS uses a typed array.

All these cases require exact LF output on every platform; legacy matched default-text rows retain their existing LF/CRLF admission. These are opt-in complete-task observations including allocation,
input construction, algorithm and result reporting. Physical Simple storage
and kernel-only/steady-state qualification remain separate evidence. Modern
SSpecs `matched_sieve_u8_spec.spl` and `matched_search_i32_spec.spl` cover
small/equality/square/boundary/duplicate/mixed query oracles independently.

### A13 and A15 matched complete-task rows

A13 `dot_f64_16k`, `dot_f64_256k`, and `dot_f64_8m` prepare two f64 arrays
of 1,024, 16,384, and 524,288 elements (total logical payload 16 KiB,
256 KiB, 8 MiB), from runtime count. Entries are (i mod 31 - 15)/8 and
((7*i) mod 29 - 14)/16. Accumulate left-to-right in f64, report exact signed
integer result scaled by 128. All intermediate products and partial sums are
binary-exact and below 2^53 after scaling, so the oracle is independent integer
arithmetic and fused contraction cannot change the result. The C fixture
requires binary64 double and disables contraction; no fast-math flags are
requested. General inexact reduction order/FMA/tolerance behavior is a
separate experiment. Rust/Simple indexing stays checked.

A15 `fib_i64_20`, `fib_i64_25`, `fib_i64_30`, and `fib_i64_32` use
runtime n and naive two-call recursion F(n)=F(n-1)+F(n-2), F(0)=0, F(1)=1.
No memoization, constant input, or global call counter. The n<=32 bound keeps
every value exact in signed i64 and JS Number; JS Number/Python integer
representation is disclosed rather than claiming hardware i64 equivalence.
The source recurrence's mathematical call count is 2*F(n+1)-1; actual
executed calls can differ due compiler optimization and require a diagnostic
witness. The oracle computes F iteratively outside timing.

Both families require exact LF output, include allocation/input construction,
kernel and result reporting in the complete-task row, and do not establish
kernel-only or warm JIT performance. Modern SSpec controls live in
`matched_dot_f64_spec.spl` and `matched_fib_i64_spec.spl`.

### A06, A09 and A14 matched complete-task rows

A06 uses i32 keys i*4, power-of-two capacity greater than 2*count, hash
k*65599 mod capacity, linear probing, update every third key and a query miss
every third query. The result binds hit/miss counts, query digest and final
key-order digest. This is not the idiomatic text Dict lane.

A09 uses scalar Adler32 over bytes (seed+i*17) mod 256, fixed modulus 65,521,
without accelerator or foreign hash substitution. The distinct SHA256
throughput lane retains its provider-specific identity.

A14 uses the same block size 16, f64 source fixture and independent output
digest in every peer. The n=17 row exercises a non-multiple tail. The n=512
case is not registered until its independent oracle and actual peers pass.

| ID | Case | Args | Exact LF output |
|---|---|---|---|
| A06 | map_i32_1k | 1000 4000 | map_i32=2666,1334,682271159,675617121 |
| A06 | map_i32_100k | 100000 1000000 | map_i32=666666,333334,39868895,422369412 |
| A09 | adler32_4k | 123 4096 | adler32=2904684650 |
| A09 | adler32_256k | 123 262144 | adler32=2909609443 |
| A09 | adler32_8m | 123 8388608 | adler32=1526250606 |
| A14 | matmul_f64_blocked_n17 | 17 | matmul_f64=914254697 |
| A14 | matmul_f64_blocked_n32 | 32 | matmul_f64=52531990 |
| A14 | matmul_f64_blocked_n128 | 128 | matmul_f64=460280814 |

| A10 | json_records_100 | 100 | json_records=100,1091,769627623 |
| A10 | json_records_10k | 10000 | json_records=10000,128891,74634022 |
| A10 | json_records_100k | 100000 | json_records=100000,1388891,698929900 |
| A12 | alloc_u32_owned_17 | 17 | alloc_u32_owned=853125421 |
| A12 | alloc_u32_owned_1k | 1000 | alloc_u32_owned=201818653 |
| A16 | parallel_reduce_pool_10k_w1 | 10000 1 | parallel_reduce_pool=327015189 |
| A16 | parallel_reduce_pool_10k_w2 | 10000 2 | parallel_reduce_pool=327015189 |
| A16 | parallel_reduce_pool_10k_w4 | 10000 4 | parallel_reduce_pool=327015189 |

The opt-in registry and observer selftest checks all 50 case configurations,
declared peer files, canonical numeric args, duplicate IDs and scoped LF policy.
Actual peer oracle and admitted execution evidence remain separate.

### Scoped JSON, ownership and worker candidates

A10 `json_records` compares the narrow, fixed record schema and complete input
contract, not the legacy parser or an arbitrary JSON library. See
[matched A10 JSON contract](../../../doc/03_plan/compiler/perf/matched_a10_json_contract_2026-12-02.md).
The generated-count rows use exact LF and all six source peers.

A12 `alloc_u32_owned` compares an explicit single-owner 16-u32 record, live set
at most one, C malloc/free and Rust Vec/drop. A16 `parallel_reduce_pool`
compares fixed total work with actual Simple runtime-pool handles and Go
GOMAXPROCS 1/2/4. These are narrow candidates, not qualified general garbage
collection, native-thread, fanout or scaling comparisons. See
[allocation and worker admission](../../../doc/03_plan/compiler/perf/matched_algorithm_alloc_workers_admission_2026-12-02.md).

The A12 peer scope is Simple native, C and Rust; A16 is Simple native and Go.
Other languages and interpreter mode are explicitly `unsupported` for these
rows rather than missing-tool or measured-zero results. For either Simple
candidate supply `SIMPLE_COMPILER_PROVENANCE` as the exact existing Stage 3
manifest or adjacent Stage 4 receipt. The runner invokes canonical self-hosted
and provenance validators; missing or invalid provenance withholds Simple
compilation and timing for these scoped rows. The ordinary suite's version
label does not meet this admission requirement.

After building, A12 Simple native executes the same executable with the
nonzero count and additional literal `witness` argument; the diagnostic
release-capacity check must pass and produce the exact ordinary digest bytes
before any timing. A16 Simple and Go execute the same normal numeric arguments
in a separate preflight; the Simple fixture only prints after provider-backed
worker completion, and Go configures GOMAXPROCS and joins the requested tasks.
The preflight is bounded by GNU timeout, hashes the executable before/after,
requires success, exact LF and empty stderr, and records `provider_witness_events`.
Exit 77 with empty streams means unavailable. Wrong output, nonempty error,
timeout or identity change refuses the timing; unavailable observer or
compiler provenance likewise produces no time. The artifact SHA is checked
again after measured execution. All warmup/measurement samples still validate
the ordinary oracle independently. The preflight warms a file/artifact cache:
these are execution task rows, not OS-cold launch or kernel/steady throughput
claims.

Run deterministic admission controls with
`--selftest-matched-provider-witness`. Passing those controls demonstrates the
runner contract, not an actual provider-backed Simple run. Current admitted
native integration and performance/memory qualifications remain pending.

### Additional initial matched workload cases

A04 uses iterative signed 32-bit heapsort with random, ascending, reversed
and duplicate-heavy distributions; the result must be ordered and agree
with a pinned order-sensitive digest and sum. A11 traverses a deterministic
directed CSR graph from one source with cyclic and unreachable vertices;
its oracle includes distance digest, reachable count and largest distance.
A07 assembles deterministic mixed UTF-8 fragments into a preallocated byte
buffer and consumes the complete byte result with a hash. This is the
matched byte-buffer lane, separate from idiomatic string/rope APIs. A08
decodes Unicode scalars from the same byte corpus and verifies count,
hash and search positions. The corpus includes ASCII, Korean,
supplementary characters and a combining sequence.

All six initial matched plan workloads are opt-in. For example:

```sh
sh test/05_perf/cross_language_suite/run_suite.shs --only sort_i32_1k,sort_i32_100k,sort_i32_1m,sort_i32_100k_sorted,sort_i32_100k_reversed,sort_i32_100k_dupes,csr_bfs_1k,csr_bfs_100k,csr_bfs_capacity_1k,csr_bfs_capacity_100k,string_bytes_10k,string_bytes_100k,string_bytes_1m,utf8_scalar_10k,utf8_scalar_100k,utf8_scalar_1m --runs 3 --warmups 1
```

These cases return a successful row only when the exact pinned oracle
matches the complete output. Correctness-only component execution and
reference peer smoke results do not establish Simple execution speed or
memory parity. Full modern SSpec runtime execution, rebuilt release
fixture artifacts, actual native/JIT/interpreter admission, warmup,
kernel timing, OS memory metrics and cross-target qualification remain
deferred until the release build lane is ready.

### Execution-only artifact reuse (opt-in)

Add `--reuse-matched-artifacts` to a matched, parameterized execution run only
when the build/runtime closure is already sealed. The cache has a private
invocation lifetime; it is deleted at exit, never read from another run, and
never applies to build-cost measurement or the default/legacy workload cases.

For each enabled native lane provide its complete input closure as a nonempty
GNU `sha256sum` manifest via `SUITE_MATCHED_SIMPLE_CLOSURE`,
`SUITE_MATCHED_C_CLOSURE`, `SUITE_MATCHED_RUST_CLOSURE`, or
`SUITE_MATCHED_GO_CLOSURE`. The manifest uses absolute paths or paths relative
to the repository root (the runner's working directory). It must include all
transitive source/import inputs, runtime libraries and headers, linker/sysroot/
compiler wrapper inputs, and any other selected build/runtime artifacts.
Generating a complete closure remains the responsibility of the provenance
producer: checksum validation proves listed bytes, not completeness. Preserve
the manifest and source/toolchain snapshot with the qualification receipt.
Do not use an incomplete manifest for a qualified run.

Each lookup checks the manifest contents and verifies every listed file,
then binds the fixture source bytes, resolved compiler executable bytes, exact
native command and backend, target host facts and process environment digest.
Output filenames are the only normalized command argument (the application
execution contract is independent of artifact filename). A successful build is
eligible only if its identity is unchanged after compilation. The cached
executable and copied output are checked by SHA-256 before use. No reuse is
attempted without a verified manifest, hash support, a matched case, or a
non-seed Simple compiler. Unverified inputs compile separately for each row
using the ordinary path; they do not gain qualification by default.

The opt-in SDN receipt adds `artifact_build_events` with workload/lane,
status (`built`, `hit`, `failed`, `changed`, `closure-unverified`,
`legacy-or-unadmitted`), key and artifact SHA-256 or `none`. These are build
admission data, not compiler timing samples. Each parameter row still executes
and checks its own exact output oracle independently. Run the deterministic
no-compiler control with `--selftest-matched-artifact-cache`.
