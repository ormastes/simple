# A10 phase isolation on the retained Linux Stage2 normal application object

**Date:** 2026-12-06. **Evidence:** diagnostic, not current release qualification.
The [normal A10 application report](a07_a10_a15_a01_retained_stage2_application_2026-12-06.md)
measured 828.0798 / 63.9671 / 55.4997 ms (Simple/C/Rust) for 100,000 generated
records, including startup, generation, parsing, digest and output. That task
does not identify the parser alone as the bottleneck.

## Exact identity and component construction

- Frozen Git commit `676eb35feeaf2c7c35576942681accd2d67ea7b5`.
- Rejected compiler SHA-256 `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`
  (run 47627857821 attempt 1, CLI qualification exit 124).
- The **exact emitted normal application's A10 kernel object** from capture-11368:
  `22-aot-2cbe76209056f0c979c785921dc592bed7cd26dcc494dee671e18bd9008f313a.o`,
  SHA-256 `5202db47f7dca2e98cd204aa9dd2e8d189bad545a63e9e7636ecd8828aadb80b`.
- The normal final linker supplied 53 canonical same-source C objects, two AOT
  fixture objects and generated entry. All 56 copied inputs were rehashed against
  the final link receipt. The isolated component uses those **same 53 C objects**,
  excluding the CLI AOT object and generated entry, plus the exact A10 kernel
  object. No historical runtime replacement or capsule binding is inferred.
- Independent C/Rust wrappers call the original peer parser sources and reproduce
  their generator/digest algorithms;
  Clang -O3 and rustc -C opt-level=3 -C panic=abort, Clang final relink with section
  GC and real system libraries. The Rust peer wrapper is compiled into a separate
  static library. No Simple app/kernel compilation or modification is performed.
- Relinked component ELF byte count and SHA-256:

  4490120 bytes, `e56461d34be71721b196242760a2b7e392a341206ace483b59bdf1f23654d7c0`.

## Phase boundaries and full oracle

The component directly invokes the existing exported generator, parser and digest
functions in the captured exact code. The measured phases are:

1. **Generate:** construct the entire input byte buffer using each language's
   existing generator algorithm, return the buffer. Full byte-for-byte validation
   and buffer release follow the clock.
2. **Parse:** consume previously generated/prepared exact same UTF-8 bytes, return
   flattened records. Full field-by-field and name-byte validation, then release,
   follow the clock. Generation and digest are excluded.
3. **Digest:** consume already independently verified flattened rows and return
   the polynomial digest. Compare the exact result outside the clock. Parsing
   and allocation of the prepared input are excluded.

The Python standard library generates compact exact JSON and independently
parses it, flattens all record fields and names, and folds the full values into
the expected digest. Every component process checks each lane's full generated
bytes, full prepared parse vector and digest before the measured phase. Phase
specific output is checked for every call, including warmups, and retained
prepared buffers/vectors are checked again at process completion. C/Rust use
their ordinary dense byte/integer representations; Rust's generator and parser
wrappers include Vec-to-boxed-slice ownership conversion (potential shrink or
reallocation) inside the timed call. Simple has the existing
runtime's native representation. Ownership release follows the clock using the
actual hosted array free owner; this does not establish equal cumulative
allocation, live memory or any RSS measurement.

| Records | Input bytes | Flattened integers | Digest | Input SHA-256 | Flattened little-endian i64 SHA-256 |
|---:|---:|---:|---:|---|---|
| 1 | 45 | 11 | 668659847 | `9d6c6ef250ec348d3e17b7c8f16964c8efe2eb979a877d5715fd6aa358d37527` | `a63db924a77859e644878d61a78dba94d9213d982a65739ac2396998e013ea72` |
| 1000 | 49171 | 11891 | 687680125 | `a3d4304b4fa129b5b08323dc37e8ce17d6cf58980ec34ba47785027601352d2a` | `bf656858f3608b61926e3d33db43fbec0eb9578cfdaeea73ce2313ec769f07ab` |
| 10000 | 511681 | 128891 | 74634022 | `2c6f4b77f3ac184fd062397db46f701345e395fbb25502f0ab9a3c23eb77ca95` | `07c2bc5bde955fb73ede9ce099864f9665a45183e02ae3ce430f9247399c29b0` |
| 100000 | 5316781 | 1388891 | 698929900 | `6416f8f86f530890feec1959664941d1a42026ef4cebcc9fb186be0d8ba6ad1f` | `c3f4fd3a806d19e3de5769a5902114bbeb92bd952c8c68c5769735f050ec2ac2` |

Twelve independent component process cells (four counts × three phases) completed
with exit 0 and empty stderr. The 1-record case is a correctness-only control.
Each other cell has one untimed call per lane, then five measured per lane in
rotating order, 135 measured and 36 warmup/control phase calls in aggregate,
excluding additional validation/setup calls. Guest CPU 49 (controller affinity
inherited by children), CLOCK_MONOTONIC, 4 GiB child address-space cap. No
startup or oracle construction included in the component intervals. No aggregate
application speedup is claimed: these separate in-process medians are not
additive or directly interchangeable with the fresh CLI task measurements.

## Measured medians

Milliseconds. Ratios are Simple / reference; below 1 is faster.

| Records | Phase | Simple | C | Rust | S/C | S/R |
|---:|---|---:|---:|---:|---:|---:|
| 1000 | generate | 3.5345 | 0.1874 | 0.1929 | 18.861 | 18.323 |
| 1000 | parse | 3.0601 | 0.1602 | 0.0706 | 19.102 | 43.344 |
| 1000 | digest | 0.1291 | 0.0802 | 0.0797 | 1.610 | 1.620 |
| 10000 | generate | 38.0921 | 2.0725 | 2.0044 | 18.380 | 19.004 |
| 10000 | parse | 35.9909 | 2.1557 | 0.9981 | 16.696 | 36.059 |
| 10000 | digest | 1.4252 | 0.9341 | 0.8911 | 1.526 | 1.599 |
| 100000 | generate | 471.7098 | 22.3075 | 19.2616 | 21.146 | 24.490 |
| 100000 | parse | 372.5928 | 25.2627 | 16.3449 | 14.749 | 22.796 |
| 100000 | digest | 15.6522 | 10.0917 | 9.8406 | 1.551 | 1.591 |

At 100,000 records the generator is 21.15× C and parser 14.75× C;
digest is 1.55× C. The generator is the largest of the three measured Simple
phases, with parser close behind. Both merit investigation. There is no supported
inference that tokenizer optimization alone closes the full-task 12.95× gap.

## Actual emitted-code attribution

These are **static relocation site counts**, not dynamic calls, measured
per-operation latency, allocation counts or causal percentages. The exact kernel
object's disassembly establishes the following:

| Function | Relevant static call sites |
|---|---|
| input generator | 8 rt_strcat_tagged, 5 rt_string_new, 1 rt_string_new_literal, 3 rt_raw_i64_to_string, 15 rt_string_free, 4 rt_array_push, 1 rt_string_bytes, 2 rt_array_len, 1 rt_bytes_u8_at |
| parse | 20 rt_string_new_literal, 20 matched_json_token, 12 rt_array_len, 6 explicit bounds slow-path sites, 6 rt_array_push, 4 rt_array_set, 10 rt_value_int_wide |
| token | 4 rt_string_len, 1 rt_array_len, 1 rt_bytes_u8_at, 1 string_byte_at, 1 whitespace helper |
| numeric parser | 4 rt_array_len, 5 rt_bytes_u8_at, 1 whitespace helper |
| whitespace helper | 2 rt_array_len, 1 rt_bytes_u8_at |
| digest | 3 rt_array_len, 1 rt_array_get, 1 rt_value_as_int_wide, 1 explicit bounds slow-path site |

The frozen C provider already makes each tagged concatenation with one
checked output allocation and direct left/right byte copies. The generator's
eight concatenation sites, repeated text construction and destruction, integer
formatting, conversion to word-backed byte arrays and push sites all merit
profiling. No claim that each site executes in every row or that a single runtime
routine dominates. The parser builds literal tokens using the existing immutable
literal cache; this is not evidence of twenty fresh allocations per record.
Repeated checked array calls and token metadata access remain candidate costs.
The digest has a much smaller measured gap despite its repeated array operations.

A generic interpolation composition optimization would need existing compiler
ownership, exact evaluation order, escaping, allocation/lifetime and provider ABI
proof; the present disassembly does not authorize it. Likewise packed-byte
selection, repeated guard hoisting and raw pointer access require admitted
representation, bounds, alias and runtime-owner proofs. Do not special-case
this fixture or substitute an alternate generator/parser to claim improvement.

## Evidence paths and limitations

Original host directory `C:/dev/wt-perf/a10-matching-capsule-20261206/`.
The normal link receipt is `execution/capture-11368/{args.json,inputs.json}`.
The new `component/` contains `run.py`, `timing.c`, `timing.rs`, exact peer
sources, `commands.json`, `link.log`, `artifact.json`, `kernel.elf`,
`kernel.disasm`, `timings.tsv`, `medians.json` and `oracles.json`.
The component source hashes are:

- `timing.c`: `44f269efe50eccac02817bcabcbed19cd1ed2ecea45c783a4d8153cb94541c6f`
- `timing.rs`: `660ff03ec0fb27de787877091f50cf4df90c9ae69245781eb28ed3656e452730`
- `bench.c`: `1cad5f2335d52133f3043960a141911f5d82927f88117d83e5e3d10897150f9b`
- `bench.rs`: `c7f6358621008aab54f83e9628d5cc20e97272013ccfb108b64f82f7494d327a`

No release qualification, current bootstrap admission, complete deployment size,
peak application memory, JIT or cross-target conclusion follows from this result.
