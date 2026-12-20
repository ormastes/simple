# Retained Linux Stage2 application diagnostics: A07, A10, A15 and A01

**Date:** 2026-12-06. **Status:** measured retained-compiler diagnostic, not release admission.
This report complements the A03/A04/A11 and A05/A08/A13/A12 application evidence. Four
ordinary native fixture applications used the retained rejected compiler from Linux
smoke run 47627857821 attempt 1. That smoke failed full CLI qualification (exit 124).
The execution mode here is native LLVM AOT, not JIT, interpreter, seed substitution,
or qualification of the moving release branch.

- Frozen source commit: `676eb35feeaf2c7c35576942681accd2d67ea7b5`
- Producer SHA-256: `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`
- Source snapshot SHA-256: `95a260a2c64da5da27e0b787a2ac25acd6456908c2d50efe59ce19404a5da56e`
- Matching runtime capsule identity: `8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`
- Supplemental frozen C runtime source archive SHA-256: `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`
- Retained C object cache tar SHA-256: `bea22b85403460861ca1ccb1e1587986e827b37476349b40b4d7ba778cf20c00`

## Artifact construction and actual link

The normal native-build route used x86_64-unknown-linux-gnu, LLVM, prod profile,
standard optimization, one-binary mode, one thread, entry closure and
core-c-bootstrap with the verified runtime path, no bootstrap delegation or stub
fallback. The C and Rust peers use Clang -O3 and rustc opt-level=3 respectively.
Build controllers were bounded to 180 seconds and 4 GiB; these are not measured
lifecycle peak memory. Builds could overlap other correctness work; timings below
occurred sequentially after build and guard work released their CPU window.

The matching three-file runtime capsule was verified and two archives
(libsimple_native_all.a and libsimple_compiler_backfill.a) were observed opened during
the normal build. Neither archive occurs among the captured **final mold linker
arguments**. Every final capture contains 89 arguments and 56 copied private inputs:
two AOT fixture objects, generated entry object, and 53 canonical C runtime objects.
System CRT and libraries also occur in the actual command. Captures provide final
input identity, not mere archive-open inference. All copied private object hashes
match their manifests. Two observations of A15 captured the same AOT object hashes.
The normal applications are not claimed to use the retained capsule as their final
runtime implementation.

| Workload | Final capture directory | Kernel AOT object SHA-256 |
|---|---|---|
| A07 | `capture-10735` | `0aa66554d2cc195d0e6d1c2d33d38d21bd8435812ec1096d90fa85c74f3611f5` |
| A10 | `capture-11368` | `5202db47f7dca2e98cd204aa9dd2e8d189bad545a63e9e7636ecd8828aadb80b` |
| A15 | `capture-10809` | `2ee66e229253aad669bd3b9a55921062a6f6c2afe4d5f0e93a5500c4575adefd` |
| A15 | `capture-10814` | `2ee66e229253aad669bd3b9a55921062a6f6c2afe4d5f0e93a5500c4575adefd` |
| A01 | `capture-11422` | `1b6f099180ea1922feabc7f1b1d9cfed1eb752647e0a67db5ccc4ffcd4aeb5d2` |

## Exact fixture sources

The four source files for each application are the unchanged Git blobs at the
frozen source commit. The fixture peer directory is
`test/05_perf/cross_language_suite/workloads/` and the kernel owner is
`src/app/compiler_perf/`. Locally copied `src/bench.spl` and
`reference/bench.c`, `reference/bench.rs` retain the corresponding exact fixture bytes.

| Workload | Kernel owner / peer fixture | File | SHA-256 |
|---|---|---|---|
| A07 | `matched_text_bytes.spl` / `string_bytes` | `src/app/compiler_perf/matched_text_bytes.spl` | `413c124c197e4b4f02de5e54009407d36b492884128d3cf42e84b0e096ba9674` |
| A07 | `matched_text_bytes.spl` / `string_bytes` | `src/bench.spl` | `5b02a9597b42c52a86e07f63f16a2190cf0f6c1c035826cc193e9145463189ae` |
| A07 | `matched_text_bytes.spl` / `string_bytes` | `reference/bench.c` | `780a880110d73cb024e0ff24d0644818a03a61eca57cf10f617c6ea12a0521fc` |
| A07 | `matched_text_bytes.spl` / `string_bytes` | `reference/bench.rs` | `091e51145659944b95779389af4219bbc5e95b7fe03ff10a9e8cee9e06ade2dc` |
| A10 | `matched_json_records.spl` / `json_records` | `src/app/compiler_perf/matched_json_records.spl` | `6dc12ba06bd76446e9e1bbd2450d0da47db4ec84aa491a00b252c91e47251ef5` |
| A10 | `matched_json_records.spl` / `json_records` | `src/bench.spl` | `5997b3e94b2e0cca2f8a2718dbe851f4aa65a94a442b7629b44da28463e58f82` |
| A10 | `matched_json_records.spl` / `json_records` | `reference/bench.c` | `1cad5f2335d52133f3043960a141911f5d82927f88117d83e5e3d10897150f9b` |
| A10 | `matched_json_records.spl` / `json_records` | `reference/bench.rs` | `c7f6358621008aab54f83e9628d5cc20e97272013ccfb108b64f82f7494d327a` |
| A15 | `matched_fib_i64.spl` / `fib_i64` | `src/app/compiler_perf/matched_fib_i64.spl` | `9ab2b67c00db2a0b7a38f6f44eca3d686f599ec154692d20f8a673db35f8e7bb` |
| A15 | `matched_fib_i64.spl` / `fib_i64` | `src/bench.spl` | `f23b473c0a112d9ca5e98f2de17af93e7b042cdb4a0ef9949f5299a82b9f7f98` |
| A15 | `matched_fib_i64.spl` / `fib_i64` | `reference/bench.c` | `e3cef2bd5457c2d6942bccc76ff3b1770f54cfa42ba754106aa53b45922ea627` |
| A15 | `matched_fib_i64.spl` / `fib_i64` | `reference/bench.rs` | `76ce521e916b2389084ab52af8eac7f3bb1b0542beb9f2085af871a61f58a11f` |
| A01 | `matched_lcg_u32.spl` / `lcg_u32` | `src/app/compiler_perf/matched_lcg_u32.spl` | `9a989a2b66f3688e4624334dbff9892078fe207710f04cf319d163c704539258` |
| A01 | `matched_lcg_u32.spl` / `lcg_u32` | `src/bench.spl` | `c2b7554fd7bb475e622377f68325a9cb7660727074d06829e0f68158d03d50e6` |
| A01 | `matched_lcg_u32.spl` / `lcg_u32` | `reference/bench.c` | `e345471bff2dd80a768af20d72635c77f3b7a21ffd0d2b6b3ebdabe381f2c9a6` |
| A01 | `matched_lcg_u32.spl` / `lcg_u32` | `reference/bench.rs` | `242d512b2564925551fccb10ea466118ec7d38b64bf5d15335bd312215e9cac9` |

## Artifact file sizes

These are standalone file lengths, not stripped equivalence, complete deployment
closure, installed disk allocation or memory.

| Workload | Lane | ELF bytes | SHA-256 |
|---|---|---:|---|
| A07 | simple | 75200 | `ed22b70476c988bc9fa4bd089031308c12b4f78f7e3e0d0eb2796cc8f12964eb` |
| A07 | c | 16296 | `172df0c3bc95dec3711dece211c35710ab12342080b6f89d01caa8156269ecff` |
| A07 | rust | 4492616 | `9d5ee6c392df58eeda77c4200e3439f0b6aa51e6c1948ddb97b3816452d57e62` |
| A10 | simple | 91320 | `b7479209f4b98c1eab3973da4aecc2ad12d5b7dc452d97d3579486af48997aa2` |
| A10 | c | 16408 | `c10713599ca88d27c8986706e7827afe52dd8c2b3704d25d58aaf730827eb877` |
| A10 | rust | 4500784 | `62f998210f0e62848e239d1014d50e48f0a847396ef90d33d5270b92d6b16d70` |
| A15 | simple | 70832 | `76cdaa551e9d85016f226f328d187e726bd2b8823531e10a5a9386fe92d1ed12` |
| A15 | c | 16040 | `204cb93528d2366bd993b493b978f4de99cc8147e475d58c4d92cfd0c2187a7f` |
| A15 | rust | 4492488 | `4525e7c2a6430c6f354622cd670ca2d8252493fca18ad6f94627539d4a0f817c` |
| A15 | kernel | 25480 | `6e9e6eb59aefb17b2339b8f1ff782ce74203ba6f2bb40295c8f16dcf419508fb` |
| A01 | simple | 71208 | `506c1f3861ef7e51d20ac5d186ece21210264ca5ee262e37ec8937ac2dd9fd01` |
| A01 | c | 16128 | `39e1bf0babdd8ef502873d070b097aa01b66e63f1c40edefbe79d52e115476e8` |
| A01 | rust | 4492640 | `7bdb77818507a460bed88c3efe5a2f07ae3d1cf263f22e58e95ce0e9ba252951` |

## Correctness and observed boundaries

### A07 — byte buffer construction and consumption

All 48 ordinary CLI controls passed. Eleven valid fragment counts (0 through 7,
73, 8192, 1,000,000) and five invalid argument forms were checked in each language.
The independent Python oracle assembled six fragments from Unicode code points
(ASCII a, U+D55C, U+1F642, e plus U+0301, ASCII Z and space), then encoded and folded
the entire UTF-8 byte buffer using multiplier 131 modulo 1,000,000,007. One million
fragments returns exactly `text_bytes=2166669 hash=778743294
`. The CLI exposes the
length and digest, not the actual byte buffer. Invalid missing, extra, negative,
leading-zero and above-limit counts return 2 with empty output streams. This
fixture consumes a preallocated byte buffer, not a general string-builder API.
Malformed byte input is outside the CLI domain.

### A10 — matched fixed-schema JSON

All 99 ordinary CLI controls passed. The generated count cases 0, 1, 2, 17, 1000,
10000, 100000 exercise the exact source generator, parser, flattened records and
digest. For each, an independent Python generator builds records with id i,
name item_i, val (37*i+13)%1000, and alternating boolean. It flattens the row count,
id, val, boolean, name length and each name byte, then folds all values with
multiplier 131 and +1 modulo 1,000,000,007. These generated cases expose count,
flattened field length and digest, not each raw field individually.
Five direct --json cases (empty, whitespace, multi-record, boundary unsigned
i32 integer and 1024-byte name) compare **every returned field and name byte**
via Python's JSON parser and independent flattening. Fourteen malformed or
out-of-subset JSON cases and seven invalid CLI argument forms return exact exit
2 and empty output streams. The subset is deliberately fixed ordered keys,
unsigned canonical i32 decimal, raw names [a-z0-9_]*, booleans and JSON whitespace;
valid general JSON forms outside that subset are not accepted. This is not a
general JSON library comparison. The largest output is:

- 0 records: `json_records=0,1,1` plus LF.
- 1 records: `json_records=1,11,668659847` plus LF.
- 2 records: `json_records=2,21,368883628` plus LF.
- 17 records: `json_records=17,178,405547153` plus LF.
- 1000 records: `json_records=1000,11891,687680125` plus LF.
- 10000 records: `json_records=10000,128891,74634022` plus LF.
- 100000 records: `json_records=100000,1388891,698929900` plus LF.

A10 measures the complete generated-record task, including construction, parsing,
digest and result formatting, not separately prepared parser or digest kernels.
No allocation or call-count attribution follows solely from the task result.

### A15 — scalar recursive Fibonacci

All 117 ordinary CLI controls (every n=0..32 plus six invalid arguments in each
language) passed against an independent iterative Fibonacci oracle. A second
prepared scalar-call diagnostic relinks the exact captured A15 kernel AOT object
using Clang with section GC, same captured runtime-named objects (43 supplied,
not independently required), and two separate C/Rust recursive kernel peers.
This has its own ELF identity. It excludes process startup, argument parsing and
formatting; each result is checked outside the clock. All 35 kernel input points
-1..33 returned the correct result in all three lanes, including the two invalid
sentinels. Task and kernel samples are not pooled.

### A01 — wrapping scalar recurrence

All 132 ordinary CLI preflight controls passed: 35 valid and nine invalid argument
pairs/forms per language, compared to an independent affine-composition oracle
using exponentiation by squaring modulo 2^32 and exact expected stdout/exit/stderr.
The task measures the original recurrence application, including launch, argument
parsing and formatting. No separately prepared current kernel timing is claimed.
The three timed inputs use seed 1234567 and iteration counts 0, 1,000,000 and
10,000,000. The 0-iteration row includes normal application startup, not an empty
main.

## Measurements

All task launches are direct fresh processes with artifacts copied to guest tmpfs
outside the timed region. Monotonic process creation through exit and output
capture are included. A07 pinned CPU 0; A10, A15 and A01 pinned CPU 49. The lanes
rotated order, verified exact results and excluded one warmup per lane/input.
A07 and A10 use nine observations per cell (81 measured each), A15 uses seven
observations per cell for both boundaries (126 measured), A01 seven (63 measured).
There are 351 measured observations in total; the two A15 channels remain
distinct. These small diagnostic samples support descriptive medians, not
production p95/p99 or universal language rankings.

Time ratio = Simple / peer time, below 1 is faster. Values are milliseconds.

| Workload | Boundary | Input | Simple | C | Rust | S/C | S/R |
|---|---|---:|---:|---:|---:|---:|---:|
| A07 | task | 73 | 2.5541 | 2.3568 | 2.6151 | 1.084 | 0.977 |
| A07 | task | 8192 | 3.2956 | 2.4330 | 2.6653 | 1.355 | 1.236 |
| A07 | task | 1000000 | 110.9973 | 20.2031 | 23.5241 | 5.494 | 4.718 |
| A10 | task | 1000 | 9.5765 | 2.1374 | 3.0994 | 4.480 | 3.090 |
| A10 | task | 10000 | 79.2260 | 7.5723 | 7.0353 | 10.463 | 11.261 |
| A10 | task | 100000 | 828.0798 | 63.9671 | 55.4997 | 12.945 | 14.920 |
| A15 | task | 16 | 2.5388 | 2.3426 | 2.7023 | 1.084 | 0.939 |
| A15 | task | 24 | 2.6649 | 2.4797 | 2.8329 | 1.075 | 0.941 |
| A15 | task | 32 | 12.6332 | 10.7000 | 11.5209 | 1.181 | 1.097 |
| A01 | task | 0 | 2.4784 | 1.7350 | 2.5842 | 1.428 | 0.959 |
| A01 | task | 1000000 | 2.6330 | 3.2275 | 2.7687 | 0.816 | 0.951 |
| A01 | task | 10000000 | 4.5680 | 11.4314 | 4.0281 | 0.400 | 1.134 |
| A15 | kernel | 16 | 0.0043 | 0.0043 | 0.0044 | 1.000 | 0.977 |
| A15 | kernel | 24 | 0.2015 | 0.2015 | 0.2011 | 1.000 | 1.002 |
| A15 | kernel | 32 | 9.9716 | 9.9892 | 9.8531 | 0.998 | 1.012 |

The largest A07 task is 5.49x C; the largest A10 task is 12.95x C and 14.92x Rust.
The largest A15 scalar kernel is close to both peers in this measurement but its
complete task is slower. A01 at ten million iterations has a faster task median
than this C peer and a slower median than Rust; it is not a general integer
language speed claim. A07 and A10 lack a measured prepared kernel interval in
this current diagnostic. Runtime memory, deployment closure, cold cache startup
and release/current compiler qualification are unavailable here.

## Retained evidence

The original controlled receipts are retained outside the repository in the
following owner directories (not a claim that these host paths are portable).
This report records exact identifiers and results; raw observations and source
authority accompany the diagnostic files.

| Workload | Owner root under `C:/dev/wt-perf/` | Primary evidence |
|---|---|---|
| A07 | `a07-normal-ef38-20261206/` | `report-ready/README.md`, `controls.json`, `timing.tsv`, `fixture-digests.tsv`, `link-argv.json`, `link-inputs.json` in report-ready; original normal-application capture and objects |
| A10 | `a10-matching-capsule-20261206/` | `source-authority.json`, `normal.py`, `timing.py`, `execution/application-calls.ndjson`, `oracle.json`, `timing.ndjson`, `timing-medians.json`, `build-result.json`, `artifacts.json` and capture-11368 under execution |
| A15 | `a15-stage2-676eb35f/` | `report-ready/README.md`, `controls.json`, `kernel-controls.json`, `kernel-input.txt`, `timings.tsv`, `executables.txt` in report-ready; original normal-application captures and objects |
| A01 | `a01-stage2-676eb35f/` | `normal-application/report.json`, `oracle-results.json`, `task-timings.tsv`, `task-medians.json`, capture-11422 in normal-application |

A10's initial timing controller stopped before any observation due to a circular
Python module import. The changed timing-only controller used an independently
computed oracle and reused the exact already-checked three ELF files, with no
application rebuild or reuse of a failed sample.

Next, use the actual A10 emitted generator/parser/digest bodies and separate
prepared controls only where their existing ABI and runtime binding permit.
Do not infer its bottleneck from this complete task alone or rewrite the
matched benchmark to improve reported performance.
