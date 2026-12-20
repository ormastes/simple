# A05 native search application comparison

The Linux x86-64 Stage 2 candidate from workflow 47627857821 built the frozen A05 linear and binary search application. All three languages produced the expected hit counts and index digests and rejected invalid inputs. The whole-process timings describe this rejected compiler on one WSL host. Current release qualification remains open.

## Build and input identity

The compiler SHA-256 was `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`, from commit `676eb35feeaf2c7c35576942681accd2d67ea7b5`. The entry and its C and Rust peers came from `test/05_perf/cross_language_suite/workloads/search_i32` at that commit. The Simple source module was `src/app/compiler_perf/matched_search_i32.spl`. The private fixture copied the entry to `src/bench.spl`.

The normal native-build command used one worker, the LLVM backend, entry closure, one-binary, prod profile and standard optimization. The verified runtime pair was supplied as core-c-bootstrap. The frozen runtime/ABI/C SDK archive SHA-256 was `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`, and the canonical retained C object cache SHA-256 was `bea22b85403460861ca1ccb1e1587986e827b37476349b40b4d7ba778cf20c00`. Each process inherited a 4 GiB address-space limit. The compiler exited zero within its 120-second deadline.

The final mold command named 56 private object inputs. Of these, 49 matched the retained C cache and 54 matched the postbuild C cache. The archive-open trace records both supplied archives. The final link named the private objects, system startup objects and system libraries directly. [Linker arguments and input identities](linker.tsv)

| Application | Build | ELF bytes | SHA-256 |
|---|---|---:|---|
| c | Clang 18 -O3 | 16,112 | `4cc5b87c06b4d7a973bf93b764e14541973d3221c79189638536ddb43ba68211` |
| rust | rustc 1.100.0 opt-level 3 | 4,493,200 | `ae5061bf0caccc808a39a17f4bbd7fd8a766a13114decd97a4dd6193927f0e64` |
| simple | LLVM prod/standard | 83,928 | `699a86ad35c8071e4aca2886c32a22ed8b7ef6efb98c306301aef0dde0b415c2` |

## Complete application measurements

For zero-based query k on a nonempty input of n sorted even keys, even k finds index (k × 48271) mod n, while odd k misses. Empty inputs always miss. The independent Python oracle computes each expected index directly and folds it into the specified digest. The application exposes the total hits and digest on stdout. Eighteen valid input and mode combinations and nine invalid argument lists were exercised in each language, checking exit status and both output streams. [Control transcripts](controls.tsv)

Fresh processes on CPU 45 included argument parsing, key construction, search, digest, output and exit. After one warmup per language and input, nine measured launches per language rotated execution order. A native parent measured from before fork through wait4. Each measured invocation also checked the oracle. Nearest-rank p95 is the maximum of nine measurements.

| Keys / queries | Mode | Simple p50 / p95 ms | C p50 / p95 ms | Rust p50 / p95 ms | p50 Simple/C | p50 Simple/Rust |
|---:|---|---:|---:|---:|---:|---:|
| 128 / 256 | Linear | 1.540 / 1.662 | 1.094 / 1.310 | 1.513 / 1.770 | 1.41 | 1.02 |
| 1,024 / 4,096 | Linear | 20.547 / 20.968 | 2.477 / 2.542 | 2.738 / 2.902 | 8.29 | 7.51 |
| 10,000 / 1,000 | Linear | 47.214 / 48.603 | 4.328 / 4.490 | 4.564 / 4.725 | 10.91 | 10.34 |
| 1,024 / 4,096 | Binary | 2.023 / 2.279 | 1.504 / 1.585 | 1.820 / 2.093 | 1.35 | 1.11 |
| 100,000 / 10,000 | Binary | 5.733 / 5.979 | 2.841 / 3.176 | 3.241 / 3.531 | 2.02 | 1.77 |
| 1,000,000 / 10,000 | Binary | 20.721 / 22.644 | 6.101 / 6.642 | 6.205 / 6.812 | 3.40 | 3.34 |

Simple uses runtime word slots for these keys. C and Rust allocate dense 32-bit keys. The whole-process figures include input construction. Each observation also records peak RSS from wait4 in KiB. [Measured and warmup observations](timing.tsv)
