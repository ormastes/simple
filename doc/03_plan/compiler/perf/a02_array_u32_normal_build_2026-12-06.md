# A02 native array reduction on Linux x86-64

The retained Stage 2 compiler built the ordinary A02 command-line application. Simple, C and Rust each passed 12 controls for the array sum, count below 2³¹, count of nonzero elements, and argument errors. This diagnostic covers the producer from run 47627857821, attempt 1. Current release admission remains open.

## Build and final link

The compiler, application, C/Rust fixtures, and canonical C runtime sources came from revision `676eb35feeaf2c7c35576942681accd2d67ea7b5`. The compiler SHA-256 was `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`. Its verified capsule identity was `8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`. The compiler ran its hosted LLVM native-build entry with `--profile=prod --opt-level=standard --mode one-binary --threads 1`, the verified runtime path and `core-c-bootstrap`. The build controller ran under a 180-second deadline and a 4 GiB cgroup memory limit with swap disabled.

The final mold arguments identified 53 canonical C runtime objects, two application objects, the generated entry and no capsule archive arguments. Comparing the 53 runtime inputs with the same-revision A14 final link gave 49 byte-identical objects. The four remaining objects became byte-identical after replacing their private build-directory prefixes: `runtime_font.o`, `runtime_audio.o`, `runtime_image.o`, and `platform_async_linux_uring.o`. The retained A02 receipts preserve their original bytes and hashes.

| Executable | File bytes | SHA-256 |
|---|---:|---|
| Simple | 83,040 | `0f501e7f9f7d8945f1528435dc8f364d1ed6d9992bd0335b5fbc1a5fcfd4b9f2` |
| C, clang -O3 | 16,224 | `e4041ba40368bc3cbd11b4cf22b5571248bf62f8bb7bfa2c01bf7651b4dde13e` |
| Rust, rustc 1.100.0 opt-level 3 | 4,493,328 | `75ded8525d9309c02178dd51cd29f82279021ebf0152184c3cca76e1ab9ac663` |

## Semantics and bounds

A separate Python integer oracle generated each recurrence modulo 2³² and checked exact stdout bytes, empty stderr and exit status. Five valid cases covered the empty array, maximum seed, generated zero, a 17-element input and the maximum 2,097,152-element input. Seed 634785765 generated one zero and returned `array_u32=0,1,0`. At the maximum count, seed 123 returned `array_u32=4503522910404608,1049166,2097152`. Seven invalid cases covered missing or excess arguments, noncanonical decimal input, a negative seed, seed overflow and count overflow. Each exited 2 with empty stdout and stderr.

Disassembly of the linked Simple executable shows `rt_array_repeat` and `rt_array_set` in input construction. In the reducer, the guarded word-storage path checks the descriptor and index before a 32-bit load at eight-byte stride. The function also contains calls to `rt_typed_words_u32_at`, `rt_array_len` and `__simple_intrinsic_bounds_check`. These static sites describe available paths. The CLI controls exercise valid indexing and reject out-of-range input counts before construction. They do not count dynamic calls or deliberately force an out-of-bounds element read.

## Complete command-line task

After the other benchmark lanes released the timing slot, the controller pinned itself and its children to one WSL CPU. For seed 123 it rotated the three languages, ran one warmup and seven measured fresh processes per language and size, and checked all 72 outputs. The monotonic interval spans process creation through exit and captured output. It includes argument parsing, allocation, input generation, reduction and printing. Oracle calculation, validation and receipt writing occur outside the interval.

| Elements | Simple median ms | C median ms | Rust median ms |
|---:|---:|---:|---:|
| 4,096 | 2.6464 | 1.4905 | 2.6970 |
| 262,144 | 8.2626 | 3.7846 | 3.7653 |
| 2,097,152 | 53.5045 | 12.3480 | 11.1839 |

On the largest input the Simple task took 4.33 times the C median and 4.78 times the Rust median. These observations do not isolate the reducer or attribute the difference to checks, storage, or startup. No compiler or runtime optimization was made.

## Retained receipts

The evidence directory is `C:/dev/wt-perf/a02-ef38-normal-20261206/`. It contains the pinned sources, build and control scripts. Under `normal-application/`, `verified.json`, `source-runtime.json`, `artifacts.json`, `tools.json`, `capture-1158/{args,inputs}.json`, `runtime-peer-check.json`, `input.disasm`, `reduce.disasm`, `correctness.json`, and `timing.json` record the identities, final link, code paths, oracle results and individual timings.

## Bounds-check classifier follow-up

The measured reduction retains an explicit bounds check. Its machine code alone cannot identify which MIR proof prevented elimination. A separate source review found that the block pass recognized direct calls by spelling and accepted extra operands and result-producing instructions. The correction requires a discarded result and exactly two operands. Direct calls also require runtime origin. Malformed or unrecognized calls invalidate the cached length proof. The existing induction analysis and application measurements are unchanged.

The MIR unit specification exercises both recognized forms and checks that source, foreign, unknown-origin, result-producing and wrong-arity forms survive the real block pass. Independent review covered the code and assertions. Native execution of these controls remains unverified. The first optimizer-component build selected 484 source files and refused MIR worker admission under 4 GiB. The final attempt used the retained compiler, matching runtime and revised classifier with a 12 GiB aggregate cap. It selected 484 files, reported HIR worker admission, and reached its 225.070-second build limit (SIGTERM, no artifact). Raw receipts are under `C:/dev/wt-perf/a02-mir-owner-control-20261206/execution` and `C:/dev/wt-perf/a02-mir-owner-fixed-20261206/execution`.
