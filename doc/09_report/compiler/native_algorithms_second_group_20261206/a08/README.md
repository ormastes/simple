# A08 UTF-8 traversal on a retained Linux Stage2 compiler

Simple, C and Rust passed 48 process controls on the exact UTF-8 traversal fixture. Each executable constructs and traverses a deterministic UTF-8 buffer, counts decoded scalars, hashes their values, and reports the number and last scalar index of U+1F642. These process measurements include startup, construction and printing. Current-release admission, isolated kernel cost and peak application memory remain open.

## Build and link

The compiler and all four fixture source files came from `676eb35feeaf2c7c35576942681accd2d67ea7b5`. The retained compiler came from smoke run 47627857821, whose full CLI qualification timed out. Compiler SHA-256 was `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`, and capsule identity was `8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`. Sources were `src/app/compiler_perf/matched_text_bytes.spl` and the Simple, C and Rust entry files in `test/05_perf/cross_language_suite/workloads/utf8_scalar/`.

Normal LLVM native-build used production profile, standard optimization, one-binary mode, one thread, and x86_64-unknown-linux-gnu. The verified matching capsule contains three files. The two staged archives opened were `libsimple_compiler_backfill.a` and `libsimple_native_all.a`. The final mold invocation selected 53 canonical runtime objects whose captured bytes matched the resulting frozen-source C runtime cache generation `211f29c94e8de9b291dad02f0800a08394aa092f`, two fixture AOT objects and the generated Simple entry object. System CRT and libraries also appeared in the link. The final command contained zero capsule archive arguments. Frozen runtime source archive SHA-256 was `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`.

The build process took 63.853 seconds with the runtime object cache. The service had a 180-second wall-time limit and a 4 GiB memory limit with swap disabled. Clang used -O3 and rustc used opt-level 3.

| Application | ELF bytes | SHA-256 |
|---|---:|---|
| simple | 75776 | `1a947c547132288b55dd8d8d768f7ec0e5512a032a92b4cc020edf7d3b2479ac` |
| c | 16296 | `2f03fa78067e6c54c2e6e22ceff98b42afcaea51a90fd59cb8aca24ab32181a9` |
| rust | 4493448 | `98915361e03dd50fda52163c54c4ba0ba93885463e2d0fb298d0f72d03edb321` |

## Complete CLI oracle

The independent oracle assembled the six fragments from Unicode code points, encoded the concatenation as UTF-8, and decoded it with Python. The fragments were ASCII a, Korean U+D55C, supplementary U+1F642, e followed by combining U+0301, ASCII Z and space. Each row returned exit 0, empty stderr and the line shown with one LF. Prefixes 0 through 7 cover every fragment boundary and wraparound.

| Fragments | Complete stdout |
|---:|---|
| 0 | `scalar_count=0 hash=0 hits=0 last=-1` |
| 1 | `scalar_count=1 hash=97 hits=0 last=-1` |
| 2 | `scalar_count=2 hash=67327 hits=0 last=-1` |
| 3 | `scalar_count=3 hash=8948415 hits=1 last=2` |
| 4 | `scalar_count=5 hash=563762744 hits=1 last=2` |
| 5 | `scalar_count=6 hash=852919043 hits=1 last=2` |
| 6 | `scalar_count=7 hash=732393888 hits=1 last=2` |
| 7 | `scalar_count=8 hash=943598760 hits=1 last=2` |
| 73 | `scalar_count=85 hash=885564652 hits=12 last=79` |
| 8192 | `scalar_count=9557 hash=465751885 hits=1365 last=9550` |
| 1000000 | `scalar_count=1166667 hash=119414541 hits=166667 last=1166664` |

Missing arguments, an extra argument, -1, 01, and 1000001 returned exit 2 with empty stdout and stderr in all three executables. This CLI accepts a fragment count. Malformed byte sequences are outside its input domain.

## Wall time per complete process

The controller and children used CPU 0 under WSL. For each size, it rotated language order and excluded one warm-up launch per language. Every measured launch checked stdout, stderr and exit against the oracle. The monotonic interval includes process creation, output capture and wait. Each median uses nine launches.

| Fragments | Simple ms | C ms | Rust ms |
|---:|---:|---:|---:|
| 73 | 2.068500 | 1.719000 | 2.607100 |
| 8192 | 3.416200 | 1.734500 | 2.281200 |
| 1000000 | 132.324900 | 18.968400 | 19.859100 |

| Fragments | Lane | Measured nanoseconds in round order |
|---:|---|---|
| 73 | simple | 2451500, 2587800, 1424600, 2446000, 2117700, 1844100, 2068500, 1912800, 1984000 |
| 73 | c | 2293200, 2295200, 1243200, 2322700, 1597700, 1719000, 2619600, 1517300, 1453900 |
| 73 | rust | 2621300, 2581200, 2650900, 2607100, 2539400, 2096900, 2945600, 2678000, 1913800 |
| 8192 | simple | 3780000, 3416200, 2316800, 3305300, 4337900, 4152800, 2612900, 4111900, 3049900 |
| 8192 | c | 1714600, 1328000, 2422800, 2459300, 1734500, 1807300, 1773300, 1727900, 1643500 |
| 8192 | rust | 2204900, 2581100, 2643200, 2636300, 2020200, 2250700, 2281200, 2149800, 2739500 |
| 1000000 | simple | 132915200, 131543600, 138636000, 131232900, 132324900, 130420400, 130588900, 141587500, 135036900 |
| 1000000 | c | 15351900, 18968400, 20405000, 16543400, 20105900, 21072500, 20859800, 16558200, 17678900 |
| 1000000 | rust | 22475800, 18346900, 19646300, 18851200, 22962600, 22551700, 19859100, 17687400, 22849900 |

Raw process records, the complete captured linker arguments, input hashes and timing samples accompany this report. The original owner directory is `C:/dev/wt-perf/a08-normal-ef38-20261206/normal-application/`.
