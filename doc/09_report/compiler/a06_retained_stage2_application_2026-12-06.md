# A06 map build, update and lookup on a retained Stage2 compiler

On Linux x86-64 under WSL, Simple, C and Rust agreed with an independent dictionary oracle on six valid argument pairs and rejected four invalid argument lists. Each valid launch exercised the full CLI, including construction, every-third-entry updates, lookups and ordered final digest. This evidence applies to a historical compiler whose full CLI smoke timed out. Current release admission, isolated kernel throughput and peak application memory remain open.

## Source and link

The application and both comparators came byte-for-byte from commit `676eb35feeaf2c7c35576942681accd2d67ea7b5`, under `test/05_perf/cross_language_suite/workloads/map_i32` and `src/app/compiler_perf/matched_map_i32.spl`. The retained compiler SHA-256 was `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`, from run 47627857821. The matching capsule identity was `8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`.

Normal LLVM native-build selected one-binary production mode, standard optimization, one thread and x86_64-unknown-linux-gnu. The frozen runtime source archive SHA-256 was `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`. The retained C-object cache archive SHA-256 was `bea22b85403460861ca1ccb1e1587986e827b37476349b40b4d7ba778cf20c00`. The capsule verifier checked all three file digests. The build opened the two staged archives, libsimple_native_all.a and libsimple_compiler_backfill.a. The captured final mold command linked 53 private runtime objects that matched cache digests, two fixture AOT objects and one Simple entry object. All 56 private inputs were copied and hashed during the link. System CRT and libraries were also selected. The matching capsule archives did not appear in the final link arguments.

Clang and rustc built the unmodified references at optimization level 3. The observed Simple build took 61.812 seconds with the runtime cache. Each diagnostic service had a 180-second wall limit, 4 GiB memory limit and zero swap allowance. The build controller had a 120-second child timeout.

| Application | ELF bytes | SHA-256 |
|---|---:|---|
| c | 16216 | `61de6ce1aa7e6b3ec53108a4ec00380ccd75940a2206631ef395822ea33fe3cb` |
| rust | 4492688 | `6acf0f9580df8acc52e5c90f7f101ffbb68562d881aa707bda153dd3e1a12d78` |
| simple | 84176 | `53baa02e5e6aa35a5cfbeb595059b2b76823e80437f5b19319040c44ed9c9bea` |

## Exact process controls

All three applications returned exit 0 and empty stderr for each case below. Every output shown ended in one LF. The oracle independently models final key/value state with a dictionary, walks the query sequence and folds both digests modulo 1,000,000,007.

| Count | Queries | Complete stdout line |
|---:|---:|---|
| 0 | 0 | `map_i32=0,0,0,0` |
| 0 | 7 | `map_i32=0,7,0,0` |
| 1 | 1 | `map_i32=0,1,0,12` |
| 3 | 8 | `map_i32=5,3,189569901,207387` |
| 17 | 73 | `map_i32=48,25,240232565,109385495` |
| 2048 | 8192 | `map_i32=5461,2731,836591147,640050151` |

The empty argument list and the pairs `01 1`, `1 -1` and `1000001 1` each returned exit 2 with empty stdout and stderr in all three applications. The receipt writer refused to overwrite its first record during the initial controls. The remaining controls used the retained binaries after their hashes were verified.

## Direct process timing

The controller pinned itself and its children to Linux CPU 0, used a monotonic clock around child launch, output capture and wait, and rotated the three languages through each round. One warm-up round per size was excluded. Each cell reports the median of nine successful fresh launches in milliseconds. Output, exit and stderr were checked on every launch.

| Count | Queries | Simple | C | Rust |
|---:|---:|---:|---:|---:|
| 17 | 73 | 2.487 | 2.321 | 2.627 |
| 2048 | 8192 | 3.038 | 2.420 | 2.672 |

### Raw wall times in nanoseconds

Each row lists rounds 1 through 9 in order.

| Count | Lane | Nanoseconds |
|---:|---|---|
| 17 | simple | 2541400, 2593201, 2487500, 2622100, 2481100, 2505500, 2485600, 2485700, 1495300 |
| 17 | c | 2363201, 2381000, 2276800, 2379900, 2399000, 1280300, 2309900, 2279100, 2320700 |
| 17 | rust | 2692300, 2727100, 2640101, 2586000, 2992001, 2626801, 2587700, 1547801, 1660601 |
| 2048 | simple | 3093300, 3136501, 2018900, 3435500, 3038101, 2009100, 3096900, 3002100, 3013000 |
| 2048 | c | 2529601, 1346100, 1531900, 2448101, 2420100, 2609400, 2366600, 2457800, 1593201 |
| 2048 | rust | 2780600, 2672000, 1747900, 2687400, 2609100, 2777801, 2613800, 2623601, 2999500 |

Raw controls, complete mold arguments, retained input digests, binary identities and controller records were saved under `C:/dev/wt-perf/a06-normal-ef38-20261206/normal-application/`.
