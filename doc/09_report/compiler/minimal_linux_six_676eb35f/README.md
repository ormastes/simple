# Six Linux native startup variants at 676eb35f

The retained x86-64 Linux Stage2 diagnostic compiler from run 47627857821 built both print companions normally using its matching runtime inputs. The four baseline applications and their corresponding C executables came from the earlier run at the same source commit. Each warm row comprises 101 checked launches on CPU 45.

| Artifact | File bytes | p50 ms | p95 ms | p95 interval ms | Process peak KiB |
|---|---:|---:|---:|---:|---:|
| m00-simple | 49,504 | 1.155 | 1.300 | 1.284–1.565 | 1308–1360 |
| m00-c | 14,360 | 0.979 | 1.192 | 1.133–1.315 | 668–1320 |
| m10-simple | 84,752 | 1.230 | 1.462 | 1.417–1.545 | 1308–1344 |
| m10-c | 14,520 | 1.056 | 1.184 | 1.161–1.345 | 668–1336 |
| m20-simple | 91,088 | 1.186 | 1.346 | 1.316–2.015 | 1308–1360 |
| m20-c | 14,528 | 1.006 | 1.174 | 1.143–1.464 | 668–1328 |
| m30-simple | 91,976 | 1.229 | 1.488 | 1.375–1.648 | 1308–1360 |
| m30-c | 14,528 | 1.085 | 1.239 | 1.224–1.456 | 668–1324 |
| leaf-simple | 84,392 | 1.258 | 1.440 | 1.410–1.543 | 1312–1356 |
| default-simple | 49,888 | 1.219 | 1.431 | 1.376–1.466 | 1304–1360 |

M00 returns immediately. M10 writes the literal greeting with checked output. M20 validates the argument `World` and exits silently. M30 prints `Hello World` using that argument. All greetings end with LF. The checked leaf companion uses the ordinary M10 fixture with its sole import directed to the tracked descriptor-write owner. The default companion uses the tracked default-text fixture. Both produced identical bytes on success. The checked leaf returned 1 on a failed stdout write and default print returned 0. M10-C serves as the checked-output comparator. The default print failure contract has no matching C row here.

The checked leaf saved 360 bytes relative to ordinary M10. Default text print saved 34,864 bytes and changed failed-write behavior. Their warm p95 intervals overlap the ordinary M10 interval.

## Sampling and interpretation

One untimed launch per artifact preceded 101 ten-artifact blocks in rotating order. Each sample measured native fork through direct exec and wait4 using CLOCK_MONOTONIC. The driver checked exact stdout, stderr and exit status. Preparing the fixture, starting the observer, and collecting memory run outside that interval. Private tmpfs copies were fully resident before and after sampling. This measures warm launch through exit. The p95 is sorted observation 96 of 101. The displayed rank interval uses observations 91 and 101, a distribution-free 95% interval under independent continuous samples. These single-session, interleaved launches may share scheduler effects.

A separate seven-run GNU time observation supplies the range of positive process-lifetime peak RSS readings. Peak RSS includes loader and runtime pages. The separate repository milestone observer saw the complete expected stdout before observed direct-child exit on 0 of 42 output-producing launches. The remaining output observations cannot establish a pre-exit milestone. Silent programs provide only the exit endpoint.

The repository per-file cold helper returned success on private M00 copies. On tmpfs, mincore reported all 13 pages resident both before and after the request. On 9p, mincore reported zero resident pages even after reading the entire warm copy, then returned the same result after the request. The local ext4 mounts were read-only. A validated cold-executable launch interval remains unavailable.

## Build provenance

Source `676eb35feeaf2c7c35576942681accd2d67ea7b5`, rejected Stage2 SHA-256 `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`. The normal LLVM one-binary build requested the standard optimization level and prod profile. Both builds opened the verified compiler-backfill and native-all companion archives. Their final mold commands passed the same-source supplemental C objects directly. The captured object identities and the leaf's exact import-only source difference accompany this report.

The leaf build took 16.287 s and peaked at 206,828 KiB sampled across its process tree. The default build took 9.489 s and peaked at 110,100 KiB. The build limits were 180 seconds and 4 GiB per build. Compiler product admission and Windows startup remain outside this observation.

Raw launch, separate lifecycle and output-observer samples appear in the adjacent TSV files. The artifact list includes launch arguments, expected stdout and per-file residency. Native clock probe SHA-256 `d45529890d9297471c120a4bdfba4813ae8b55367962a1df04a27eec6549e778`. The source-pinned repository milestone and RSS collector SHA-256 is `efe4512a26600cefa51a1dc88e1bcf1a08ab60702560bd7d31e7702b9c0910cf`.

The checked-output component isolates the code retained for byte conversion and records the failed-write control. [Checked Hello retention](checked-output/README.md)
