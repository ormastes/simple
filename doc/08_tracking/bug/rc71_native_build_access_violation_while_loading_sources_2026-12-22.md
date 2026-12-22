# rc.71 native-build sometimes crashes with 0xC0000005 while loading or parsing sources

- Status: open
- Severity: P2
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f

## Symptom

The compiler process ends with 0xC0000005 before HIR. The shared README of the theme
lanes counts four cases on this day, each at a different file. Two are described here,
as reported by the lanes that ran them:

| Run | Where | Time | Peak memory | Afterwards |
|---|---|---|---|---|
| Vulkan lane, gpulink2 | loading sources | 183 s | 2.4 GB | the next build passed; only the test entry's commit state and documents had changed |
| hosted window manager lane, linkprobe 18:05 | parse, 10 of 83 files, last started `src/lib/nogc_sync_mut/io/dir_ops.spl` | 351 s | 1962 MB | one retry passed the parse phase; the tree had moved from cb7665f664e05 to 9f423d8d9440a |

The second run used `--threads 4` without `--low-memory`; the flags of the first
were not checked.

## Not known

- The cause. No crash dump or stack was taken.
- Whether it needs several threads. No run with one thread was tried.
- Whether current source does the same.

`[simple-runtime][error] rejected invalid array handle before dereference` appears in
the logs of at least 12 builds, among them ones whose programs passed, so it is not
evidence for this crash.

## Workaround

Retry the same build, at most twice, and keep each log.
