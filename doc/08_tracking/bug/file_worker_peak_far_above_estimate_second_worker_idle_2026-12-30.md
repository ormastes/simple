# A file worker's measured peak is four times its estimate, and the second worker stays idle

- **Id:** file_worker_peak_far_above_estimate_second_worker_idle_2026-12-30
- **Severity:** P2
- **Status:** open
- **Kind:** performance (self-hosted native-build, `src/app/cli/native_build_main.spl`)

## Measured

`simple_build_runner` for linux-x86_64, rc.84 compiler, 16 GB hosted runner, `build_threads=2`
(run 51746282896, job 160076637228, 2 h 36):

| Log value | Value |
|---|---|
| workers asked for | 2 |
| `peak_live_workers` | 1/2 |
| units done by owner 0 | 64, all of them |
| static estimate per worker | 3,250,585 kB |
| measured worker peak commit | 13,726,639 kB (`source=per-pid`) |
| budget for all workers | 11,038,668 kB |
| largest RSS printed in the log | 4174 MiB |

## Effect

The pool prices a worker at the larger of the estimate and the measured peak. 13.7 GB is above the
11.0 GB budget, so after the measurement a second worker cannot be admitted, and the build runs on one.

## Not known

- Why the commit peak is more than three times the largest RSS in the log. The two may not measure the same processes.
- Why no second worker started before the peak was measured.
- Whether current compilers behave the same. The pool rules changed after rc.84.

`platform-wide-tools-rc.yml` deletes the `*.peak_kib` records from its cache, so every run starts without a known peak.

## Next step

Read the reason that `shard_pool_admission_note.spl` now prints, in a tools run with a current compiler.
Then compare commit and RSS of one worker. Do not raise the worker count before that.
