# Stage 2 matrix `compiler_cli_build` times out on throughput, not a hang (2026-12-05)

## Symptom

Bootstrap from pin `e816c36e78f` (aarch64, `bootstrap-from-scratch.sh --stop-after-stage3 --jobs=5`,
outer scope `MemoryMax=64G`) admitted Stage 2 and wrote `stage3-planner-admission.receipt`, then the
Stage 2 verification matrix reported:

```
task=compiler_cli_build|result=TIMEOUT|status=124|elapsed_seconds=14401|max_rss_kib=874468
task=test_runner_build|result=PASS|status=0|elapsed_seconds=667|max_rss_kib=3436116
```

The log's last progress line is HIR `done=314/4282 current=compiler.backend.linker.elf.shared_object`,
which reads like a hang on that module. It is not one: the same Stage 2 binary compiles
`shared_object.spl` alone (164-module closure) in 3m52s.

## Measured cause

The row runs the per-file worker pool (`[stage3-route] per-file worker pool + per-module link`) at
`[shard] threads=1 (requested 2, host max_threads bound=2, ... tree budget=32505856 kB, worker
budget=31457280 kB)`: the declared tree budget (31 GiB) fits exactly one worker at the HIR worker
estimate (30 GiB).

Each round re-decodes the SCV snapshot (50,006 entries), walks the closure, HIR-lowers one claim of ~64
modules, then runs MIR setup and codegen in 8-module batches:

| measure | value |
|---|---|
| completed HIR rounds | 15 (+1 in progress at the kill) |
| sum of round wall times | 14,172 s of the 14,401 s cap |
| mean round | ~930 s |
| modules per HIR claim | 64 (`claimed=64`) |
| HIR cache at the last round | `hits=944 misses=64` |
| closure | 4,282 modules |

At 64 modules per ~930 s round the row needs ~67 rounds, about 17 h serial, against a 4 h timeout.
`test_runner_build` passes only because its closure is ~240 modules (5 rounds).

Worker RSS measured in this run peaks near 12 GiB during MIR (`rss_mib=12004..12111`), far below the
30 GiB HIR worker estimate that caps the pool at one thread.

## Workaround in use

The row is not on the Stage 3 path. With `stage3-planner-admission.receipt` written, Stage 3 resumes from
the admitted Stage 2:

```
sh scripts/bootstrap/bootstrap-from-scratch.sh --jobs=2 \
  --resume-stage3-from-admitted=<pinned>/.simple/storage/build/bootstrap \
  --bootstrap-receipt=<pinned>/.simple/storage/build/bootstrap/stage3-planner-admission.receipt
```

## Fix directions (not done here)

- Price the HIR worker from measured RSS instead of the 30 GiB estimate, so a 31 GiB tree admits two.
- Raise the per-round claim, or keep the decoded SCV snapshot and closure across rounds (each round
  spends 50-170 s before HIR starts).
- The matrix timeout and round cost should be checked together: a row that needs 67 rounds cannot
  pass any fixed cap below ~17 h at one thread.
