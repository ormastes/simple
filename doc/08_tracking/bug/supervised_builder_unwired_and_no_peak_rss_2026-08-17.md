# Supervised builder: not yet wired to a front end, and peak RSS is always 0

- **Filed:** 2026-08-17
- **Status:** OPEN (reopened 2026-12-23, vpclean-l1). No caller, and the peak reported for a small child is the footprint of the parent interpreter. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.
- **Previous status:** FIX IMPLEMENTED, VERIFICATION PENDING (2026-11-03, branch work/mem-child-rusage).
  Extern `rt_process_last_child_peak_rss_kib() -> i64` (-1 = not measured) added in the C runtime
  (`runtime_process.c`: POSIX wraps `rt_fork_parent_peak_rss_bytes` = wait4 `ru_maxrss`; Windows reads
  `PeakWorkingSetSize` from the child handle before close) and the Rust twins
  (`runtime/src/child_peak_rss.rs`, interpreter `system.rs` bounded/timeout loops use `wait4` on unix and
  `GetProcessMemoryInfo` on Windows). Simple API: `process_last_child_peak_rss_kib()` in `process_ops.spl`.
  Spec: `test/01_unit/lib/nogc_sync_mut/io/process_child_peak_rss_spec.spl` (200 MB child -> [180,400) MB).
  Verify after a seed redeploy: `bin/simple test test/01_unit/lib/nogc_sync_mut/io/process_child_peak_rss_spec.spl`.
  NOT done here: threading `peak_rss_kib` into `TestFileResult` / `BuildUnitOutcome` (R6/R5 reporting), builder
  front-end wiring (Gap 1), Win32 owned-observation rusage (still ENOTSUP in `runtime_process_owned.c`).
- **Domain:** compiler / driver
- **Severity:** P2

Tracks the parts of `doc/02_requirements/compiler/supervised_builder.md` that
`ParallelBuilder.build_supervised()`
(`src/compiler/80.driver/driver_build/parallel.spl`) does **not** yet satisfy.
The mechanism exists and is unit-verified; these are the gaps between it and the
requirement, stated rather than left to be discovered.

## Gap 1 — R8: no front end calls it (the important one)

`build_supervised()` has **zero callers in `src/`**. Both entry points named by
the requirement still use the in-process paths:

- `driver_aot_native_output.spl` calls `ParallelBuilder` via `build()` /
  `build_parallel()`, and constructs its config with
  `ParallelBuildConfig.default()` — for which `unstable` is `false`.
- the bootstrap path does not construct `ParallelBuildConfig.bootstrap()`
  anywhere yet.

So `ParallelBuildConfig.unstable` and `unit_timeout_ms` are currently *declared
and honoured by the supervisor*, but nothing selects the supervisor. Until a
front end branches on `config.unstable`, a real build still dies with its worker.

This lane owned exactly one file (`parallel.spl`) and
`driver_aot_native_output.spl` is owned by another lane, which is why the wiring
is filed rather than done. The wiring is a branch at the fan-out site:
`if config.unstable: builder.build_supervised(...) else: builder.build_parallel(...)`,
plus failing the link closed on `outcomes.all_ok() == false` and printing
`outcomes.summary()`.

## Gap 2 — R5: `peak_rss_kb` is always 0

`BuildUnitOutcome` carries `peak_rss_kb` and `attribution_line()` prints it, but
`build_supervised()` passes `0` at every construction site. There is no
`rt_process_*` primitive exposing a child's `ru_maxrss`; `wait4(2)` /
`getrusage(RUSAGE_CHILDREN)` are not surfaced to Simple. Wall time (`wall_ms`) IS
recorded and is real, so the "which file is slow" half of R5 works; the "which
file is fat" half does not. Reporting 0 is deliberate — inventing a number would
be worse — but a reader should know it is a placeholder, not a measurement.

## Gap 3 — R6: no resume

`build_supervised()` attempts every unit every time. Skipping units already `OK`
needs the per-unit interface digest that `action_key.spl:197-204` implements and
nothing calls; the current `cache_scope_root` hashes the whole loaded source
closure, so one edit drops reuse to zero. Unchanged by this work, restated here
so the supervised path is not mistaken for incremental.

## Gap 4 — acceptance fixture not built

The requirement's acceptance criterion is a six-module fixture compiled in ONE
run. What exists instead is the unit-level proof: real children that really die
by SIGSEGV / SIGKILL / SIGTERM, plus a timeout and a missing-artifact case, in
`test/01_unit/compiler/driver/supervised_build_survives_worker_death_spec.spl`
(4 examples) and
`test/01_unit/compiler/driver/supervised_build_outcome_class_guard_spec.spl`
(5 examples). Both include the requirement's negative control by ablation: with
`parallel_supervised_argv()` reverted, 2 of 4 examples go red. The end-to-end
fixture over real `.spl` modules waits on Gap 1.

## Also filed separately

`doc/08_tracking/bug/rt_process_wait_discards_signal_number_2026-08-17.md` — the
runtime folds every signal death to -1; the supervisor works around it with a
shell interposition that costs one extra fork+exec per unit.

## Why Gap 1 is not a one-line wiring change (investigated 2026-08-17)

Appended by the `driver_aot_native_output.spl` owner after attempting the wiring.
The branch itself is trivial — `if config.unstable: build_supervised(...)` — but
`build_supervised` requires `spawn_fn(path) -> pid`, **a child process that
compiles ONE module**, and no such entrypoint exists.

What exists instead:

- `src/app/cli/native_build_worker.spl`, spawned by
  `run_native_build_worker` (`native_build_main.spl:246`), is a worker for the
  **whole build**, not per module. There is no `--module` / `compile-one`
  surface anywhere in the native-build CLI (grepped: no `compile-one`,
  `compile_one_module`, `single-module`, or per-module `--module` flag).
- The in-process compile the driver actually calls,
  `_compile_frozen_module_capsule(capsules, ...)`, works from
  `FrozenNativeModuleCapsuleBatchV1` — **in-process state**. It is frozen for
  identity checking, not serialized for transport, so a child cannot be handed
  one.

So a per-module child would today have to re-load the entire compiler graph
before compiling its single module. On the ~600-module bootstrap that is a
per-unit cost measured in minutes (a cold fixture build of THREE trivial modules
spends ~5 minutes in `load_sources` alone under the interpreter), i.e. the naive
wiring is not merely slow but unusable.

The real prerequisite is therefore one of:

1. a `compile-one-module` entrypoint whose child can reconstruct just the state
   that module needs — which is what a persisted capsule (`.smf`-style) would
   buy, and note `SmfManifest` is written but never verified on load; or
2. `fork()` after the frontend completes, so each child inherits the already-built
   module graph and pays no reload. This fits the existing shape best — the
   driver reaches codegen with everything in memory — but needs a fork surface
   the runtime does not currently expose.

Until one of those lands, `build_supervised` is correct, unit-proven, and
unreachable from a real build. **Do not "fix" this by having the driver call
`build_supervised` with a `spawn_fn` that re-runs a full build per module** —
that trades a crash-safety gap for a runtime blowup and would look green in a
3-module fixture while being unusable on the bootstrap.

What IS wired and verified today: outcome accumulation and record-and-continue
in `driver_aot_native_output.spl` (`0c9d671fcd59`), so an in-process build now
reaches the end of the module list and names every bad module in one run. That
covers a compiler ERROR; it does not survive a worker SIGSEGV, which is exactly
what Gap 1 still owes.

## Re-confirmation 2026-08-17 (independent lane, no change made)

Binary identity: `bin/simple` -> `bin/release/x86_64-unknown-linux-gnu/simple`,
size 59537240, mtime 2026-08-17 12:58:51 UTC (Rust bootstrap seed).

```
$ grep -n "build_supervised\|peak_rss_kb" src/compiler/80.driver/driver_build/parallel.spl
399:        # as a crashed spec reported as a pass. `build_supervised()` is the real
693:    me build_supervised(spawn_fn: any, artifact_fn: any) -> BuildOutcomeSet:
$ grep -rln "build_supervised" src/compiler/80.driver/driver_build
./parallel.spl
```

Gap 1 stands: the only occurrences of the name are its own definition and a
comment. Gap 2 stands: `peak_rss_kb` appears only in `build_outcome.spl`
(:128 field, :132/:150 params, :143 the always-0 construction, :176 the print) —
no producer measures it.

Gap 2 is additionally blocked for this lane by its HARD LIMITS: surfacing a
child's `ru_maxrss` needs a new `rt_process_*` primitive in the C/Rust runtime,
which cannot be picked up without a bootstrap. Deliberately not attempted.
Gaps 1, 3 and 4 are unchanged, and the "do not wire `spawn_fn` to a full
rebuild" warning above still applies.

## Gap 2 closed in source (2026-11-07, work/mem-supervised-peak-rss)

Root cause of the constant 0: the 2026-11-03 extern only recorded a peak inside
`process_run_bounded`/`run_timeout`. The supervisor reaps with the async
`rt_process_wait(pid, 1)`, which used `try_wait`/`waitpid` and kept no rusage,
and `build_supervised()` passed a literal `0` at all three record sites.

Fix:
- `rt_process_wait` now reaps through `child_peak_rss::reap` (Rust runtime
  `env_process.rs` + interpreter `system.rs`, reset at entry) and through
  `wait4` / `K32GetProcessMemoryInfo` in the C runtime (`runtime_process.c`;
  POSIX keeps a "latest reap" flag so a later `run_bounded` still reports its own child).
- `parallel.spl` reads `rt_process_last_child_peak_rss_kib()` immediately after
  the reaping wait and records it (budget-killed units: 0, they are reaped inside
  `rt_process_kill`, which measures nothing).
- `BuildOutcomeSet.peak_rss_kb_of(path)` (-1 = no record).

Spec: `test/01_unit/compiler/driver/supervised_build_peak_rss_spec.spl` (200 MB unit
in [180, 400) MB, light unit in (0, 150) MB). Measured on the deployed seed
(`bin/simple.exe`, 40739328 B, 2026-11-04): RED, fat unit reads 0 — the deployed seed
predates the runtime half. Tagged `@tag:in-development` until the seed is redeployed;
neighbour specs `supervised_build_survives_worker_death_spec` (4/4) and
`supervised_build_outcome_class_guard_spec` (5/5) stay green with the Simple half.
C half: `clang -fsyntax-only` clean for x86_64-w64-mingw32 (llvm-mingw) and
x86_64-linux-musl. Rust half: not compiled in this lane (host disk at 100%, no
cargo build possible) — the redeploy verifies it. Gaps 1, 3, 4 unchanged.

## Windows investigation (2026-11-13, lane n3)

- `supervised_build_survives_worker_death_spec.spl` "kills a unit that exceeds
  its budget": `after_slow.spl` (`true`) was ALSO recorded TIMEOUT. The spec's
  300 ms budget assumes POSIX `sh` start-up. The `/bin/sh -c "/bin/sh -c ..."`
  wrapper under MSYS took 4.2-7.1 s for `true` on this host (one `sh -c true`
  level is 1.6-2.7 s; `true.exe` direct is 32 ms). This is host timing, not a builder
  defect. Fixed in the spec: the budget is 20000 ms on Windows and 300 ms elsewhere
  (`sleep 30` stays above both). Windows seed: `passed=4 failed=0`.
- `supervised_build_peak_rss_spec.spl` (still `@tag:in-development`) is NOT
  fixed. The seed DOES record a peak on Windows, but the wrong one: 10-11 MiB for
  the 200 MB awk unit. `child_peak_rss.rs::windows_peak_working_set_kib` and the C
  twin (`runtime_process.c` ~line 700) read `PeakWorkingSetSize` of the DIRECT
  child, which is the MSYS `sh.exe` wrapper. POSIX `wait4` `ru_maxrss` includes
  reaped descendants. Parity needs the runtime (both twins) to put the child in a
  Job object and report the job's per-process peak
  (`JOBOBJECT_EXTENDED_LIMIT_INFORMATION.PeakProcessMemoryUsed`, which is commit,
  not working set). That is a seed/runtime change that needs a seed rebuild. Owner decision.

## Update 2026-12-21 (Wave G Lane G1 GB10 re-verification)

- Verified at base `c23de26135515b4a9963467718abc1f849deb40d` with `<tip-seed>` (`a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`).
- Gap 1 (front-end wiring): `build_supervised` still has **0 callers** in `src/compiler/80.driver/` and `src/app/` (only definition and comments in `src/compiler/80.driver/driver_build/parallel.spl`).
- Specs on `<tip-seed>` (`SIMPLE_LIB=src`):
  - `test/01_unit/lib/nogc_sync_mut/io/process_child_peak_rss_spec.spl`: **2/2 PASS** (`RC=0`)
  - `test/01_unit/compiler/driver/supervised_build_outcome_class_guard_spec.spl`: **5/5 PASS** (`RC=0`, logged `rss_kb=143400`)
  - `test/01_unit/compiler/driver/supervised_build_survives_worker_death_spec.spl`: **4/4 PASS** (`RC=0`, logged `rss_kb=164748` for all 4 non-timeout children, `rss_kb=0` for timeout-killed `slow.spl`)
  - `test/01_unit/compiler/driver/supervised_build_peak_rss_spec.spl` (`@tag:in-development`): **1/2 FAIL** (`RC=1`; example 1 failed `expected false to equal true`, example 2 passed).
- Diagnosis of `supervised_build_peak_rss_spec.spl` on Linux GB10:
  1. Host `awk` is `GNU Awk 5.2.1`. `alloc_body` reuses one shared string `s = sprintf("%1000000s", "x")` across `a[i] = s`; GNU Awk shares the buffer (standalone `os.wait4` measured `ru_maxrss_kib=10460` for both `mb=1` and `mb=200`).
  2. Under `build_supervised()`, `wait4(2)` on a child forked from `<tip-seed>` reports inherited parent `hiwater_rss` (~`164748 KiB` > `150 MiB` bound for the light unit).
- Held `verification_pending`. Evidence: [doc/08_tracking/evidence/wave_g1_cuda_gb10_vp_2026-12-21.md](../evidence/wave_g1_cuda_gb10_vp_2026-12-21.md).
