# Bootstrap does not fit a 6 GB host; library units do not split the compile

- **Date:** 2026-12-07
- **Status:** open
- **Severity:** P1
- **Owner rule:** the whole build process tree must fit in 6 GB; more is a bug,
  never a cap to raise.

## Question

Can `scripts/bootstrap/bootstrap-from-scratch.sh` (release/1.0.0 `24d21170cef`;
no change under `scripts/bootstrap/` or `80.driver/driver_build/` since the
measured pin `1afb92436a7`) run on a 6 GB machine? If not, does building the
static / dynamic library units separately bring each process under 6 GB?

## Measured, per step (aarch64, LLVM 23)

| Step | Peak RSS of the largest process | Fits 6 GB? |
|---|---|---|
| Stage 1 seed (`rustc --crate-name simple_compiler`) | 2.73 GB | yes |
| Stage 2 native build of `src/compositions/kernel_llvm_cranelift` (seed `native-build` workers) | 2.24 GB each, one at a time >200 MB | yes, with `--jobs=1` |
| Stage 2 matrix row `compiler_cli_build` (`native_build_worker.spl --entry-closure`, full CLI, `--low-memory`) | **35.7 GB VmHWM**, one process (stage3v run, pin `35861602ee8f`, which carries the #15112 alias fix) | **no** |
| Stage 3 full CLI root process | >50 GB, OOM at HIR adopt 3667/4139 (`full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22`) | **no** |
| 2026-12-11: pure-Simple stage2-admitted `native-build --entry-closure --entry src/plugins/backend_cuda/cuda_backend.spl` (498 modules, `--threads 4`, binary sha256 `b7e200439cbbe154`) | **10.6 GB** peak RSS; `rss_mib=9684` already at codegen start (MIR memory held into codegen) | **no** |
| 2026-12-13: x86_64 Linux (WSL2, 32 GB VM cap, no swap), rc.76 `simple-runtime native-build --backend llvm --runtime-bundle core-c-bootstrap` of the release compiler via `scripts/release/cross-compile-platform-rc.shs` at `e26b04132c8` (`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`, HIR/MIR sharding off, `FILE_WORKERS=auto`) | **22.7 GB VmHWM** and still climbing, one process: `[mir] 50/1756 rss_mib=14652` -> `450/1756 rss_mib=19468`; stopped (SIGTERM, rc=143) at native_staged 440/1756 when host free commit fell below the 20 GiB floor. An earlier run stopped at the same point (`[mir] 400/1756 rss_mib=19740`) | **no** |

Stage 1 + 2 cgroup `memory.current` peaked at 11.6 GB, which includes page
cache; process RSS sampling (60 s) never saw two processes above 200 MB at
once. The script sizes `--jobs` from host `/proc/meminfo` (10 workers on a
121 GB host); on a 6 GB host pass `--jobs=1`.

## The static / dynamic library-unit split does not help

Probe: the Stage 2 self-hosted compiler building the full CLI with static
library units, inside `MemoryMax=6G MemorySwapMax=0`:

```sh
SIMPLE_NATIVE_LIBRARY_UNITS=1 SIMPLE_PHASE_RSS=1 simple native-build \
  --entry src/app/cli/_CliMain/main_and_help.spl --backend=llvm --low-memory \
  --mode one-binary --library-units --entry-closure --jobs 1 --cache-dir <c> -o <o>
```

```
[parse-closure] parent_walks=1 selected=4275 ...
[hir-shard] admission worker estimate=6815744 kB (coordinator peak 557276 kB reserved for the coordinator only); ...
[hir-shard] admission worker estimate=26424115 kB (coordinator peak 557276 kB reserved for the coordinator only); ...
[mir-shard] memory budget cannot fit a MIR worker alongside the coordinator
error: MIR shard admission refused; no serial fallback
```

`--library-units` / `StaticUnits` / `--library-units-dynlib` choose the LINK
layout: one archive or dynlib per library unit (`simple-app` is the link
target, never archived). The frontend still selects the whole entry closure
(4,275 modules), and the MIR-shard admission price is
`clamp(16015 kB x closure modules, 9000000 kB, 26424115 kB)`
(`src/app/cli/shard_mem_clamp.spl`); 4,275 modules price at the
26,424,115 kB ceiling. This is an admission price, not a measured RSS. Its
9.0 GB floor already exceeds 6 GB, so with the default price (no
`SIMPLE_MIR_SHARD_WORKER_KB` override) no MIR shard worker is admitted under
`MemoryMax=6G` at any multi-file closure size. A MIR shard worker holds the
whole-closure HIR (run 11: 25.2 GiB while claiming ~382 modules), so its
memory follows closure size, not the modules a unit owns. The units are large
anyway: `src/lib` has 10,362 `.spl` files, `src/compiler` 2,968 and `src/app`
4,062. Compiling units in separate processes would also need each unit to read
its dependencies through interface artifacts (`iface.sdn`) instead of their
HIR, which no build path does today
(`doc/08_tracking/bug/library_unit_build_slice5_prerequisites_2026-11-13.md`,
prerequisite 1).

## Verdict

Not possible today by splitting static and dynamic libraries. The measured
35.7 GB and >50 GB rows, with `selected=4275` in one process, show the blocker
is per-process closure size, not the link layout: every HIR/MIR worker holds
the whole-closure HIR; the retention driver is still a hypothesis in
`hir_phase_rss_slope_retained_bodies_2026-11-19.md`. Candidate fix: free each
module's HIR/MIR once its object is written. Done when the `compiler_cli_build`
row and the Stage 3 full-CLI build each finish inside `MemoryMax=6G` with
`--jobs=1`.

## 2026-12-13..15: release Cycle A cannot run on hosted ARM runners

`platform-wide-rc.yml` (linux-aarch64, release/1.0.0) cannot produce a
compiler on `ubuntu-24.04-arm` (about 14.5 GB free) with any input set:

| Run | Inputs | Result |
|---|---|---|
| 49064860821 attempt 1 | `build_host_from_commit=true whole_program=1` | host build hit the 280 min step budget |
| 49064860821 attempt 2 | same, resumed from cache | runner lost communication during HIR (memory starvation) |
| 49293942258 | `build_host_from_commit=false whole_program=0` (rc.74 host) | host prepared; cross-compile refused: `per-file worker pool refused (hir_workers=0 ...): HIR sharding is disabled` |

The workflow hard-codes `SIMPLE_HIR_SHARDING: "0"` because rc.74, the only
published linux-aarch64 host, has the HIR shard pool io-write abort fixed in
`26393ba3b19`. HIR sharding off forces the single-process whole-program build,
which reached 22.7 GB in WSL (row above); sharded MIR workers need about 14 GB
each plus the coordinator. Cycle A and Cycle B are parked until the build fits
a hosted runner or a larger runner is provided.

## Data point 2026-12-15: Stage 2 compiler-test matrix refused in a 10 GiB scope

Lane `work/free-me-copyback-20261215` @ `1b42f6d403f`, aarch64 host (121 GiB), Stage 2
built by `--full-bootstrap --stop-after-stage2` under `systemd-run -p MemoryMax=10G`
(`--jobs=1`). The Stage 2 native build fit (process-tree RSS peak 1.64 GB, largest single
process 3.99 GB, cgroup `memory.peak` 8.48 GB incl. page cache, split unmeasured), but the
compiler-test matrix was refused before any suite ran (status=125):

```
error: tree RSS policy: whole-build phase runs in cgroup .../sub4-freeme-s2build.scope with
memory.max 10485760 KiB, below one full-CLI build worker's floor 23068672 KiB (base 4194304 +
worker floor 18874368) ... Raise the scope limit ... well above 32505856 KiB
```

The matrix's full-CLI build worker floor (18 GiB, measured 24-26 GiB per MIR worker) is
far outside the 6 GB rule; no Stage 2 in this lane (release controls used
`--defer-stage2-compiler-tests`) has ever run the matrix. Fable waived the matrix for this
lane (decision `fable_decision_2026-12-15.md`).

## Data point 2026-12-15 (later): entry-closure compiles of MIR files exceed a 6G scope

Fable A6 fallback of lane `work/free-me-copyback-20261215` (old base `52333a14594`, labelled
old-base data, not landing evidence): `<stage2> native-build --source src/compiler --source src/lib
--entry-closure --entry <file>` under `systemd-run --user --scope -p MemoryMax=6G nice -n 19`, one
process at a time. Binaries: `stage2_freeme_1b42f6d` (sha256 `d68143be22a82d1c…`) and release
control `stage2_relctl_3c5bfd1` (sha256 `1a85c2219d96d344…`).

- Files 1-5 (`src/compiler/10.frontend/treesitter/outline*.spl`, closures of ~125-146 modules)
  fit: both binaries reach the link step, peak RSS 3.63-3.67 GB.
- MIR-layer files were OOM-killed in the 6G scope on BOTH binaries (journal
  `run-r*.scope: Failed with result 'oom-kill'`, unit tied to the file by its `Started ... -o
  .../fallback/<side>.<file>.time` line), shell rc=143, log ends `Terminated`:

| File | Closure | Binary | Unit | Started -> oom-kill | Progress at death |
|---|---|---|---|---|---|
| `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` | 529 modules | stage2_freeme_1b42f6d | `run-r4f8741c7f96a4089a69d47d704780a04.scope` | 14:46:53 -> 15:01:33 | phase=hir 120/529 |
| same | 529 modules | stage2_relctl_3c5bfd1 | `run-rf2fcd161e4564c55a8e8a5f90eb0900a.scope` | 15:01:32 -> 15:14:15 | phase=hir 121/529 |
| `src/compiler/60.mir_opt/mir_opt/collection_opt_patterns.spl` | 387 modules | stage2_freeme_1b42f6d | `run-rb31b6e8eb52d424498217a9447847d59.scope` | 15:14:44 -> 15:23:53 | phase=hir 165/387 |

  The 15:06 `run-r3885627f0ee144c686350775fc0d8085.scope` oom-kill is not tied to a fallback
  file (its start line names no fallback output); it is not counted here. The release-control run
  of `collection_opt_patterns.spl` was stopped by the lane (A7), not killed by memory.
- So a 387-529 module closure does not fit 6 GB in HIR on the release Stage 2 either; the full CLI
  closure is ~4,100+ modules. Files 8-25 (`70.backend` linker, `99.loader`) were not run (A7 stop).

## Data point 2026-12-15 (Fable ruling A, option A): full-CLI matrix worker 24-26 GiB

The Stage 2 compiler-test matrix builds the full CLI closure; its tree-RSS policy floor is
18 GiB per build worker (`BOOTSTRAP_TREE_RSS_PHASE_WORKER_FLOOR_KIB=18874368`,
`scripts/bootstrap/lib/tree-rss-policy.shs`), set from measured MIR workers of **24.0-25.2 GiB
(about 26 GiB) each** on the 121 GiB aarch64 host. One worker therefore needs a scope well above
31 GiB (`floor x margin + 4 GiB base`), five times the 6 GB rule. On lane
`work/free-me-copyback-20261215` the matrix was refused (status=125) twice in a 10G scope
(`stage2_freeme_1b42f6d`, `stage2_freeme_697c4e0`); Fable ruled the matrix runs at the repo
default (no enclosing cap below 32G) as a functional gate, with this bug staying open.
