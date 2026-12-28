# Feature Expert: Startup / Launch Ordering

## What this is
The process entry path: how `simple <cmd>` decodes its command and what it is
allowed to initialize before it knows what the user asked for.

**Core rule: decode the command FIRST.** dynSMF and any other dynamic-library
machinery is initialized only by the command branch that actually needs it, so
no-op / `--help` / unknown-option paths pay nothing for it.

## Source of truth
- Plan: `doc/03_plan/compiler/perf/compiler_interpreter_performance_program_2026-08-10.md`
  §2.1 (the defect), §5.1–5.2 (target design), §3.1 (startup targets),
  §11.3 (phase trace + the no-aspect release gate), §15 P0 list.
- Guide: `doc/07_guide/compiler/startup_ordering.md`

## Code map
| File | Role |
|---|---|
| `src/app/main.spl` | Args decoded first; `dynsmf_startup_session(...)` now created only inside the `--dynsmf-status` branch. |
| `src/app/startup/dynsmf_autoload.spl` | `dynsmf_dispatch_background_compiles` is **no longer called from startup**. Missing artifacts stay QUEUED as evidence. The dispatch fn is kept and exported for explicit callers. Level-gated trace `dynsmf-trace: startup_session_init` under `SIMPLE_DYNSMF_TRACE=1`. |
| `src/os/smf/dynsmf_session.spl` | The seven `default_autoload` entries (file, network, 2D rendering, GUI, web, TUI, HTML UI) are now `false` — demand-loaded. |

Specs: `test/03_system/app/simple/startup_no_dynsmf_on_help_spec.spl` (3),
`test/02_integration/app/simple/dynsmf_autoload_policy_spec.spl` (6),
`test/01_unit/os/smf/dynsmf_session_spec.spl`.

The gate spec requires `SIMPLE_BIN` in the environment — without it the child
process fails and the sabotage probe is invalid rather than RED.

## App updater after readiness
`src/app/spm/updates/session_hook.spl` is the only updater entry for hosts. The
REPL calls it after the first prompt flush, the TUI on a worker thread after the
first frame and the input reader. Guide: `doc/07_guide/app/spm/app_updates.md`.
- Keep `src/app/spm/updates/**` free of effectful top-level statements. Hosts
  import it with `use lazy`, but the pure-Simple `run` lane loads lazy imports
  eagerly (measured 2026-12-28), so only effect-free modules are really safe.
- `scripts/check/check-startup-syscall-budget.shs` fails when an updater module
  or state path is opened before the first prompt or in a one-shot command.
- Specs: `test/01_unit/app/spm/updates/`, two-process claim race in
  `test/02_integration/app/spm/updates/`.

## Landmines

- **NEVER benchmark one tree against another.** The implementing agent measured
  "before" in the main repo checkout and "after" in its worktree, and reported a
  **12.4× speedup**. A controlled A/B in ONE tree with ONE binary, toggling only
  the three source files, gave **~13%** (p50 599→521 ms). The 100× discrepancy was
  entirely the tree difference — the shared checkout carries a huge pile of
  uncommitted files and different cache state. Toggle the change, hold everything
  else fixed, and state which tree and which binary produced each number.
- **`--help` timing must be measured via `run src/app/main.spl --help`, not
  `bin/simple --help`.** The deployed binary cannot reflect a `.spl` edit until a
  bootstrap redeploys it, so measuring the binary shows no change and reads as
  "the fix did nothing". Label the number as a source-run measurement.
- **Record binary identity with every timing.** `readlink -f bin/simple` plus
  `stat -c '%s %y'` — other sessions replace that symlink mid-session, and
  `bin/simple` here is currently the Rust **seed**, not the self-hosted binary.
- Startup must not spawn child compilers. Queue the work; do not launch a shell
  and a compiler per missing artifact on the critical path.
- Do not delete probe/trace logging during cleanup — convert it to level-gated,
  default off (`.claude/rules/code-style.md`).

## Verification
```bash
export SIMPLE_BIN=/home/ormastes/dev/pub/simple/bin/simple
bin/simple test test/03_system/app/simple/startup_no_dynsmf_on_help_spec.spl   # 3/3
bin/simple test test/02_integration/app/simple/dynsmf_autoload_policy_spec.spl # 6/6
```
Correctness re-runs after any demand-load change: `--dynsmf-status` must still
report artifact status, no-op must print nothing with rc=0, `--help` must print
usage with rc=0. A startup reorder that breaks a command which genuinely needed a
library is a severe regression — name and run a command per demand-loaded
capability.

## Not yet done
- `strace`/openat counts for the no-aspect path were not captured; the §11.3
  release gate ("zero aspect payload maps") is argued by construction, not measured.
- The remaining ~500 ms of `--help` is seed source-run interpretation, not dynSMF.

## 2026-08-18 landed surface (startup-perf campaign)

load_policy axis + wiring (`src/app/startup/load_policy_wiring.spl`) → segment
plans (`segment_load_plan.spl`); dynload SDN/env config (`dynsmf_autoload.spl`)
+ component descriptors (`src/lib/common/structural/component/`); CLI `--x`
registry/config/help/completion (`composition/cli_extension_config.spl`).
Gates: `scripts/check/check-startup-perf-budget.shs`,
`check-coupling-budget.shs`. Lint/parse cost root cause + mitigations:
`doc/08_tracking/bug/lint_timeout_hwir_zca_rows_2026-08-17.md`. Benchmarks:
`doc/10_metrics/startup/cross_language_startup_benchmark_2026-08-18.md`.

## 2026-12-03 seed start cost under load (SMF loader vs Java row)

- **`simple x.smf` runs the Rust seed's loader** (`exec_core.rs`
  `run_smf_with_args`), not `99.loader` `MappedSmf`/`SegmentMapper`. Tuning the
  pure-Simple loader cannot move a number measured on the seed.
- **Huge pages were the load-sensitive cost.** mimalloc's Linux default
  (`allow_large_os_pages=2`) madvises a 1 GiB arena `MADV_HUGEPAGE`; with
  THP `enabled=always`, `defrag=madvise` a hello-world start went from 9.9 ms to
  43.6 ms CPU (P50, load 33-36). `vendor/libmimalloc-sys/build.rs` now defines
  `MI_DEFAULT_ALLOW_LARGE_OS_PAGES=0` on Linux; test
  `mimalloc_does_not_request_huge_pages_by_default` (`compiler/src/mem_trace.rs`)
  pins it. `MIMALLOC_ALLOW_LARGE_OS_PAGES=0|2` selects either behaviour on any
  seed without a rebuild. Peak RSS of one binary swings 15-26 MiB with it, so
  RSS does not identify a binary.
- **Next costs, unfixed:** file-log setup in the cwd on every start (3.66 ms
  P50, 45.6 ms P90; `SIMPLE_LOG_FILE=0`), and a prefetch `fork` even for an
  8 KiB input (`--no-prefetch`). `--startup-metrics` prints the phase table.
- **Measuring on a busy host:** interleave the arms in shuffled order per round,
  report the median of per-round ratios with a bootstrap CI plus the ratio of
  P10s (quiet-host estimate). CPU time is not load-proof here: page-fault work
  inflates it. Method and numbers:
  `doc/09_report/release_1_0_0_perf_benchmark_2026-11-30.md` § 2a.
