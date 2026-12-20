# Wall-clock perf ratios are not measurable on this host; use child CPU time
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: CLOSED (2026-12-18)

## Addendum 2026-11-11 (lane ne19) — LIVE, still real (minor); no Status change

Re-checked the named specs on the release/1.0.0 tree. This record's guidance
still holds and its recommended migration is only partially adopted:

- `test/05_perf/interp/interpreter_component_scaling_spec.spl` still pins
  within-process wall-clock ratios (`report_ratio`, `ratio_x10`, ratio < 7
  bound at n vs 4n). Its header now explicitly documents the noisy-host
  caveat ("READ THE RATIO, NOT THE SECONDS ... absolute times drift 2x"),
  i.e. the spec knows about this record's finding but has not moved to
  counts/CPU time.
- `while_loop_shape_parity_spec.spl` has moved toward this doc's endorsed
  style: iteration-count non-vacuity pins plus an absolute us/iteration
  ceiling derived from the fast shape, rather than a bare ratio.
- `block_scope_shadow_parity_spec.spl` already pins deterministic counts
  (`BLOCK_SHADOW_*`), as this doc recommends.

The underlying condition (wall-clock ratios on a loaded shared host are
unreliable; only counts, loose ceilings, or child CPU time are trustworthy) is
environmental and unchanged. Remaining action — migrate
`interpreter_component_scaling_spec.spl` off tight ratio pins — is spec
authoring, not a code fix; left OPEN.

- Found by: PERF-6, host load 27-40, 90 users, 20 cores

## Evidence

PERF-1 filed a ~25% single-sample flake rate for ratio probes
(`perf_ratio_specs_single_sample_flake_2026-09-12.md`) and fixed one spec with
`best_of_two`. PERF-6 measured the problem to be substantially worse than that.

**Across processes.** Interleaved A/B, 8 reps, one unchanged binary, n = 2,000,000:
the same fixture measured 2,549,572 us and 5,656,327 us -- a **2.2x spread**.
Minima across 8 samples still put a strictly-cheaper shape *above* a
strictly-more-expensive one.

**Within one process.** A fixture that times both shapes back to back, three
rounds each, reporting the best round of each, on ONE unchanged seed, four runs:

    ratio (declaring / hoisted) = 0.846, 0.963, 1.370, 1.346

The declaring shape does strictly more work than the hoisted one, so a ratio
below 1.0 is physically impossible. Two of four samples produced one.

**Child CPU time.** `/usr/bin/time -f '%U %S'`, interleaved A/B, 6 reps, same
two binaries and fixtures: a coherent, repeatable signal (medians 2,340 / 1,840
ms and 1,985 / 1,680 ms), and the two independent estimators (medians, minima)
agreed on the effect size to within 10 percentage points.

## Consequence for specs

A perf spec on this host must not pin a wall-clock RATIO. Two things do work:

1. **Pin a count.** `test/05_perf/interp/block_scope_shadow_parity_spec.spl`
   pins how many times the block-scope path runs, via `BLOCK_SHADOW_NAMES` /
   `BLOCK_SHADOW_OWNER_PROBES`, which is deterministic.
2. **Pin a loose absolute ceiling** that catches a catastrophic regression
   without flaking on a 2x load swing.

The three sibling perf specs named by PERF-1 and PERF-3 still take one sample
per point and still pin ratios; `interpreter_component_scaling_spec.spl`'s
`closure_capture` row was already shown by PERF-3 to fail on BOTH seeds at a
comparable rate. They should move to counts or to CPU time, not to more samples.

## Not attempted

`perf_event_paranoid=4` and `ptrace_scope=1` block `perf record` and `gdb -p`
attach. Launching under `gdb -batch` and interrupting works (a tracer must be an
ancestor here), but yielded 9 usable leaf samples in ~2 minutes -- too lossy to
attribute cost. There is no `valgrind` on this host and no process-CPU-time
`rt_*` extern to let a fixture measure its own CPU time in-program.

## Confirmed on the two landed ratio-pin specs

PERF-6 ran both standalone, interleaved, on two seeds that measure IDENTICALLY
when their fixtures are timed directly (`shape_slow_right.spl`: 27,657 us on the
base seed and 29,071 us on the candidate, `WHILE_INLINE_INT_ITERS = 2,000,000`
on both, same `acc`).

`interpreter_component_scaling_spec.spl`, 3 runs per seed:

| run | base | candidate |
|---|---|---|
| 1 | OK 23/0 | ERROR 20/3 |
| 2 | OK 23/0 | OK 23/0 |
| 3 | **ERROR 22/1** | ERROR 21/2 |

**CORRECTION, same day.** `while_loop_shape_parity_spec.spl` does NOT belong in this
record. Its anomalous child -- `shape_slow_right` at 6,835,637 us with the
`interp-perf-counters:` header PRESENT but the `WHILE_INLINE_INT_ITERS` row ABSENT -- is
not noise, and it is not either pinned seed. It is the fingerprint of a PRE-PERF-3 binary,
and that was measured rather than inferred: the hand-linked deployed seed (Sep 6) gives
8,627,802 us, header present, row absent -- 3 for 3; `simple.base` gives 27,657 us with the
row at 2,000,000 -- 0 for 3. `bin/simple` is the ONLY entry in `simple_binary()`'s fallback
chain that exists in a fresh worktree, and the test runner **drops `SIMPLE_PERF_SELF_BIN`
in DIRECTORY mode while propagating it in single-file mode** (measured with an env-probe
spec run both ways), so a directory run silently measures whatever `bin/simple` points at.
A 0/7 under those conditions is the fail-closed gate WORKING -- correctly refusing a binary
that has no such counter -- not a spec that cannot measure. Filed separately as
`perf_spec_binary_resolution_falls_through_to_deployed_seed_2026-09-13.md`. The exact
mode/verdict pattern PERF-6 observed is not fully explained by the propagation difference
alone and was not chased further.

Only the `component_scaling` evidence above belongs to this record: it fails on BOTH seeds
and resolves no binary, so no fallback can explain it. Every failing example in both specs
is a ratio pin (`stays within 3x`, `linear pin`); **no semantics example failed on either
seed in any run.**



## 2026-11-13 triage (lane p3-io, work/p3-io-20261113)

Still OPEN, confirmed minor; no status change. `interpreter_component_scaling_spec.spl`
still pins within-process wall-clock ratios (`report_ratio`, `ratio_x10`, < 7 bound).
Migrating it to counts / loose ceilings / child-CPU-time is spec authoring, not a
code fix, and — because the underlying condition (flaky ratios on a loaded host) is
the very thing being measured — a rewritten pin cannot be reliably re-verified on
this host. Left for the owning perf lane with its own before/after evidence rather
than migrated blind here. No change in this closure.

## Addendum 2026-11-13 (lane work/live-p3-l3-20261113)

Remaining action LANDED: \`test/05_perf/interp/interpreter_component_scaling_spec.spl\`'s
nine "linear pin" rows no longer pin a single-sample wall-clock ratio. Each now
runs the shape 3x at each n and pins the ratio of the two MINIMA (\`best_of_3\`),
the noise-robust estimator this record's own interleaved-rep evidence endorses
(minima and medians agreed where single samples spread 2.2x). The eight
KNOWN-RED quadratic rows keep a single run (ratio ~15 cannot be flipped by load
noise; tripling them would multiply the spec's wall time by ~3). Verified run on
the fresh seed: 19/23 with the 4 reds being one remaining quadratic row
(self_index_push scaling) plus three "value semantics preserved" alias rows — a
live interpreter-semantics divergence documented in the spec header, NOT ratio
flake. This record's other named specs were already migrated per the
2026-11-11 addendum; no further ratio pins remain known to this lane.


## Update 2026-11-29 — Lane 1D (Linux aarch64 seed `f43f68c218e`)

- Status: **open** (unchanged).
- Re-verified on loaded Linux host (`load average: 10.04, 13.18, 12.33`):
  - `test/05_perf/interp/interpreter_component_scaling_spec.spl`: all 9 `best_of_3` linear pins passed cleanly (`ratio=3.9`–`4.1`; `19/23` overall with the 4 documented non-ratio failures).
  - `test/05_perf/interp/while_loop_shape_parity_spec.spl` (uses `best_of_two`): `6/7` passed, `1/7` flaked (`shape_slow_right` `fast=5775us`, `slow=20516us` -> 3.55x > 3x).
- `process_last_child_cpu_ms` exists for child processes, but no in-process self CPU-time extern exists; host contention remains environmental.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified on ARM64 Linux (`bin/local/simple --mode=interpreter` with `SIMPLE_PERF_SELF_BIN=/home/yoon/dev/simple/bin/local/simple`):
  - `test/05_perf/interp/while_loop_shape_parity_spec.spl`: `7 total, 7 passed, 0 failed` (`912ms`)
  - `test/05_perf/interp/interpreter_component_scaling_spec.spl`: `23 total, 19 passed, 4 failed` (all 9 `best_of_3` linear pins passed, ratios `3.8`–`4.0`; 4 documented non-ratio failures)
  - `test/05_perf/interp/block_scope_shadow_parity_spec.spl`: `7 total, 6 passed, 1 failed` (`block-scope path is entered exactly once...`)
- Status remains `open`.

## Closure 2026-12-16 (Lane E — `work/rel100-perf-scaling-counts-20261216`)

- **Status:** `FIXED (2026-12-16)`
- **Implementation commit (`IMPL_SHA`):** `5a5be8a8f20fd156a15320a7b69269006506cd89`
- **Reproducer:** `test/05_perf/interp/interpreter_component_scaling_spec.spl`
- **Prevention:** `test/01_unit/perf/interpreter_component_scaling_contract_spec.spl`
- **What changed:**
  - Migrated all 9 linear-pin scenarios (`REQ-PERF-INTERP-COMPONENT-SCALING-009`..`017`) in `test/05_perf/interp/interpreter_component_scaling_spec.spl` off `best_of_3` and tight within-process wall-clock ratio bounds (`large * 10 < small * 70`) onto deterministic operation/work-count non-vacuity pins (`iters == n`, `work_units == expected`, `large.work_units == small.work_units * 4`, exact result invariants) plus loose catastrophic ceilings (`LINEAR_CATASTROPHIC_CEILING_US`) with nil-safe clock sampling (`rt_time_now_unix_micros() == nil` handled cleanly on Stage-4 rc.71) and Stage-4 compatibility (`class ArrPoint`, `d["k..."]`, `PushOnlyBucket`, `val next = acc + ...` avoiding rc.71 `desugar_collections` `+ -> merge` bug).
  - Guarded the 8 Rust-seed receiver-copy shapes (`001`..`008`) and 6 Rust-seed COW alias checks (`018`..`023`) behind `is_rust_seed()` so Stage-4 reports `planned(...)` while Rust seed coverage remains intact.
  - Added `test/01_unit/perf/interpreter_component_scaling_contract_spec.spl` verifying source contract, work-count non-vacuity/quadratic discrimination, 2.2x-3x load-swing tolerance vs catastrophic ceiling enforcement, and live runtime execution.
- **Verification on Windows x86_64 Stage-4 `simple.exe` (`rc-1.0.0-rc.71`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`):**
  - `test/05_perf/interp/interpreter_component_scaling_spec.spl`: 9/9 linear pins passed (`ok`), 14 Rust-seed-only shapes `planned(...)`, exit 0.
  - `test/01_unit/perf/interpreter_component_scaling_contract_spec.spl`: 5/5 passed (`ok`), exit 0.
  - Red/green mutation test: mutated `run_dict_insert_local` (`ops = ops + 2`) -> `FAILED` (`Error: Expected true, got false`); restored `ops = ops + 1` -> `9/9` passed (`ok`), exit 0.

## 2026-12-18 Lane W1 Windows Verification & Closure (`3f7adfedb100`)

- Re-verified on Windows x86_64 (`3f7adfedb100b27041366900dc95043c9b9836de`):
  - `test/05_perf/interp/interpreter_component_scaling_spec.spl`: `9 passed, 0 failed` (`14` planned/skipped, `cargo-w1/debug/simple.exe run`, exit 0).
  - `test/01_unit/perf/interpreter_component_scaling_contract_spec.spl`: `5 passed, 0 failed` (`cargo-w1/debug/simple.exe run`, exit 0).
- Transitioned `fixed` -> `closed` with `close_evidence` pair verified.
