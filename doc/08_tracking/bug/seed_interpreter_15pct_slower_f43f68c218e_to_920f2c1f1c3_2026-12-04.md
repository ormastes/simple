# Rust seed interpreter ~13-15% slower, f43f68c218e -> 920f2c1f1c3: one sys-time step plus diffuse drift

- **Status:** open, record only. No fix attempted (see "Why no fix").
- **Found:** 2026-12-04, host Linux aarch64, 20 cores, kernel 6.17, THP `madvise`, 4 KiB pages.
- **Follow-up of:** `js_bytecode_tier_spec_red_on_stale_interim_seed_2026-12-03.md` (the 12 s vs 14 s per page script).

## A/B (same worktree and `src/lib`, `SIMPLE_EXECUTION_MODE=interpret`, 10G cgroup, alternating order)

Benchmark: `BrowserSession.open_html` plus one small `eval_script`, run as
`simple run bench.spl`. Startup (parsing and loading the web stack as source) is
about 95% of it, which is the same cost each `js_builtins_sanity` example pays.

| binary | wall (s), 5 runs | max RSS |
|---|---|---|
| old `f43f68c218e` (vulkan,cuda) | 15.4 15.4 15.4 15.5 15.5 | 1.62-1.65 GB |
| old `f43f68c218e` rebuilt, default features | 15.2 15.3 15.9 | 1.63 GB |
| new `920f2c1f1c3` (default) | 17.3 17.3 17.4 17.9 18.1 | 1.49 GB |
| new `920f2c1f1c3`, rebuilt here | 17.3 17.9 18.1 | 1.49 GB |

Gap reproduces: +1.9 s, about +13% (min to min). It is not the feature set: the
old rev built with default features is identical to the shipped vulkan,cuda one.
Intermediate shipped seeds `d1307b8fec0`, `f84ac50670e`, `21c946a29b0` (all
vulkan,cuda) sit at 16.4-17.1 s.

## Bisect (default-feature builds, ~1.5 min each, `src/compiler_rust` + `src/runtime` only)

The gap has two parts, and only one is a single commit.

### A. System time: 888728ea395, +0.5-0.6 s (~4%) — single commit

`sys` time (`/usr/bin/time %S`) goes from 0.19-0.21 s to 0.79-0.97 s, and max RSS
drops 1.52 GB -> 1.49 GB. Bisected over the last 12 seed commits
(`17798c5dfb0..920f2c1f1c3`): `763589bc9ec` 0.21, `cb36c00c096` 0.32,
`904165788aa` 0.79, `cc770fc66d4` 0.97, **`888728ea395` 0.85 (first bad)**.

`888728ea395` "perf(seed): stop mimalloc requesting huge pages": the vendored
`libmimalloc-sys/build.rs` now defines `MI_DEFAULT_ALLOW_LARGE_OS_PAGES=0` on
Linux, so mimalloc no longer `madvise(MADV_HUGEPAGE)`s its 1 GiB arena. The
interpreter touches ~1.5 GB, so with 4 KiB pages it takes ~370k first-touch page
faults instead of ~750 huge-page faults. That is the extra sys time. (Mechanism
from the code and the sys/RSS signature; I did not count faults.)

Setting `MIMALLOC_ALLOW_LARGE_OS_PAGES=2` on the new seed restores the old
behaviour (RSS back to 1.52 GB), but on this shared host THP made sys time very
noisy for BOTH seeds (new seed with THP: 0.27, 2.05, 1.43, 3.12, 4.61 s; old
seed: 0.22 .. 3.49 s), so this is a trade-off, not a plain regression: the
commit trades a quiet-host loss of ~0.5 s for removal of THP compaction stalls
under load, as its message says (its measurement was a 10 ms SMF start, not a
1.5 GB interpreter run).

### B. User time: ~+1 s (~6%) — diffuse, no single commit

User time moves 15.7 s (`883dacb2fd1`) -> 16.2 (`d4b7106ea2b`, `a3fca71f8a6`,
`8463065a849`) -> ~16.8-17.0 (`17798c5dfb0`, `920f2c1f1c3`). Run-to-run noise on
this probe is +/-0.5 s, as large as any single step; bisects on wall time and on
user time landed on merge commits (`d4b7106ea2b`, `883dacb2fd1..8463065a849`)
whose own delta is 8 files of diagnostic text, a parser `unit` statement
tweak, and a candidate-driven `publish_live_bound_globals` that is itself a
perf improvement. I found no commit with a step above noise; the user-time
drift looks like the accumulated cost of ~600 commits of semantics fixes
(enum-owner keying, Option/None presence tests, same-name class owner identity),
each a small lookup or compare on the hot path.

Separate transient: seeds built at `cf7516325fa` and `36ce0315392` (commits
~300-340 of 612) and `336cd9c7484` ran this probe in 97-106 s (6x). Not present
at `7bde12c479d` (348) or later, so it was fixed before 920f; recorded because a
bisect on this range must skip those commits.

## Why no fix

- A: reverting the mimalloc default would reintroduce the THP stalls that
  commit measured; the right setting depends on host load and page size, an
  owner decision. Option: leave the build default and set
  `MIMALLOC_ALLOW_LARGE_OS_PAGES=2` for quiet-host interpreter batch runs.
- B: no single cause to fix; needs a lower-noise probe (instruction counts via
  `perf stat`, blocked here: `perf_event_paranoid=4`) or per-function counters
  (`SIMPLE_PERF_COUNTERS=1`) compared across `883dacb2fd1`, `8463065a849`,
  `920f2c1f1c3`.

## Evidence

Seeds under `~/.cache/simple-interim-seed/bisect-<sha>/simple`. Builds:
`cargo build --release --bin simple` default features, `CARGO_TARGET_DIR=~/.cache/simple-seed-bisect-target`,
llvm-toolchain-env sourced, same rustc as `PROVENANCE.txt`.
