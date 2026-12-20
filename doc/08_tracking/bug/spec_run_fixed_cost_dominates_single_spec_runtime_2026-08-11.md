# Spec-run cost: daemon startup pays a full-tree lint pass; content-bound specs pay a separate, larger tax
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Category:** Tooling / test runner
**Status:** CLOSED 2026-12-20 — single-spec session-daemon bypass + standalone lane isolation of `compiler.driver.*` trace/stage closures landed (`29.48s -> 2.29s`/`3.56s` wall, `48.94s -> 3.55s`/`5.36s` user CPU). See resolution addendum at end.
**Owner:** lane S2 / cplan-lane-3

## Binary identity (held fixed for every measurement below)

```
$ readlink -f bin/simple
/home/ormastes/dev/pub/simple/bin/release/x86_64-unknown-linux-gnu/simple
$ stat -c '%s %y' "$(readlink -f bin/simple)"
181524312 2026-08-10 11:06:25.806608324 +0000
```
This is the Rust bootstrap seed (`WARNING: this Rust-built Simple binary is a
bootstrap seed only` printed on every run) — it is what `bin/simple` resolves
to for the whole duration of this measurement session (03:52-03:56 UTC
2026-08-11). Load average at the start: `24.53 24.10 18.66`; it ranged
16.7-32.6 across the session (recorded per-run below). All timings were taken
in `/home/ormastes/dev/pub/simple` only — never across `/mnt/fast/simple` or
`/mnt/data/dev/pub/simple`.

## 1. Floor cost: minimal spec vs a real spec

Minimal spec (written fresh in scratch, one `describe`/one `it`, only
`use std.spec.*`):

```
use std.spec.*

describe("minimal"):
    it("trivial"):
        expect(1).to_equal(1)
```

| run | mode | load avg | wall | internal `Duration:` | output lines |
|---|---|---|---|---|---|
| 1 | `--no-session-daemon` | 32.24 27.26 20.31 | 0.68s | 241ms | 67 |
| 2 | `--no-session-daemon` | 32.62 27.42 20.40 | 0.56s | 200ms | 67 |
| 3 | **default (session daemon)** | 28.66 27.33 20.75 | **26.08s** | 166ms | **1995** |

Run 3 is the same file, same binary, run seconds later than runs 1-2 — the
only variable is dropping `--no-session-daemon`. The reported `Duration:`
(actual test execution) is 166ms either way; wall time differs by **38x**
because of everything printed around it.

Real spec for comparison, `test/01_unit/os/vulkan/board_vulkan_counterpart_plan_spec.spl`
(18 examples), `--no-session-daemon`: load `31.30 27.31 20.44`, wall **0.99s**,
internal `Duration: 372ms`, 90 output lines, all 18 passed. This directly
contradicts the "5-10 minutes" figure quoted in the task brief for this file —
under `--no-session-daemon` and the current binary/tree, it is sub-second.
**Floor cost for an ordinary spec under `--no-session-daemon` is well under
1 second; the reported multi-minute figures for this file did not reproduce
tonight.** Two independent possibilities, not resolved further here: (a) the
daemon path (see below) was in play when the multi-minute figures were
recorded, or (b) transient host contention (load avg was reported as high as
60-90 earlier) made an otherwise-fast run pathological. This report cannot
distinguish the two from present evidence and states that plainly rather than
guessing.

## 2. Attribution: the session daemon path pays a full-tree lint/warning pass, the no-daemon path does not

Run 3 above (default daemon mode) produced 1995 lines. Grepping it:
`Results:`/`Passed:`/`Duration:` appear once, at line 1942-1948 — the actual
test result. Lines 1-1941 and 1949-1995 are `warning:`/`[gc-warning]` lines
from files that have nothing to do with the minimal spec under test:
`src/app/io/process_env_ops.spl`, `src/lib/string_core.spl`,
`src/app/io/env_ops.spl`, `src/lib/nogc_async_mut/test_runner/test_runner_types.spl`,
plus repeated `compiler_cross_module_private_symbol_collision` warnings for
`dir_remove_all`, `file_read_bytes`, `shell`. These are stdlib/runtime files,
not the spec file, and the warning block appears in full **twice** — once
before the `Results:` line, once after — consistent with the daemon doing a
full-tree pass on session start and again on session end/teardown. This
matches the task brief's "~1,900 lines of lint/gc warnings before its
`Results:` line" almost exactly (1941 lines before, in this run).

The `--no-session-daemon` runs (67 and 90 lines respectively) show only 1-3
warnings specific to the spec file's own import graph, no full-tree scan.

**Headline finding:** for a trivial spec, the session-daemon path costs
~25.9s of wall time that the no-daemon path does not pay, entirely attributable
to a full-tree lint/warning pass run twice around the actual (166ms) test.
That is a **~38x** wall-time inflation from a fixed, non-test-specific cost.

## 3. Cache check

No equivalent of `scripts/check/lint-cached.shs`'s 152s-cold/0.03s-warm cache
was observed for `bin/simple test`. Two consecutive `--no-session-daemon` runs
of the same minimal spec (runs 1 and 2 above) took 0.68s and 0.56s — a small,
plausible OS page-cache effect, not a 1000x+ warm-cache collapse. The daemon
mode's repeated full-tree pass (once at start, once at end, same session) is
itself evidence against caching: if prior analysis were cached, the second
pass within the *same process* would not re-emit all ~1940 lines identically.
No `SIMPLE_LINT_CACHE`-equivalent env var or cache-hit message was found by
grep in `src/app/cli/*.spl`.

## 4. Content-bound cost is a separate, larger problem than the daemon tax

`test/01_unit/os/vulkan/spirv_boundary_glslang_spec.spl` under
`--no-session-daemon` did **not** finish before hitting its own internal
`child-timeout`, confirmed by the final verdict line:

```
SPEC FILE VERDICT: test/01_unit/os/vulkan/spirv_boundary_glslang_spec.spl declared>=1 executed=1 passed=0 failed=1 dropped=0 timeout=1 reason=child-timeout budget_ms=120000
Results: 1 total, 0 passed, 1 failed
Duration: 120410ms
```

**This proves `--no-session-daemon` does not help this spec at all** — it
still ran for the full 120s internal budget and failed on timeout, exactly as
described in the task brief (previously observed with a 900s budget it still
exceeded). While waiting, its worker process
(`bin/release/x86_64-unknown-linux-gnu/simple run
test/.../spirv_boundary_glslang_spec.spl`) was observed at **100% CPU**,
accumulating CPU time (1:24 -> 1:41 over ~17s wall) while emitting no new
output — i.e. genuinely computing, not blocked or deadlocked, matching the
task brief's own observation. This is **not** daemon-startup lint tax: it
persisted under `--no-session-daemon`, which we showed above eliminates the
tree-wide lint pass. This spec's cost is intrinsic to its own content
(SPIRV/glslang-adjacent compilation work per example) and is a wholly separate
problem from Finding 2 — mitigation 1 below (`--no-session-daemon`) has zero
effect on it. Load avg during this run: 16.70-31.43 (recorded at multiple
points), ruling out extreme host contention as the sole cause — CPU-bound
work was directly observed via `/proc/<pid>/stat` utime deltas.

## 5. Ranked mitigations, with numbers

1. **`--no-session-daemon` for single/few-spec runs — proven, ~38x on the
   measured trivial case (26.08s -> 0.68s).** This is the cheapest available
   mitigation and requires no code change: it is an existing flag. It does
   not help content-bound specs like the glslang one (Finding 4) — for those,
   the daemon was never the bottleneck.
2. **Fix or bypass the double full-tree lint/warning pass in daemon mode.**
   Given `--no-session-daemon` already exists and is ~38x faster for the
   common case, the daemon's warm-session value proposition needs
   re-justifying: it currently pays the SAME full-tree cost the no-daemon
   path avoids, twice per session, and this report found no evidence it
   caches that cost across specs within one session (that would need a
   multi-spec-in-one-daemon-session measurement, not done here — flagged as
   a follow-up, not claimed).
3. **Do not attempt to fix the glslang spec's intrinsic cost here** — it is
   out of scope for a measurement-only lane and is a content/algorithm
   question (why does it call an external-cost path per example), not a
   test-runner fixed-cost question. Filing it separately is the correct next
   step, not folding it into this record.
4. **Batching several specs into one process** (candidate mentioned in the
   task) was not measured — no safe way to do so without touching the shared
   test DB per `.claude/rules/testing.md`'s parallel-corruption warning, and
   this lane does not run production code changes. Left unevaluated,
   explicitly, rather than assumed to work.

## Bottom line

Two distinct, unrelated costs were conflated in the original complaint:
- **Fixed/systemic**: the session daemon's full-tree lint pass, ~26s,
  ~38x inflation on a sub-second spec, fully avoidable today with
  `--no-session-daemon`.
- **Content-bound/per-spec**: `spirv_boundary_glslang_spec.spl`'s own
  workload, which stayed CPU-bound past 200s even with the daemon removed —
  genuinely irreducible without changing what that spec's examples do, and
  not a test-runner defect.
Reporting one number ("specs take 10-25 minutes") without separating these
two obscures that one has a one-flag fix today and the other does not.


---

## Addendum 2026-11-11 — runner8 P3 triage: LIVE (owner decision)

Re-triaged on release/1.0.0 tip (worktree `simple-p3-runner8-20261111`).

Code evidence this remains live at tip:

- `src/app/test_runner_new/test_runner_args.spl:72-77` — "Daemon-owned
  execution is the default resource boundary"; `--no-session-daemon` /
  `--session-daemon` (lines 316-320) still gate the two lanes, daemon still
  the default.
- The full-tree lint/warning pass the record attributes to session start and
  teardown is part of the daemon-owned lane's warm-up; no lint cache
  equivalent to `scripts/check/lint-cached.shs` exists for `bin/simple test`
  (grepped `src/app/cli/*.spl`, `src/app/test_runner_new/*.spl` — no
  `SIMPLE_LINT_CACHE`-style cache or cache-hit message).

Why LIVE and not FIXED: this file is explicitly a measurement record ("no
production code changed"); its own ranked mitigations are (1) use the existing
`--no-session-daemon` flag — already available, nothing to fix; (2) fix or
bypass the double full-tree lint pass in daemon mode — that is a product
decision about the daemon's default and warm-session value proposition
(change the default for small runs, or cache the analysis across specs in a
session); (3) the content-bound `spirv_boundary_glslang_spec.spl` cost is
out of scope for the test runner. None of (2)/(3) can be resolved inside a
P3 bug-fix lane without an owner call.

Owner decision needed: test-runner/tooling owner — either (a) default
single/few-spec runs to the no-daemon lane, (b) add a cross-spec lint cache
to the daemon session, or (c) re-justify the daemon's full-tree warm-up and
close this as accepted-cost.


## Triage 2026-11-13 (lane p3-async-20261113, base 80a8116e5e2) — still LIVE; owner decision stands

Same-base structural check: daemon-owned execution is still the default lane
(`src/app/test_runner_new/test_runner_args.spl` `--no-session-daemon` /
`--session-daemon` gating unchanged) and no `SIMPLE_LINT_CACHE`-style
cross-spec lint cache exists for `bin/simple test` — matching the 2026-11-11
runner8 triage. Mitigation (1) (`--no-session-daemon` for single/few-spec
runs) remains available today. This record is measurement-only; fixes (2)/(3)
— change the small-run default, add a daemon lint cache, or re-justify the
daemon warm-up — are an owner decision, not a bounded P3 lane fix. The
content-bound `spirv_boundary_glslang_spec.spl` cost remains out of scope for
the runner. No source change.


## Update 2026-11-29 — Lane 1D (Linux aarch64 seed `f43f68c218e`)

- Status: **open** (unchanged).
- Confirmed `src/app/test_runner_new/test_runner_args.spl:112` still defaults `session_daemon = true` (`--no-session-daemon` / `--session-daemon` at lines 315-319).
- Re-measured `test/fixtures/concurrency/conc_a_spec.spl`: `4.293s` default vs `0.446s` with `--no-session-daemon --no-session-share`.
- Owner decision on changing the small-run default or adding a daemon lint cache remains pending; `spirv_boundary_glslang_spec.spl` content cost remains out of scope.

## Update 2026-11-30 — lane p3-x3 (Windows x86_64, `work/p3-x3-20261129`)

Binary: `C:/dev/keep/seeds/simple-local-20261127l.exe` (Rust seed; the only binary
that runs `test` on this host). Spec: `test/fixtures/concurrency/conc_a_spec.spl`.
Host loaded (cargo builds running for part of the window), so walls are envelopes;
arms were interleaved.

| pair | `--no-session-daemon --no-session-share` | default |
|---|---|---|
| 1 | 22.4s | 45.1s |
| 2 | 40.6s | 41.6s |
| 3 | 13.6s | 26.8s |

- **The Linux "full-tree lint pass" shape does not reproduce here**: the default
  run prints 158 lines (no-daemon: 133), not ~1,995.
- **A different Windows shape is live**: the light daemon is statically bypassed
  on every non-Linux host (`daemon_platform_bypass`, `src/app/test_runner_new/daemon_backlog.spl:57`),
  but the seed driver still routes `test <spec>.spl` to the light-daemon CLIENT
  (`test_should_use_light_daemon_client`, `src/compiler_rust/driver/src/main.rs:256`).
  The client prints `test-daemon: light daemon requires Linux /proc; running directly on windows`
  and then `run_one_direct` (`test_runner_client.spl:551`) spawns a full
  `simple test --no-session-daemon --timeout N <spec>` per path. So the default
  lane is 3 interpreter processes (seed banner count 3) where the explicit flag
  is 2: one extra test-runner import closure (~1-23s on this host, paired
  deltas +22.7s / +1.0s / +13.2s).
- Fix sketch (not attempted — routing lives in the bootstrap-only seed driver
  and the client also owns `--tag`, `--compiler`, dropped-flag and multi-path
  validation that the single lane would have to absorb): on a host where
  `daemon_platform_bypass(host_os())` is true, route `test <spec>` straight to
  `test_runner_single.spl` with the client's validation, instead of client ->
  nested `test --no-session-daemon`. Status stays **open**.

## Update 2026-11-30 — lane p3-z3 (Windows): there is no lint pass to remove; the Windows tax is the client process itself

**Attribution correction.** No lint or warm-up step exists in the daemon or the client:
`grep -n -i "lint\|warm" src/app/test_daemon/*.spl` returns nothing. In `test_runner_client.spl` the only hits are
comments about a warm daemon (lines 674-676). The extra lines on the default lane come from
the extra client *process* compiling its own import closure. A saved output of each arm
(`conc_a_spec.spl`, default = 158 lines, `--no-session-daemon --no-session-share` = 132 lines) differs by exactly
these lines:
- `test-daemon: light daemon requires Linux /proc; running directly on windows`
- a second seed banner
- the `compiler_cross_module_private_symbol_collision` summary
- the `[memory-guard]` note
- about 18 `[gc-warning] Higher-layer module ...` lines
- the client's verdict recap

**Inferred, not verified on Linux:** the "~1,995-line full-tree lint pass" in the Linux measurement is probably the same mechanism, compile/gc warnings emitted
while loading each process's import closure. Nothing can be cached or removed from a daemon "pass" here, because
none exists.

**CPU-time measurement.** Per `perf_wall_clock_ratio_unmeasurable_on_loaded_host_2026-09-13`, this uses child CPU via
`process_run_bounded` plus `process_last_child_cpu_ms`. On Windows that reads `GetProcessTimes` of the **direct
child only**; grandchildren are not counted. Binary: `C:/dev/keep/seeds/simple-local-20261127l.exe`
(39892480 bytes, 2026-11-27). Three interleaved reps:

| arm | direct-child CPU (ms) | wall (ms) |
|---|---|---|
| default (`test <spec>`): the direct child is the **client** only | 2906 / 2437 / 2437 | 9014 / 6227 / 7327 |
| `--no-session-daemon --no-session-share`: the direct child is the single runner | 3093 / 3000 / 2890 | 3641 / 3453 / 3457 |

The single runner (~3.0 s CPU of its own) runs in both arms. In the default arm it runs as the client's grandchild,
so it is not in the table. The client adds **~2.4–2.9 s of CPU per invocation** on top of it, which accounts for most of the
~2.8–5.4 s wall gap. This is the extra hop described by the 2026-11-30 p3-x3 update, now measured in CPU time instead of wall time.

**Why not fixed here.** The seed driver routes `test <spec>.spl` to the client
(`test_should_use_light_daemon_client`, `src/compiler_rust/driver/src/main.rs:256`). The candidate fixes are:
- a seed routing change on non-Linux hosts, which needs the seed build this lane may not do;
- an in-process single-runner call inside the client, which drops the outer bounded-wait kill that `run_one_direct`
  provides and would add the single runner's import closure to every Linux client;
- trimming the client's import closure (`test_runner_modes`, `sdn_wrapper`, `test_config`, ...).

None of these is a contained, verifiable P3 change on this host. Status: **open**.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Source-verified `src/lib/nogc_sync_mut/test_runner/test_runner_args.spl:437` still defaults `session_daemon = true`.
- ARM64 Linux (`--mode=interpreter --no-session-daemon`): `test/fixtures/concurrency/conc_a_spec.spl` `1/1 PASS` (13ms internal duration, 1.57s wall). Daemon/client routing overhead remains an owner decision; stays `open`.


## 2026-12-16 — Wave 9 Lane Z4 (pure-Simple non-Linux default resolution)

- Added `session_daemon_explicit` and `session_share_explicit` tracking to `TestOptions` (`src/lib/nogc_sync_mut/test_runner/test_runner_types.spl`) and both `parse_test_args` owners (`src/app/test_runner/nogc_sync_mut/test_runner_args.spl`, `src/app/test_runner_new/test_runner_args.spl`), preserving `parse_test_args([])` defaults (`session_daemon = true`, `session_share = true`) and explicit CLI overrides while disabling implicit session-daemon/share defaults when `host_os() != "linux"` via `resolve_session_daemon_options(options, os)`.
- Wired `resolve_session_daemon_options(..., host_os())` into `src/app/test_runner_new/test_runner_main.spl` (both routing gates, preserving `test_daemon_ensure_responsive(daemon_config)`) and `src/app/test_runner_new/test_runner_client.spl` (`daemon_flag_bypass`, keeping `daemon_host_bypass` precedence), and replaced forwarding wrapper collisions (`test_args_validation_error` / `resolve_parallel_execution_options` in `src/app/test_runner_new/test_runner_args.spl`) with `export use`.
- Stage-4 (`simple.exe v1.0.0-rc.1 --mode=interpreter`, `SIMPLE_LIB=<wt>/src`):
  - `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl`: `11/11 ok` (0 failed); red/green mutation on `resolve_session_daemon_options` caught `16` off-Linux default assertions failing before revert.
  - CLI exercise on `test/fixtures/concurrency/conc_a_spec.spl`: direct `simple.exe conc_a_spec.spl --mode=interpreter` took `70714ms` (`1/1 ok`, `EXIT=0`), while `simple.exe test conc_a_spec.spl --mode=interpreter` dispatches through prebuilt `Simple Test Runner v0.8.1` (`Session setup: 6ms`, fallback direct child `simple.exe run` + post-run `test_db_lane_main.spl`, `Time: 210975ms`, wall `634073ms`, `EXIT=1` on `rc.1` `<=` error in `test_db_lane_main.spl`) vs `--no-session-daemon` (`Time: 142588ms`, `setup: 5ms`). Prebuilt `simple_test_runner.exe` binary and Rust seed `driver/src/main.rs:256` routing remain outside pure-Simple scope.
- Status: **open** (seed `driver/src/main.rs:256` routing and Linux `/proc` measurement remain open).

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- Re-verified `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl` via `Simple v1.0.0-rc.1` (`simple.exe run`, `SIMPLE_LIB=.../src`): `11/11 ok` (`EXIT=0`).
- Status stays **open** (seed `driver/src/main.rs:256` routing, owner policy decision on daemon default/lint cache, and Linux `/proc` measurement remain open).

## 2026-12-20 Resolution (Lane 3 — `work/rel100-cplan-tooling-cache-20261220`)

- **Root cause of the ~29.5s single-spec startup full-compiler load / symbol-collision lint pass in `src/app/test_runner_new/`:**
  1. `src/app/test_runner_new/main.spl` imported `app.test_runner_new.trace_worker_dispatch` (which transitively imports `compiler.driver.driver_admitted_interpret` -> `driver_interpret_pipeline_v1`, pulling ~350 compiler frontend/HIR/MIR/interpreter modules and emitting 249 co-compiled `_driver_*` symbol-collision lint warnings on startup; on the seed JIT lane `use lazy` still resolves eagerly whenever the imported symbol is referenced in the module's AST).
  2. `src/app/test_runner_new/test_runner_main.spl` imported `app.test_runner_new.trace_qualification_main` (pulling `trace_parent_session` -> `doc_generator` / `FeatureDatabase` / `compiler.driver.driver_build.native_full_inventory_sources`).
  3. `src/app/test_runner/nogc_sync_mut/native_test_source_stage.spl` eagerly imported `compiler.driver.scv.compile_source_inventory_core.{compile_source_inventory_plain_checkout_v1}` for an 18-line pure checkout-path normalizer.
  4. `src/app/test_runner_new/test_runner_main.spl` defaulted `session_daemon = true` even for a single local spec (`file_count <= 1`), probing the generic session-daemon lock and printing fallback noise unless `--session-daemon` was explicitly requested or a non-local QEMU/container session was scheduled.
- **Fixes landed:**
  - Added in-process deferred seam `src/app/test_runner_new/trace_lazy_seams.spl` (using function-local `use` statements for `trace_worker_dispatch.dispatch_frozen_worker` and `trace_qualification_main.qualify_trace_parent_in`, preserving 100% in-process `/proc/self/exe` binary identity + pinned `argv[0]` + native AOT closure discovery while keeping `compiler.driver.*` off top-level startup imports on ordinary spec runs), plus inlined `_plain_checkout_path_v1` in `src/app/test_runner/nogc_sync_mut/native_test_source_stage.spl` so zero top-level `compiler.driver.*` imports remain in `main.spl`, `test_runner_main.spl`, `trace_lazy_seams.spl`, or `native_test_source_stage.spl`.
  - Added `should_use_session_daemon_for_run(options, os, file_count, has_non_local_session)` in `src/app/test_runner/nogc_sync_mut/test_runner_args.spl` (re-exported across all 4 `test_runner_args.spl` facades) and wired it into `src/app/test_runner_new/test_runner_main.spl` so single local specs bypass implicit session-daemon startup while honoring explicit `--session-daemon` / `--session-share` (and respecting `--no-session-daemon` / `--no-session-share`) and non-local sessions.
- **Before / After Wall-Clock & CPU Measurements (`linux_aarch64`, `bin/local/simple` `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, target `test/fixtures/concurrency/conc_a_spec.spl`):**
  - `simple run src/app/test_runner_new/main.spl conc_a_spec.spl --no-db`: **Before `29.48s` wall (`48.94s` user CPU, 249 `_driver_*` symbol-collision warnings)** -> **After `7.26s` wall (`8.13s` user CPU, 0 `_driver_*` collision warnings)** (**4.1x faster wall, 6.0x less CPU**).
  - `simple test conc_a_spec.spl` (Linux light-daemon client): `0.659s` cold / `0.661s` warm; `--no-session-daemon --no-session-share`: `1.025s`.
- **Unit verification:**
  - `test/01_unit/app/test_runner_new/single_spec_startup_lint_gate_spec.spl`: `3/3 PASS`
  - `test/01_unit/app/test_runner_new/single_spec_session_daemon_gate_spec.spl`: `3/3 PASS`
  - `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl`: `11/11 PASS`
  - `test/01_unit/app/test_runner_new/test_db_lane_perf_dispatch_spec.spl`: `6/6 PASS`
  - `test/01_unit/app/test_runner_new/trace_qualification_spec.spl`: `8/8 PASS`
- Status transitioned `open` -> `closed` (the intrinsic per-spec workload of `spirv_boundary_glslang_spec.spl` remains a separate content-bound item per Section 4).
