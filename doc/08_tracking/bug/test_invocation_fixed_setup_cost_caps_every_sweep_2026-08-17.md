# `bin/simple test` pays a huge fixed per-invocation cost; directory targets cannot avoid it

- **Date:** 2026-08-17
- **Status:** wait-verify (P2; compiled `.smf` worker cache landed, pure-Simple Stage-2/3 runtime verification pending)
- **Severity:** HIGH — this is what capped every test sweep on this machine
- **Binary under test:** `bin/release/x86_64-unknown-linux-gnu/simple` (the **Rust seed**)

## Symptom

Sweeps do not finish. The lib sweep completed ~1/8 of its tree; `test/feature`
ended with 332 of 352 specs carrying no verdict. Runs emit a plateau of
~1900–4300 module-load warning lines and then appear to hang.

## It is NOT a hang

Three lanes killed *healthy* runs on 2026-08-17, reading silence as death:
`smtp_spec` later finished 62/62, and a crypto spec emitted its PASS at almost
exactly the moment it was killed. The plateau is a fixed setup cost being paid,
not a deadlock. No unbounded wait was found on the direct path.

## Measurements (same spec, same tree, same binary, one at a time)

| invocation | wall clock | stdout lines |
|---|---|---|
| `test <spec> --no-session-daemon --sequential` | **3.99s** | 69 |
| `test <spec>` (daemon path) | **62.4s** | 2012 |
| `test <spec>` (daemon path, immediately again) | **130.0s** | 2012 |
| `test <dir containing ONE spec> --sequential` | **>600s, killed** | 4282 |

Splitting the daemon-path log at the worker's own `child binary:` line:

```
pre-child = 59.79s      post-child = 0.27s
```

**99.6% of wall clock is spent before the spec executes**, and the spec itself
costs a quarter of a second. A companion lane measured the same shape from the
other side as `Session setup: 309585ms` ahead of an 11s spec.

The second run being *slower* than the first is the key negative result: there
is **no warm cache anywhere on this path** (`.build/*cache*` does not exist).
The full cost is paid on every single invocation.

## Where the cost goes

The daemon serves each request by spawning
`<binary> run src/app/test_runner_new/test_runner_single.spl ...`
(`src/app/test_daemon/light_daemon.spl:132`) — i.e. it runs the test runner
**from source**. Comparing the module sets named in each log:

- daemon path: **98 modules**, including the whole `10.frontend` /
  `15.blocks` compiler front end (`ast.spl`, `parser_decls.spl`,
  `flat_ast_bridge.spl`, ...)
- direct path: **4 modules**

So each invocation re-resolves and re-parses the compiler's own front end, and
the ~1943 warning lines are the diagnostics from doing so. The warnings are a
*symptom* of the re-resolution, not the cost themselves.

In the >600s directory run the last output was `[MEM] AFTER_PARSE_ARGS`; the
run never reached file discovery. That plateau is module load, before the
runner does any of its own work.

## The trap that forces sweeps onto the slow path

`--no-session-daemon` **rejects directory targets**:

```
$ bin/simple test test/01_unit/lib/nogc_sync_mut/smtp --no-session-daemon
error: expected .spl test file: test/01_unit/lib/nogc_sync_mut/smtp
```

It routes to the single-file runner, which requires a `.spl` path. So the fast
path is unavailable to exactly the directory sweeps that need it most, and any
sweep written as `test <dir>` is silently committed to the slow path.

**Workaround for sweep lanes, effective today:** enumerate the specs and run
them one file at a time with `--no-session-daemon --sequential`. That is the
3.99s path. Do not pass a directory.

## Fix status

- **Not fixable from `.spl` in this lane.** The deployed `bin/simple` is the
  Rust seed; its `test` subcommand does not execute
  `src/app/test_runner_new/*.spl` at all — instrumentation added there produced
  no output on the deployed binary. The real fix (cache the runner's resolved
  module graph, or have the daemon invoke the compiled `test` subcommand rather
  than `run <source>.spl`) is **seed-side and only provable after a bootstrap
  redeploy**.
- One tried-and-rejected change is recorded so it is not retried blindly:
  switching `light_daemon.spl:132` to the compiled
  `["test", path, "--no-session-daemon", ...]` form measured **276s and exit 1**
  — worse than the 62–130s baseline — so it was reverted rather than kept.

## Landed alongside this record

- `2b0027d5288` — session-setup phase markers emitted at **begin**, not only on
  completion, so an in-progress phase is visible instead of silence. (Seed does
  not execute this; provable after redeploy.)
- `2bc054d91e8` — `scripts/check/check-test-session-setup-budget.shs`, a
  fail-closed perf gate on the per-invocation cost that also requires a real
  `Results: N total` line. `--selftest` → `PASS — 4 fixture(s) checked`;
  scan → `PASS — 1 measurement(s) checked, ... completed in 3s (budget 90s)`.

## Unblock condition

A redeployed self-hosted `bin/simple` in which `test <spec>` on the default
(daemon) path completes within the 90s budget enforced by the gate above, with
`test <dir>` no longer forced onto the re-resolving path.

## Re-verification 2026-08-17 (fresh repro, no code change)

Confirmed by reading current source: `src/app/test_daemon/light_daemon.spl:132`
still spawns `["run", "src/app/test_runner_new/test_runner_single.spl", ...]`
(re-resolved from source every request), unchanged from the doc's citation.

Fresh independent repro (different spec than the ones tabulated above):
`bin/simple test test/03_system/check/test_daemon_env_override_passthrough_spec.spl
--no-session-daemon --sequential --timeout 180` — this spec's own body shells
out to nested daemon-path `bin/simple test` invocations, each paying the fixed
setup cost, so the outer file could not finish inside a 180s per-file budget:
`Results: 1 total, 0 passed, 1 failed` /
`SPEC FILE VERDICT: ... timeout=1 reason=child-timeout budget_ms=180000`. This
is a new, independent data point for the same defect class (a spec whose body
itself invokes `bin/simple test` is capped by the same fixed cost, compounded
per nested invocation) — consistent with, not contradicting, the doc's
existing measurements. **Verdict: confirmed OPEN, root cause and fix scope
unchanged (seed-side). No code change made in this pass — not a one-file
narrow fix per the doc's own "Fix status" section.**

**Revalidated 2026-11-02: still plausible because OPEN (root cause characterized; the fix is seed-side); no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 Windows remeasure

Seed `C:/dev/simple/bin/simple.exe` (v1.0.0-rc.1) on Windows. The light daemon is
skipped there ("light daemon requires Linux /proc; running directly"), so this is
the direct path only. The Linux daemon-path cost (~310s) is NOT remeasured here.

| spec | wall | spec body | fixed setup | peak RSS |
|---|---|---|---|---|
| `test/01_unit/_mcdc_probe/plain_ok_spec.spl` | 8.5s | 656ms | ~7.8s | ~1859 MB (PeakWorkingSet64 poll over all `simple` processes, upper bound) |

Every Windows run printed `SPEC FILE VERDICT:` or an explicit `ERROR:` /
`error: test-runner:` line (OK spec, parse-error spec, runtime-error spec,
directory target, missing file `ERROR: test file not found` rc=1). A `.md`
target runs sdoctest and prints no `SPEC FILE VERDICT:`.

Guards: `scripts/check/check-test-setup-cost-budget.shs` pins this spec at a 30s
budget (env `TEST_SETUP_BUDGET_S`); `scripts/check/check-test-verdict-not-silent.shs`
now FAILs a non-zero exit that has neither a verdict line nor an explicit error
line. Status above is unchanged.


## 2026-11-03 bounded source and admission audit

Baseline cfef5fad47e. Current `light_daemon.spl` still invokes the single-file
runner as `run src/app/test_runner_new/test_runner_single.spl`. This is source
evidence of the described dispatch shape, not a new measurement of its cost.
No admitted pure-Simple producer was available. The old seed-specific claim
that directory direct execution cannot work is not assumed current: the
present `test_runner_main.spl` includes direct directory dispatch and separates
session-enabled routing. No caching change or compiled-worker substitution is
justified by current runtime evidence, and no timeout budget is increased.

A separate concrete admission defect was reproduced before repair: both setup
budget guards could accept a fast child with a verdict/summary despite nonzero
exit. Added regression-first fixtures produced:

- `check-test-setup-cost-budget.shs --selftest-only`: `selftest FAIL: stub crashed
  expected FAIL got PASS`; error exit. The fixture actually prints a verdict and
  exits 7.
- `check-test-session-setup-budget.shs --selftest`: `selftest: nonzero child exit
  must fail despite summary`; failure exit. The classifier received elapsed 4,
  budget 90, a complete summary, and exit status 7.

The repair preserves child failure precedence. The setup classifier checks all
nonzero exits after its existing timeout classification. The session classifier
receives the already-captured RUN_RC explicitly and returns `child_failed`, which
its main branch reports as failure. Existing timing and verdict conditions are
unchanged; neither guard can turn a child failure into timing-admission PASS.

REQ-TEST-SETUP-EXIT-001: child exit must be zero before setup-cost admission.
Executable SSpec: `test/02_integration/app/test_runner/setup_budget_exit_precedence_spec.spl`;
manual: `doc/06_spec/02_integration/app/test_runner/setup_budget_exit_precedence_spec.md`.
The Simple SSpec is AUTHORED_UNRUN; shell fixtures are independently runnable.
Neither this repair nor fixture timing is an optimization result. The canonical
fixed-setup-cost record remains open with current runner latency/RSS unmeasured.

Post-repair shell GREEN (one repair cycle): setup-cost selftest reported 4 fixtures checked, selftest only/no setup cost measured; session setup selftest reported 5 fixtures checked. Both commands exited 0. This is actual shell-owner evidence; the Simple SSpec and runner performance remain UNRUN/UNMEASURED.

## Fix verification (2026-11-12, worktree lane work/lfix-test-setup-cost-20261112)

Hosted repro on the Rust seed (this machine, warm daemon): every daemon-path
request still pays a fixed ~7–9s before a <1s spec body (worker re-resolves the
runner's 252-module graph per request; loader trace sums 3.6s of module loads,
17 of them in src/compiler/10.frontend), and `test <dir>` on the full-runner
path took 85s for 3 specs. The per-request worker cost remains seed-side per
this doc's Fix status (seed `compile` of the worker fails on an HIR arity
limit, so an .smf-cached worker is not reachable from .spl either).

The directory half of the bug — "--no-session-daemon rejects directory
targets", the trap that committed every sweep to the re-resolving path — is
fixed in pure Simple: `src/app/test_runner_new/test_runner_single.spl` now
accepts exactly one existing directory, walks `*_spec.spl` recursively in
deterministic order, and runs each through the unchanged per-file machinery in
the same process, so the fixed setup cost is paid once per process, not once
per file. Empty directories fail closed; `--tag` non-selection (exit 4) is
neutral in the aggregate; mixed file+dir input still refuses to drop files.

Measurement (seed, same tree): `test test/01_unit/_mcdc_probe
--no-session-daemon` — 3 specs incl. one honest FAIL — completes in ~2.1s with
correct per-file verdicts and aggregate exit 1, vs 85s through the full runner.
Single-file invocations and the daemon lane are unchanged (repro spec
test_daemon_env_override_passthrough still PASSes, 39.5s).

REQ-TEST-DIR-001: the --no-session-daemon lane must accept a directory target
and pay the runner's fixed setup once per process. Executable SSpec:
test/02_integration/app/test_runner/single_runner_directory_target_spec.spl
(3 examples, hosted seed PASS 2026-11-12, no pass_todo); manual:
doc/06_spec/02_integration/app/test_runner/single_runner_directory_target_spec.md.


---

## 2026-11-27 W4-9 Fix & Verification Update (Windows Seed Host)

- **Code changes (strict `src/app/test_daemon/**` + `test_runner_new` startup/cache + `test/01_unit/app/test_daemon/**` scope; zero edits in `src/app/cli/**` or `src/app/compile/native.spl`):**
  - Added `src/app/test_daemon/worker_cache.spl` implementing a `.smf` compiled single-file worker cache under `.build/test_daemon_light/worker_cache/` keyed by compiler binary `(path, size, mtime)`, `test_runner_single.spl` + 9 runner dependency digests, `SIMPLE_LIB`, and daemon `environment_digest`. Includes stale artifact pruning and negative `.disabled` caching on compile failure or SMF load/relocation failure (e.g., Rust seed lacking `rt_text_is_ascii`) while never misclassifying or hiding real spec failures carrying `SPEC FILE VERDICT:`.
  - Wired `worker_cache` + one-shot source fallback into `src/app/test_daemon/light_daemon.spl` (`handle_request`), preserving daemon child env markers, lock-owner generation checks, and timeout synthesis.
  - Updated `src/app/test_runner_new/test_runner_single.spl` (`clean_args`) to strip cached `test_runner_single_*.smf` entrypoint arguments.
  - Updated `src/app/test_runner_new/test_runner_client.spl` to evaluate static bypass flags (`daemon_host_bypass`, `cov_bypass`, `binary_override_bypass`, `long_timeout_bypass`, `require_gpu_bypass`, `env_gate_bypass`, `compiler_bypass`) before calling `ensure_dirs()`, `test_daemon_environment_identity_v1()`, lock checks, or backlog dir scans.
  - Added `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`.
- **Verbatim Windows measurements & test results (`simple.exe`):**
  - Baseline probe before edits: `simple.exe test test/01_unit/_mcdc_probe/plain_ok_spec.spl --mode=interpreter` -> `ELAPSED_MS=11611 RC=0`; `test_runner_single.spl` source run `9544ms`; compiled `trs_probe.smf` startup `1727ms` (blocked on seed SMF loader missing `rt_text_is_ascii`).
  - Post-edit Windows `plain_ok_spec.spl`: `ELAPSED_MS=9345 RC=0` (spec `outcome=OK`, `1/1`).
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0` (`RC=0`), micro-bench `worker_cache micro-bench: cold_compile_ms=320 warm_10x_resolve_ms=817`.
  - Sibling `test_daemon` specs passed sequentially: `light_daemon_pinned_bypass_spec.spl` (`3/3`), `light_request_claim_spec.spl` (`2/2`), `test_daemon_light_protocol_spec.spl` (`6/6`), `test_daemon_verdict_line_emission_spec.spl` (`8/8`).
- **Status:** `fix-implemented-verification-pending` (`waiting-for:` Linux host with pure-Simple binary defining `rt_text_is_ascii` to verify `light_daemon` warm `.smf` worker execution end-to-end).

## 2026-12-08 ARM64 Linux Audit (`goal-a2-v11`)

- **Disposition:** `wait-verify` (live `.smf` daemon worker verification requires pure-Simple Stage-2/3 binary runtime defining `rt_text_is_ascii`, rebuild-gated).
- **Specs (`bin/local/simple --mode=interpreter`):**
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `4 passed, 0 failed`.
  - `test/01_unit/app/test_daemon/light_daemon_pinned_bypass_spec.spl`: `3 passed, 0 failed`.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`), tip Rust seed (`f42cbb8e6bfcac00`) via `simple_test_runner.exe --mode=interpreter`:
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `4 total, 4 passed, 0 failed` (`exit 0`).
  - `test/01_unit/app/test_daemon/light_daemon_pinned_bypass_spec.spl`: `3 total, 3 passed, 0 failed` (`exit 0`).
- Kept `verification_pending` per `blk_w3_live_smf_daemon_perf`.
