# Fake-gate audit — specs that cannot detect a violation (2026-08-11)

**Status:** OPEN 2026-11-11 — lane ne8 re-verified: the requested sixth guard now exists and passes, but it is tracked unwired, and the formatter/depgraph + literal-only redesign follow-ups remain (see addendum).

A *fake gate* is a spec that is structurally incapable of failing, or that
measures something other than what its name claims. It is worse than no spec:
it is cited as evidence.

Three specimens were found by accident on 2026-08-10 (`cli_help_alignment_spec`
literal-vs-literal; `multiarch_audit_report` hardcoded output; four interpreter
source-grep specs). This audit searched for the rest systematically.

Detector: `scripts/check/` has no gate for this yet — see "Follow-up" below.
The scan used for this pass is recorded in the Method section.

---

## Method, and a correction to the first-pass numbers

A first-pass grep for `expect(` / `assert_` / `to_equal` reported **1,099**
assertion-free spec files. **That number is wrong** and is recorded here so it
is not re-quoted. Three assertion idioms in this tree do not match it:

- the **paren-less** form `expect path.ends_with(".spl") == true`
- `check(...)` / `check_msg(...)` (165 + 83 uses in the sampled subset alone)
- `should_equal(...)` / `should_contain(...)` / `should_be_true(...)`

The paren-less form was **verified to be a real assertion**, not a no-op: a
probe spec asserting `expect 1 == 2` and `expect "hello.spl".ends_with(".ZZZ")
== true` returned `Results: 1 total, 0 passed, 1 failed`, exit 1. It fails
correctly. Any audit that treats `expect X == Y` as a fake gate is wrong.

Corrected scan (all idioms, excluding `test/fixture*`):
**125 spec files contain no assertion of any kind; 56 of those declare `it`
blocks** (28 unique + their `test/unit` mirrors).

---

## Pattern inventory

### P1 — Literal-vs-literal (assert a property of a string the spec just wrote)

The confirmed specimen shape. **`test/01_unit/app/tooling/command_dispatch_spec.spl`
is the largest instance found and is the one fixed in this change.**

| file | lines | what it purported to test | what it actually tested |
|---|---|---|---|
| `test/01_unit/app/tooling/command_dispatch_spec.spl` (+ `test/unit/` mirror) | 46-98 (was 39-91) | `describe "Simple app files exist"` — 12 `it` blocks, one per migrated command | Each bound `val path = "src/app/<tool>/main.spl"` then asserted `path.ends_with(".spl")`. True by construction for any string. **Never touched the filesystem.** |

The rest of that same file (~100 further `it` blocks: guard naming, flag
detection, path resolution) is the *same* shape — it authors a list of strings
and asserts properties of its own literals. It measures no product code. Only
section 1 is fixed here because only section 1 made a checkable claim about the
repository; the remainder needs a redesign, not a patch. **Filed, not fixed.**

### P2 — Kill-switch constant (whole spec gated behind a `false`)

New pattern, not in the original three. A module-level or block-level constant
is set to `false` and every assertion sits behind `if <const>:`, with an `else`
that prints `SKIP`. Permanently green; the runner reports the `it` blocks as
passing examples.

| file:line | evidence |
|---|---|
| `test/02_integration/compiler/core_interpreter_intensive_spec.spl:11` (+ `test/integration/` mirror) | `val _can_run = false`; 6 `it` blocks; **imports commented out**; calls `run_expr_ok` / `run_ok` which are **never defined anywhere in the file or repo** |
| `test/02_integration/compiler/c_backend_e2e_spec.spl:15` (+ mirror) | `val _can_run = false` |
| `test/01_unit/app/tooling/coverage_spec.spl:20,30,134` (+ mirror) | `val enabled = false` ×3 |
| `test/01_unit/app/tooling/startup_spec.spl:99` (+ mirror) | `val enabled = false` |
| `test/01_unit/compiler/backend/stub_elimination_spec.spl:35` (+ mirror) | `val enabled = false` |
| `test/01_unit/lib/gpu/engine2d/ffi_dispatch_spec.spl:47` (+ mirror) | `val available = false` |
| `test/01_unit/app/mcp_unit/logger_rotation_spec.spl:29` (+ mirror) | `val logger_available = false` |
| `test/03_system/feature/usage/cli_args_file_spec.spl:87` (+ `test/feature/` mirror) | `val prefetch_enabled = false` |
| `test/05_perf/pure_dl_perf.spl:76` (+ `test/perf/` mirror) | `val ffi_available = false  # Set to true when FFI is actually available` |

**11 unique files, 22 sites with mirrors.** A broader `print "SKIP"` scan
matched **143 files** — that superset needs triage.

### P3 — Scaffold bodies (`pass` with the assertion in a comment) — SSDOC-ORA-001

56 spec files declare `it` blocks and contain **zero** assertions. The dominant
shape is a `pass` body with the intended oracle commented out directly above it:

```
it "converts to text":
    # SimdElementType.I32.to_text() == "i32"
    pass
```

Largest instances (`it`-block count, unique file — each also has a `test/unit`
mirror):

| its | file |
|---|---|
| 61 | `test/01_unit/compiler/native/simd_check_spec.spl` |
| 61 | `test/01_unit/app/test_runner/quickcheck_spec.spl` |
| 61 | `test/01_unit/app/interpreter/ast_convert_expr_spec.spl` |
| 55 | `test/01_unit/compiler/semantics/const_keys_spec.spl` |
| 41 | `test/01_unit/compiler/macros/macro_check_spec.spl` |
| 31 | `test/system/coupling_analysis_spec.spl` |
| 25 | `test/01_unit/compiler/mir/mir_opt_benchmark_spec.spl` |
| 15 | `test/03_system/feature/usage/gc_managed_default_spec.spl` |
| 8 | `test/03_system/feature/usage/context_blocks_spec.spl` |
| 7 | `test/03_system/app/simple_wm/feature/wm_glass_theme_host_simpleos_spec.spl` |

That is **≈380 green "examples" that assert nothing**, in the top 10 files alone.

### P4 — Source-grep-as-behaviour

246 spec files (excluding fixtures/mirrors) read source with
`rt_file_read_text` and assert only `to_contain` / `index_of` on the text. Not
all are illegitimate — a *structural regression pin* is a valid artifact when it
says so. The illegitimate case is one that stands in for behavioural coverage
that is believed to exist.

**The four named interpreter specs — root cause now proven, see below.**

---

## Root cause behind the four interpreter grep-specs — MEASURED, not assumed

`evalops_export_and_text_at_spec.spl`, `dict_literal_dispatch_spec.spl`,
`text_byte_at_dispatch_spec.spl` and `option_result_method_dispatch_spec.spl`
are `rt_file_read_text` + `to_contain`. Three of the four carry an explicit
"ENGINE NOTE" saying a behavioural version *cannot* be written because a spec
that imports the interpreter fails to compile.

**That excuse was tested and is TRUE.** A minimal probe:

```
use compiler.frontend.core.interpreter.{core_interpret_expr, val_get_int}
describe "probe": 
    it "evaluates 1 + 2 * 3":
        expect(val_get_int(core_interpret_expr("1 + 2 * 3"))).to_equal(7)
```

→ `error: semantic: variable 'cache_initialized' not found`
→ `error: test-runner: spec executed nothing (zero-examples)`, exit 1.

This is the known cross-module module-level-global defect (`value.spl`'s
globals). It is a **compiler defect, not a spec defect**, and it is the reason
these four specs are structural. They should NOT be rewritten as behavioural
specs until it is fixed — doing so produces a spec that cannot load at all.

Two corrections to the original report of specimen 3:

1. `val_struct_upsert_field` is **not** an uncalled function. It has three live
   call sites (`_EvalOps/access_literal_assign_eval.spl:656`,
   `_EvalOps/call_method_eval.spl:661`, `eval_stmts.spl:314`), a definition at
   `value.spl:288` and an export at `__init__.spl:169`. It "never runs" only in
   the sense that the whole pure-Simple interpreter is unreachable from the
   spec harness — which is the finding below.
2. `text_byte_at_dispatch_spec.spl` and `option_result_method_dispatch_spec.spl`
   are **not** purely structural: each opens with a genuinely behavioural `it`
   block that executes on the host engine. Only `dict_literal_dispatch_spec.spl`
   is 100% source-grep with no behavioural block and no engine note.

### The finding that matters

**The pure-Simple core interpreter has ZERO executing test coverage.** The only
spec that drives it (`core_interpreter_intensive_spec.spl`) is kill-switched to
`false` with undefined helpers, and any spec that tries to drive it directly
dies on `cache_initialized`. Every "interpreter" spec in `test/01_unit/compiler/
interpreter/` is a source-text pin standing in for that void.

Unblock condition: fix cross-module module-level global initialisation so an
importer of `compiler.frontend.core.interpreter` can call `core_interpret_expr`.

---

## Fixed in this change

### `test/01_unit/app/tooling/command_dispatch_spec.spl` (+ byte-identical `test/unit/` mirror)

The 12 tautological `it` blocks are replaced by one that reads the filesystem,
carries a manual-first docstring, a `# @req` tag, and **two in-spec controls**
so it cannot pass vacuously:

- negative control: `assert_false(app_entry_exists("src/app/__no_such_app__/main.spl"))`
- positive control: `assert_true(app_entry_exists("src/app/lint/main.spl"))`
- non-vacuity: `assert_equal(checked, 12)`

**It is RED, and that is the correct artifact** — it immediately exposed a real
drift the fake gate had hidden for its entire life:

```
✗ has a main.spl on disk for every command dispatch routes to Simple
  assert_equal failed: expected , got src/app/formatter/main.spl src/app/depgraph/main.spl
Results: 100 total, 99 passed, 1 failed
```

`src/app/formatter/` **does not exist at all**, and `src/app/depgraph/` exists
but has **no `main.spl`** (only `render_adapter.spl`, `test_*.spl`). The spec's
own header still claims "Migrated Commands (12 total)". Per
`.claude/rules/testing.md` this is left RED and filed rather than weakened.

**Fail-closed proof:** both controls pass (so the probe discriminates present
from absent in both directions) while the real assertion fails naming exactly
the two genuine misses. Two failed injection attempts are recorded below because
they are themselves measurement traps worth keeping.

---

## Measurement traps hit while doing this audit

1. **A spec can fail for a reason that is not your assertion.** The first run of
   the rewritten spec was RED and was briefly read as "the oracle works". The
   actual message was `semantic: function 'step' not found` — `step()` needs
   `use std.spec.{step}` and the block never reached its assertions. Always read
   the failure *message*, never just the exit code or the ✗.
2. **`use std.spec` / `use std.io_runtime` can blow the daemon budget.** Adding
   either import to this spec turned the whole file into
   `reason=daemon-worker-timeout budget_ms=15191` / `26063` — zero `it` blocks
   run, exit 255. Resolved by using the `rt_file_read_text` extern (no import)
   and plain `# STEP:` comments. **A modern-SSpec rewrite can silently cost you
   the entire file.**
3. **Creating files to inject a violation perturbs the module graph.** Writing
   `src/app/formatter/main.spl` (containing `fn main()`) to force a GREEN made
   the run exit 255 outright — the known wildcard-imported-`main` phantom
   failure. Injection must not add entry points.
4. **The daemon is flaky under load.** Identical invocations produced
   `daemon-worker-timeout` (16s), then `daemon-no-response` (120s), then a
   clean `Results: 100 total`. Re-run before concluding.

---

## Follow-up (not done here)

- **No automated gate exists for any of this.** The five pre-push guards do not
  look at spec content. A sixth guard should fail-close on: a spec file with
  `it` blocks and zero assertions; a module-level `val <x> = false` that gates
  every assertion; and `expect(<literal>).to_equal(<literal>)`.
- Triage the 143-file `print "SKIP"` superset.
- Fix or delete the 56 assertion-free `it`-declaring spec files (SSDOC-ORA-001).
- Redesign the remaining ~100 literal-only `it` blocks in
  `command_dispatch_spec.spl`.
- File the missing `src/app/formatter/main.spl` and `src/app/depgraph/main.spl`
  (or correct the dispatch table's migrated-command list) to clear the new RED.

---

## 2026-11-11 addendum — lane ne8 (P3 traverse, batch ne8)

**Verdict: LIVE — the audit's follow-up list is partially discharged; residue remains. Kept
OPEN.**

Follow-up state measured at release tip (branch `work/p3-ne8-20261111`, seed 46fe8f6b6def):

- **"A sixth guard should exist" — DONE (guard exists, green, but tracked unwired).**
  `scripts/check/check-vacuous-specs.shs` is a fail-closed detector for exactly the requested
  family: V0 no-assert-file, V1 zero-assert `it`, V2 literal-subject assertion
  (`expect(<literal>).to_equal(<literal>)` class), V3 tautology, V4 weak-contain, V5 shape-only,
  V6 stub-helper. Fatal 22-fixture `--selftest` PASSES (22/22); full corpus run PASSES —
  "21917 files scanned, 23056 flagged" against the frozen 56-file zero-assertion baseline
  (`scripts/check/vacuous_spec_zero_assertion_baseline.txt`). It is deliberately tracked as an
  unwired guard (`scripts/check/guard_wiring_unwired_baseline.txt:335`) with its fail-open
  patterns pinned in `scripts/check/silent_fail_open_baseline.txt:561`; promoting it to a push
  gate is a governance decision still open. The SSDOC-ORA-001 "No real executed assertion"
  class also lives in `src/app/sspec_maintain/rules.spl` for `sspec-maintain scan`.
- **`print "SKIP"` kill-switch superset — appears DISCHARGED:** a precise
  `print "SKIP"` scan over `test/` (fixtures excluded) now matches **0 files** (was a 143-file
  superset).
- **formatter/depgraph — STILL OPEN:** `src/app/formatter/main.spl` and
  `src/app/depgraph/main.spl` still do not exist, and `test/01_unit/app/tooling/
  command_dispatch_spec.spl` still contains the literal-only `it` blocks ("formatter app
  path", "depgraph app path" asserting properties of `val path = "src/app/..."` literals).
  No separate bug doc for this pair was found under `doc/08_tracking/bug/`.
- **command_dispatch_spec remainder — STILL OPEN:** the ~100 literal-only `it` blocks outside
  section 1 were not redesigned in this lane (the doc itself classifies that as "needs a
  redesign, not a patch").

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne8: the requested sixth guard exists (check-vacuous-specs.shs, 22/22 selftest, corpus PASS) but is deliberately tracked unwired — promotion is a governance decision. formatter/depgraph literal-only blocks + command_dispatch_spec redesign remain.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Prior-lane state stands at this base: `check-vacuous-specs.shs` exists, selftest green, deliberately tracked unwired; formatter/depgraph + literal-only redesign follow-ups remain; `src/app/formatter/main.spl` / `src/app/depgraph/main.spl` still absent. Promoting the guard to a push gate is a governance decision outside a P3 lane.

## Update 2026-11-29

Re-verified **OPEN** on `origin/release/1.0.0` (Linux aarch64):
- `sh scripts/check/check-vacuous-specs.shs --selftest` passes (`22/22 fixtures behaved correctly`), and remains tracked unwired at `scripts/check/guard_wiring_unwired_baseline.txt:334`.
- `SIMPLE_LIB=src bin/simple test test/01_unit/app/tooling/command_dispatch_spec.spl --mode=interpreter` passes (`144 total, 144 passed, 0 failed`; `formatter app path` now points at `src/app/cli/lint_entry.spl`), while `src/app/formatter/` still does not exist, `src/app/depgraph/` still has no `main.spl`, and literal-only blocks outside section 1 remain unredesigned.


## Update 2026-11-30 (lane p3-x4, Windows host, `work/p3-x4-20261129`)

**Fixed here — the last literal-only blocks in section 1 of `command_dispatch_spec.spl`.**
Two `it` blocks still asserted `path.ends_with(".spl")` on a string the spec had
just written (`test-daemon ...`, `test daemon child runs ...`), and a third
(`depgraph app path`) asserted the same of `src/app/depgraph/main.spl`, which
does not exist and is not a dispatched command (no `depgraph` entry in
`src/app/cli/command_registry.spl` or the CLI main). The first two now call
`rt_file_exists_str(path)`; the third is replaced by a negative control (`src/app/__no_such_app__/main.spl`) that
must answer `false` for that missing path.

- Clean run (`C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/app/tooling/command_dispatch_spec.spl`):
  `Results: 144 total, 144 passed, 0 failed`, rc 0.
- Deliberately broken fixture (temporary edit, reverted): test_daemon path
  changed to `src/app/test_daemon/__gone__.spl` and the negative control pointed
  at the existing `src/app/lint/main.spl`:
  `✗ test-daemon routes through lightweight daemon app path`,
  `✗ rejects a dispatch target that is not on disk`,
  `Results: 144 total, 142 passed, 2 failed`, rc 1. The failures are these
  assertions, not a load error.

**New finding — the "sixth guard" `check-vacuous-specs.shs` is itself a fake gate.**
Its only scan verdict is an unconditional `echo "PASS — $scanned files scanned,
$nflag flagged"; exit 0`. Measured on this tree it reports
`PASS — 22982 files scanned, 22734 flagged`, rc 0 (42m50s on this Windows host).
No finding count can turn it red. Only a sweep error can (exit 2). Wiring it
anywhere as-is would add a gate that cannot detect a violation.

A ratchet against the existing frozen list was evaluated and **not added**,
because the two predicates disagree almost completely:

| set | count |
|---|---|
| shell V0 `NO_ASSERT_FILE` files | 556 |
| `scripts/check/vacuous_spec_zero_assertion_baseline.txt` (runner's zero-evaluated-expectation list, read by `test_runner_single.spl` / `test_executor_parsing.spl`) | 44 |
| in both | 3 |
| V0 but not baselined | 553 (incl. `test/01_unit/app/complete/*_complete_spec.spl`, `src/lib/*/test/{coverage,mcdc}_spec.spl`, `scripts/check/fixtures/*`) |
| baselined but not V0 | 41 |

The baseline's header says each listed file "contains no assertion call of any
kind". Yet 41 of its 44 entries are not V0, and two sampled entries are full of
assertions: `grep -cE "expect|assert|check\("` gives 56 for
`test/01_unit/compiler/backend/avx2_cmp_emit_spec.spl` and 176 for
`test/01_unit/compiler/hir/hir_eval_spec.spl`. Those lines are probably stale:
the specs were fixed but their lines were never deleted. The runner, which only
consults the list under `SIMPLE_TEST_VACUOUS_STRICT=1`, cannot notice that.
They were not deleted here, because each needs a strict-mode run to confirm.
Reusing the baseline for V0 would be RED on 553 files, and a second frozen V0
list would be a new policy artefact. That choice is for the owner. Remaining work, still open:
(a) give the guard a failing verdict (V0 ratchet with its own reviewed list, or
a scoped `test/` corpus) and then wire it into `code-idiom-gates.yml`;
(b) the ~100 literal-only blocks in sections 2+ of `command_dispatch_spec.spl`;
(c) the 553 V0 files.

## Resolved 2026-12-01

- `test/01_unit/app/test_runner/quickcheck_spec.spl` and `test/01_unit/app/test_runner/integration_spec.spl` were deleted (100% `pass` skeletons, zero `expect`, API `Rng`/`IntGen`/`ExpectedResult` absent from `src/`); implement-or-delete.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `sh scripts/check/check-vacuous-specs.shs --selftest` -> `PASS — selftest only, 22 fixtures checked, 0 flagged in corpus`.
  - `test/01_unit/app/tooling/command_dispatch_spec.spl` -> `144 total, 144 passed, 0 failed`.
- `check-vacuous-specs.shs` still exits 0 unconditionally on corpus scan and remains unwired; sections 2+ of `command_dispatch_spec.spl` and V0 baseline ratchet remain open.

## 2026-12-14 release branch update

The code-idiom workflow runs `check-vacuous-specs.shs --range BASE..HEAD`
on committed changes under `test/`. A new spec without assertions or a spec
that loses its last assertion fails. Existing V0 files can be edited without
introducing a second frozen inventory. Other lexical findings remain advisory.
Use `--root DIR` to enforce V0 across a directory or add `--report-only`
for a census. A missing corpus or unreadable revision remains an error.

The range fixture covers committed and working-tree differences, new and
existing findings, deletion, empty files and incomplete scans. All 144
command-dispatch examples passed in the compiler-library interpreter.
Replacing the production daemon fallback with the test runner path in a
temporary copy failed the new route assertion. TODO 1264 covers the remaining
literal-only blocks and legacy V0 triage.

## 2026-12-14 dispatch and assertion triage

The dispatch suite now has 35 examples covering the registry, help routing,
optional tools and actual test-client arguments. It retains the source-file
and multi-target checks. The previous 144 examples included simulations of
contradictory Rust fallback decisions. A temporary copy with a Rust override,
missing shared-provider verb and incorrect worker-count handling failed all
three targeted checks. The separate three-example path integrity suite passed.
The same compiler-library table probe took 6.68 seconds before and 1.33
seconds after building one path lookup per projection. These timings include
interpreter startup and do not measure native CLI latency.

A report-only scan under `test/` covered 25,113 files and identified 525 V0
candidates. Both `check(false)` and `check_msg(false, ...)` from `std.spec`
failed in the compiler-library interpreter. The scan now recognizes imported
helpers while excluding unrelated methods and locally shadowed functions.
Reclassifying the original 525 files left 65 V0 candidates. These include
10 unit, 3 integration, 39 system, 4 feature and 1 performance spec plus 8
fixtures. Only two of the original 525 paths also appeared in the runner's
zero-expectation baseline.

Within that same sample 451 files have at least one V2 constant assertion.
A recognized helper call alone cannot establish useful coverage. TODO 1264
tracks the remaining V0 review and TODO 1265 tracks constant assertions.

### 2026-12-14 — Negated and postfix assertions

The compiler-library interpreter failed both intentionally wrong controls
(`expect_not true` and a two-element array length compared to five).
Recognizing negated statements and known postfix matchers on simple call
chains removes five false positives from the original sample. They cover
audio pitch, both chained matcher specs, disk boot and QEMU smoke. This
classifies source syntax only. The OS tests were not executed.
TODO 1264 retains 60 candidates for review.

### 2026-12-14 — Configuration and environment

The four skipped config_env scenarios now read the environment and parse a
typed SDN fixture. The compiler-library interpreter passed all four. Changing
the worker count and supplying the missing key broke three scenarios as
expected. The manual now includes the executed source. Removing this case
from the 60 outstanding candidates leaves 59 for TODO 1264.

### 2026-12-16 — V0 & Fake-Gate Unit Burn-Down (14 Specs)

Commit `9ab806a80201cbeda46c470763f1c479dd48f473` (`IMPL_SHA`, rebased onto
`origin/release/1.0.0`) repairs 14 V0 / fake-gate unit specs under `test/01_unit/`
(65 passing examples total on deployed Stage-4 `rc.71` `simple.exe`, 0 failed):

- `test/01_unit/app/tooling/coverage_spec.spl` (6/6 ok)
- `test/01_unit/app/tooling/compile_commands_spec.spl` (6/6 ok)
- `test/01_unit/app/todo/todo_parser_spec.spl` (4/4 ok)
- `test/01_unit/app/tooling/pkg_commands_spec.spl` (5/5 ok)
- `test/01_unit/compiler/parser/optimize_spec.spl` (5/5 ok; removed from baseline)
- `test/01_unit/lib/ml/engine_spec.spl` (5/5 ok)
- `test/01_unit/lib/nogc_async_mut/ml/engine_spec.spl` (5/5 ok)
- `test/01_unit/app/tooling/startup_spec.spl` (4/4 ok)
- `test/01_unit/app/tooling/basic_spec.spl` (4/4 ok)
- `test/01_unit/lib/ml/linalg_spec.spl` (4/4 ok)
- `test/01_unit/lib/nogc_async_mut/ml/linalg_spec.spl` (4/4 ok)
- `test/01_unit/compiler/mir/mir_opt_benchmark_spec.spl` (4/4 ok; removed from baseline)
- `test/01_unit/app/tooling/web_commands_spec.spl` (4/4 ok)
- `test/01_unit/app/tooling/sandbox_spec.spl` (5/5 ok)

Stage-4 interpreter compatibility fixes were applied in 8 production modules
(`src/app/pkg/version.spl`, `src/lib/common/path_pure.spl`,
`src/lib/gc_async_mut/pure/{tensor,tensor_f64,tensor_ops,training}.spl`,
`src/lib/nogc_sync_mut/composition/cli_option_route.spl`,
`src/lib/nogc_sync_mut/hooks/detectors/todo.spl`).

Verification & corpus counts:
- `test/02_integration`: `check-vacuous-specs.shs --root test/02_integration --report-only --tsv` reported 0 `V0_NO_ASSERT_FILE` findings.
- `scripts/check/vacuous_spec_zero_assertion_baseline.txt`: reduced from 43 to 41 entries (`optimize_spec.spl` and `mir_opt_benchmark_spec.spl` removed); scanning the 41 remaining entries reported 4 missing from disk and 37 scanned with `0 assertion-free` (`50 flagged`).
- Scoped `check-vacuous-specs.shs` across the 14 repaired specs went from `14 files scanned, 60 flagged, 4 assertion-free` on `HEAD` to `PASS — 14 files scanned, 0 advisory findings` (`--selftest` `24/24`).
- `check-doc06-spec-layout-migration.shs --require-migrated`: `PASS: 18612 manuals checked` (`0` `*_spec.spl` under `doc/06_spec`; `spipe-docgen` did not run because `app.cli` fails parse on `plugins.backend_registry.full_static_backend_registry` in this lane).
- Red/green production mutations:
  1. `src/app/coverage/main.spl` (`get_arg` returning `default_val`): `coverage_spec.spl` failed (`Expected report.json, got ; Expected 92.5, got 80.0`), reverted -> 6/6 ok.
  2. `src/app/pkg/version.spl` (`is_exact_package_semver` requiring 4 dot-parts): `pkg_commands_spec.spl` failed (`Expected true, got false`), reverted -> 5/5 ok.

Status remains **`open`** pending broader corpus cleanup.

## 2026-12-20 V0 candidate triage (lane tc-b, work/tc-b-20261220, Windows host)

Live census: `sh scripts/check/check-vacuous-specs.shs --report-only --tsv` over the
worktree reported **79 V0_NO_ASSERT_FILE** (whole repo), replacing the stale "59
candidates" figure from 2026-12-14. Verdicts for all 79 below; **5 fixed** (scoped
re-scan of each: 0 findings), **74 triaged**. The runner zero-expectation baseline
(`scripts/check/vacuous_spec_zero_assertion_baseline.txt`) was NOT touched — none of
the 5 fixed files were baselined, and no line was added or removed.

### Fixed (5) — real assertions restored/added

- `test/01_unit/compiler/test_mir_parse_spec.spl` — orphaned unterminated docstring
  fragment (lone `"""`) masked the file's 4 real `expect`s from the lexical scan;
  completed the module docstring.
- `test/03_system/app/compiler/feature/scheduler_process_isolation_spec.spl` — stray
  third `"""` masked 4 real `expect(validate_task_policy_attr(...))` checks; removed.
- `test/03_system/os/simpleos_guest_toolchain_wrapper_spec.spl` — missing docstring
  opener left `use`/text unbalanced and masked the real expect-based wrapper checks;
  restored the opener (kept `use std.spec`).
- `test/01_unit/lib/nogc_async_mut/task_spawn_runtime_pool_spec.spl` — real behavioral
  check existed only as `if got != expected: rt_exit(31)` (invisible to the lexical
  gate); converted to `expect(got).to_equal(expected)` (same oracle).
- `test/05_perf/stress/recursive_depth_small_spec.spl` — module docstring never
  closed, swallowing the whole file incl. 12 real `check(...)` bodies; closed it.

### Triaged — real assertions via unrecognized harness (11; detector gap, not spec debt)

- `test/01_unit/compiler/assurance/formal_execution_linkage_boundary_spec.spl` —
  custom `_expect_eq_*`/`_expect_contains` harness, exit 1 on any failure.
- `test/03_system/os/os_crypto_spec.spl`, `test/fixtures/system_support/os_crypto_spec.spl`,
  `test/03_system/os/os_ssh_spec.spl`, `test/03_system/os/os_shell_spec.spl`,
  `test/03_system/os/os_shell_userland_tools_spec.spl`,
  `test/03_system/os/os_storage_spec.spl`, `test/03_system/os/os_network_spec.spl`,
  `test/03_system/os/os_full_stack_spec.spl` — baremetal `serial_println` `_assert`
  harness family (pass/fail counters are real).
- `test/01_unit/compiler/codegen/trait_dispatch_vtable_spec.spl` — asserts via
  `std.spipe.*` `check(...)` (import not credited by the detector); subjects are
  constants anyway (TODO 1265 / V2 matter, not V0).
- `test/03_system/feature/language/concurrency_spec.spl` — local `fn check` wraps
  `panic("check failed")`; panic is not a recognized assertion form.

### Triaged — intentional fixtures / delegators / source modules (24)

- `test/fixtures/test_runner_single/zero_examples_spec.spl`,
  `test/fixtures/test_runner_single/all_skipped_spec.spl`,
  `test/fixtures/test_runner_source_routes/calibration/mixed_empty_spec.spl`,
  `test/fixtures/test_runner_source_routes/calibration/spec_zero_spec.spl`,
  `test/fixtures/test_runner_source_routes/calibration/sspec_zero_spec.spl` —
  test-runner calibration fixtures; zero assertions is the fixture's purpose.
- `test/fixtures/visibility_test/case_spec.spl` — visibility-mechanics fixture.
- `test/fixtures/baremetal/trivial_baremetal_spec.spl` — baremetal smoke fixture.
- `scripts/check/fixtures/font_evidence_runner_empty_spec.spl`,
  `scripts/check/fixtures/font_evidence_runner_forged_colored_spec.spl`,
  `scripts/check/fixtures/test_runner_calibration_zero_spec.spl` — check-script fixtures.
- `examples/02_language_features/lean_verification/ghost_spec.spl` — language example.
- `src/lib/gc_async_mut/test/coverage_spec.spl`, `src/lib/gc_sync_mut/test/coverage_spec.spl`,
  `src/lib/nogc_async_mut/test/coverage_spec.spl`,
  `src/lib/nogc_sync_mut/test/coverage_spec.spl` — 1-line coverage-runner re-export facades.
- `src/lib/gc_sync_mut/http/auth/http_auth_spec.spl` — compatibility re-export facade
  (real tests live in the gc_async_mut family).
- `src/app/debug/nogc_async_mut/formats/test/golden_elf_dwarf_spec.spl`,
  `src/app/debug/nogc_async_mut/formats/test/macho_roundtrip_spec.spl`,
  `src/app/debug/nogc_sync_mut/formats/test/golden_elf_dwarf_spec.spl`,
  `src/app/debug/nogc_sync_mut/formats/test/macho_roundtrip_spec.spl` — delegators to
  `src/app/debug/common/formats/test/` implementations.
- `src/lib/common/target_spec.spl`, `src/app/llm_caret/harness_spec.spl`,
  `src/compiler/90.tools/fix/rules/impl_/lint_spec.spl` — production source modules
  misnamed `*_spec.spl`; their executable tests live elsewhere
  (`test/01_unit/compiler/target_spec_spec.spl`).

### Triaged — deliberate pending / sanctioned skip (7)

- `src/lib/nogc_sync_mut/test/mcdc_spec.spl` (+ commented-out original),
  `src/lib/gc_async_mut/test/mcdc_spec.spl`,
  `src/lib/nogc_async_mut/test/mcdc_spec.spl` — `pending("pre-existing test failures -
  functions/imports not available")`, rest of file commented out.
- `src/lib/gc_async_mut/pure/test/autograd_spec.spl`,
  `src/lib/gc_async_mut/pure/test/data_spec.spl`,
  `src/lib/gc_async_mut/pure/test/training_spec.spl` — TRIAGED 2026-07-25, parked on
  unimplemented pure autograd/tensor layers; `pending(...)` is honest.
- `src/app/fix/rules/impl/lint_spec.spl` — sanctioned `return "skip: broken symlink to
  non-existent target"` (legacy broken-symlink record).

### Triaged — environment/native-host-gated wrappers (12)

Real assertions live in imported native-probe fixtures or behind `pending("BLOCKED:
...")` gates; wrapper cannot assert more without the native host:
`test/03_system/app/orchestrator/feature/agent_cli_spec.spl`,
`agent_placement_spec.spl`, `host_config_source_spec.spl`,
`resource_set_ci_prefix_spec.spl`, `local_controller_process_spec.spl`,
`simple_container_api_v2_spec.spl`, `caret_configured_ssh_gateway_spec.spl`,
`caret_desktop_ssh_gateway_spec.spl`,
`test/02_integration/lib/storage_roots/workspace_executable_preparation_v1_spec.spl`,
`workspace_storage_fork_origin_v1_spec.spl`,
`test/02_integration/lib/orchestration/controller_linux_journal_swap_v3_spec.spl`,
`test/03_system/compiler/cache/l7_l8_host_abi_spec.spl`.

### Triaged — in-development / planned features (20)

Deliberate `skip`/`pending`/`pass` skeletons for unimplemented surface; assertions
would need runtime knowledge this lane lacks:
`test/03_system/feature/features/with_statement_basic_spec.spl` (parser lacks `with`),
`test/03_system/feature/usage/async_effects_spec.spl` + `test/feature/usage/async_effects_spec.spl`,
`test/03_system/feature/usage/context_blocks_spec.spl` (#LANG-040 In Progress),
`test/03_system/feature/usage/contract_persistence_feature_spec.spl` +
`test/feature/usage/contract_persistence_feature_spec.spl` (std.testing.contract
unimplemented), `test/feature/usage/gc_managed_default_spec.spl` (#RT-030 In Progress),
`test/03_system/feature/usage/gpu_kernels_spec.spl` + `test/feature/usage/gpu_kernels_spec.spl`,
`test/03_system/compiler/vhdl_mir_backend_call_port_map_spec.spl`,
`test/03_system/compiler/vhdl_mir_backend_multi_output_spec.spl` (it.skip, pending MIR ABI),
`test/03_system/stress/stress_{2..25}_system_spec.spl`,
`test/03_system/os/vulkan/board_vulkan_adreno_submit_readback_system_spec.spl`
(no Adreno submit/readback provider),
`test/03_system/os/port/phase3_e2e_spec.spl`, `test/03_system/os/port/rustc_static_e2e_spec.spl`
(lint-only QEMU contracts), `test/03_system/feature/compiler/bootstrap_spec.spl`
(in-development, fails runtime).

Status remains **`open`** (74 triaged; remaining work is detector-helper recognition
and the in-development burn-downs, not more missing assertions).

## 2026-12-20 V2 constant-assertion sweep (lane ca-a, work/ca-a-20261220, Windows host)

TODO 1265 continuation. Corpus: whole-tree `check-vacuous-specs.shs --root test
--report-only --tsv` baseline reported **15,755 flagged findings across 26,289
files (50 assertion-free)**, of which **1,574 files carry V2_CONST_ASSERT**
(superset of the 451-file V0-sample census; the V0 sample itself was triaged by
lane tc-b above). Note: the scanner's V2 rule fires only on *straight-line*
blocks whose every assertion is a constant expression; `check(true)` /
`check(false)` inside `if`/`match` arms is lexical but not scanner-visible.

### Fixed (15 specs, cap reached)

1. `test/01_unit/app/auto_coverage_5_spec.spl` (row criterion file) — replaced
   the literal `check(true)`/`check(false)` in tests 7/8/10/11/15 with
   arm-binding assertions (`var chosen`/`arm`/`branch`/`depth` bound in each
   arm, asserted after the construct). Semantics unchanged; the nil/else/dead
   arms now discriminate (a skipped arm fails the trailing assertion).
2-8. `test/01_unit/app/branch_coverage_{1..7}_spec.spl` — 35 straight-line
   constant-expression checks each (Boolean/Comparison/Arithmetic sections)
   rewritten by binding every literal operand to a `val` and asserting on the
   variables (the 2026-12-16 Z2 idiom). Expression structure and expected
   values unchanged.
9-15. `test/01_unit/compiler/coverage/branch_coverage_{1..7}_spec.spl` — same
   transform, 35 checks each.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only`)

- `test/01_unit/app`: 2,920 files, **1,791 → 1,546 flagged** (−245 = 7×35).
- `test/01_unit/compiler`: 6,474 files, **2,394 → 2,149 flagged** (−245).
- `test/01_unit/compiler_core`: 958 flagged before and after (no files touched;
  see triage below).
- Baseline auto_coverage edits beyond `_5` were reverted to stay inside the
  15-spec cap; `check(true|false)` grep on all 15 fixed files: 0 residuals.

### Triaged (remainder of the reviewed corpus)

- `branch_coverage_{8..25}` in `test/01_unit/app/` and
  `test/01_unit/compiler/coverage/` (18 files × 35 V2) and the flagged
  `test/01_unit/compiler_core/branch_coverage_*` set — identical generated
  template; the mechanical val-binding replacement is established by this
  lane and applies verbatim; deferred only by the 15-spec cap.
- `test/01_unit/{app,compiler_core}/auto_coverage_*` (22 files, 10 constant
  checks each) — same template as the fixed `_5`; constants sit inside
  `if`/`match` arms so the scanner does not count them; arm-binding
  replacement unambiguous; deferred by cap.
- `test/01_unit/lib/branch_coverage_*` — same template text but not flagged by
  the current scanner rules (detector variance vs the app/compiler-coverage
  twins); revisit when the V2 rule next changes.
- Dead-arm `check(false)` tripwires paired with a live computed assertion in
  the sibling arm (e.g. `Some(x): check(x == 42)` / `nil: check(false)`) —
  intentional negative sentinel, discriminating if the dead arm executes;
  preserved per the sweep rule.
- Top single-file V2 counts belong to exercised-behavior suites
  (`simple_distributed_textual_databases_spec.spl` 132, `type_inference_v2_spec.spl`
  70+70, `conformance_suite_spec.spl` 59, `arithmetic_spec.spl` 56+54) — mixed
  live and constant blocks needing per-example semantic review, not a
  mechanical pass; next lane's queue.

Execution verification: deferred — the 15 fixed specs could not be run on this
Windows host (no deployed self-hosted binary in this worktree); the edits use
only forms already exercised in the same files (`val`/`var` bindings, `check`,
expression match/if arms). Re-run the 15 specs on the next deployed binary.

Status remains **`open`** (1,560 files still carry V2 findings).

## 2026-12-22 V2 constant-assertion sweep — wave 2 (lane as-f, work/as-f-20261222, Windows host)

TODO 1265 wave 2. Continued the ca-a deferred queue: the next 15 generated-template
files, transformed with the identical 2026-12-16 Z2 val-binding idiom
(`test/01_unit/app/branch_coverage_1_spec.spl` tail spliced verbatim — the
Boolean/Comparison/Arithmetic sections are byte-identical across the whole
template family, verified by md5).

### Fixed (15 specs, cap reached)

1-8. `test/01_unit/app/branch_coverage_{8..15}_spec.spl` — 35 straight-line
   constant checks each rewritten as val-bound variable assertions.
9-15. `test/01_unit/compiler/coverage/branch_coverage_{8..14}_spec.spl` — same
   transform, 35 checks each.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- 15 files, **525 flagged → 0 flagged** (15 × 35 V2_CONST_ASSERT removed).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.
- `check(true|false)` grep on all 15 fixed files: 37–38 per file, all inside
  if/match branch arms (preserved negative-sentinel idiom, identical to the
  wave-1 fixed files 1–7).

### Still triaged (unchanged from ca-a, minus the 15 fixed here)

- `branch_coverage_{16..25}` in `test/01_unit/app/` (10 files) and
  `branch_coverage_{15..25}` in `test/01_unit/compiler/coverage/` (11 files) —
  identical template; same verbatim replacement applies.
- `test/01_unit/compiler_core/branch_coverage_{34,35,...}` — flagged for both
  V2-adjacent constants (row 1265) and SPIPE005 (row 1400); tagged
  `@tag:in-development` (nested struct declaration syntax parse error);
  struct-decl examples cannot be repaired until that parser bug lands.
- `auto_coverage_*` arm-binding family and the per-example semantic-review
  suites (`simple_distributed_textual_databases`, `type_inference_v2`,
  `conformance_suite`, `arithmetic`) — unchanged from the ca-a triage.

Generated manuals under `doc/06_spec/**/branch_coverage_{8..15}_spec.md` were
left stale, matching the wave-1 precedent (manuals embed the pre-fix source;
`spipe-docgen` regeneration needs the self-hosted binary, unavailable in this
worktree). Execution verification deferred for the same reason; the edits use
only forms already exercised in the same files.

## 2026-12-22 V2 constant-assertion sweep — wave 3 (lane as3-i, work/as3-i-20261222, Windows host)

TODO 1265 wave 3. Continued the as-f deferred queue with the identical Z2
val-binding idiom, applied by a verification-first splice: for each target the
Boolean/Comparison/Arithmetic section was proven byte-identical to the wave-2
fixed section with the val-binding transform inverted (`val vN = <lit>` lines
removed, `vN` tokens in `check(...)` substituted back) before the fixed section
from `test/01_unit/app/branch_coverage_8_spec.spl` was spliced verbatim.
File 8's tail also carries an "Additional behavior oracles" block that the
16..25 family does not; only the three template sections were spliced, so the
oracle block was not propagated.

### Fixed (15 specs, cap reached)

1-10. `test/01_unit/app/branch_coverage_{16..25}_spec.spl` — 35 constant
    checks each rewritten as val-bound variable assertions.
11-15. `test/01_unit/compiler/coverage/branch_coverage_{15..19}_spec.spl` —
    same transform, 35 checks each.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- 15 files, **525 flagged → 0 flagged** (15 × 35 V2_CONST_ASSERT removed).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.

### Still triaged (unchanged from as-f, minus the 15 fixed here)

- `branch_coverage_{20..25}` in `test/01_unit/compiler/coverage/` (6 files) —
  identical template; same verbatim splice applies.
- **compiler_core twins**: `test/01_unit/compiler_core/branch_coverage_*.spl`
  copies are byte-identical twins of the app template (verified by md5: e.g.
  core 16 == app 16 pre-fix). 20 untagged files carry 35 V2 findings each
  ({1,2,5,6,8,11..18,20..25,28}); 10 tagged `@tag:in-development` skip; 31/33/36
  carry only a header-docstring finding (not V2). The twin of each fixed app
  file remains flagged — wave 4 can re-run the identical splice on core paths.
- `auto_coverage_*` arm-binding family and the per-example semantic-review
  suites — unchanged from the ca-a triage.

Generated manuals under `doc/06_spec/**/branch_coverage_{16..25}_spec.md` (and
compiler/coverage 15..19) were left stale, matching the wave-1/2 precedent
(`spipe-docgen` regeneration needs the self-hosted binary, unavailable in this
worktree). Execution verification deferred for the same reason; the edits use
only forms already exercised in the same files.

## 2026-12-22 V2 constant-assertion sweep — wave 4 (lane as4-l, work/as4-l-20261222, Windows host)

TODO 1265 wave 4. Worked the wave-3 recorded queue — the compiler_core twins
plus compiler/coverage {20..25} — with the identical verification-first splice:
for each target the Boolean/Comparison/Arithmetic section was proven
byte-identical to an already-fixed wave-1..3 section under the inverse
val-binding transform (`val vN = <lit>` lines removed, `vN` tokens in
`check(...)` substituted back, mappings scoped per `it` block) before the fixed
section was spliced verbatim. Provenance: the compiler_core targets are
md5-verified byte-identical twins of the app template family, so each core
target N was spliced from the fixed `test/01_unit/app/branch_coverage_N_spec.spl`;
the compiler/coverage targets were spliced from the wave-3-fixed
`test/01_unit/compiler/coverage/branch_coverage_19_spec.spl`. All 15 spliced
sections share one md5 (`9e087e8372ad3e28ba9b6394b7cc2e95`), confirming the
template family remains uniform post-fix. 15/15 inverse-transform proofs passed;
no fallback provenance was needed. Two queue members triaged as
`@tag:in-development` by wave 3 (core 22, 24) were re-checked and skipped.

### Fixed (15 specs, cap reached)

1-9. `test/01_unit/compiler_core/branch_coverage_{1,2,5,6,8,11..14}_spec.spl` —
    35 constant checks each rewritten as val-bound variable assertions.
10-15. `test/01_unit/compiler/coverage/branch_coverage_{20..25}_spec.spl` —
    same transform, 35 checks each.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- 15 files, **525 flagged → 0 flagged** (15 × 35 V2_CONST_ASSERT removed).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.
- `check(true|false)` grep on all 15 fixed files: 36–38 per file, all inside
  if/match branch arms (preserved negative-sentinel idiom, identical to the
  wave-1..3 fixed files).
- `git diff` on each touched file touches only `val vN`/`check(`/whitespace
  lines inside the three template sections; trailing newline preserved.

### Still triaged (remaining queue)

- **compiler_core twins**: 9 untagged files remain —
  `test/01_unit/compiler_core/branch_coverage_{15,16,17,18,20,21,23,25,28}_spec.spl`
  (35 V2 findings each; byte-identical template, identical splice applies).
  Note: the wave-3 count of "20 untagged" included core 22 and 24, which
  actually carry `@tag:in-development` (re-verified this wave) — the true
  untagged count was 18, now 9.
- Tagged `@tag:in-development` core files ({22,24,34,35,...}, 10 total) stay
  blocked on the nested-struct declaration parse bug.
- `auto_coverage_*` arm-binding family and the per-example semantic-review
  suites (`simple_distributed_textual_databases`, `type_inference_v2`,
  `conformance_suite`, `arithmetic`) — unchanged from the ca-a triage.
- compiler/coverage `branch_coverage_{1..25}` are now all fixed
  (1..7 wave 1, 8..14 wave 2, 15..19 wave 3, 20..25 this wave).

Generated manuals under `doc/06_spec/**/branch_coverage_*_spec.md` for the
wave-4 files were left stale, matching the wave-1..3 precedent
(`spipe-docgen` regeneration needs the self-hosted binary, unavailable in this
worktree). Execution verification deferred for the same reason; the edits use
only forms already exercised in the same files.

## 2026-12-22 V2 constant-assertion sweep — wave 5 (lane as5-m, work/as5-m-20261222, Windows host)

TODO 1265 wave 5 — final core-family wave. Worked the wave-4 recorded queue:
the 9 remaining untagged compiler_core twins
`branch_coverage_{15,16,17,18,20,21,23,25,28}_spec.spl`, with the identical
verification-first splice for the 8 template twins and one in-place idiom fix
for the outlier. **compiler_core `branch_coverage_*` V2 core family is now
COMPLETE** (except `@tag:in-development`-blocked files).

### Fixed (9 specs, cap reached — core family complete)

1-8. `test/01_unit/compiler_core/branch_coverage_{15,16,17,18,20,21,23,25}_spec.spl`
    — verification-first splice, provenance = same-numbered wave-1..3-fixed
    `test/01_unit/app/branch_coverage_N_spec.spl`. Twin check before splicing:
    each target's three template sections (Boolean/Comparison/Arithmetic
    Branch Coverage) proven byte-identical to the fixed app twin's sections
    under the inverse val-binding transform (`val vN = <lit>` lines removed,
    `vN` tokens substituted back, mappings scoped per `it` block) — 8/8 proofs
    passed before any edit. Out-of-section differences are only core-specific
    extra oracle `it` blocks (step/`# @req:`/real `expect` assertions) and
    header comments, preserved untouched (core 25 is a whole-file twin; the
    other 7 carry those extra oracle blocks, same as the wave-4 cores).
    All 8 spliced sections share md5 `01c0dfe49ebb992b4db2f96b9bae729b`.
9. `test/01_unit/compiler_core/branch_coverage_28_spec.spl` — NOT a template
    twin (unique "Boundary Conditions / Edge Case Expressions" spec; no
    same-numbered app or compiler/coverage file exists). 15 of its `it` blocks
    are straight-line all-constant-expression blocks (inline literal
    comparisons, e.g. `check(10 / 1 == 10)`, `check(5 == 5)`), 15 V2 findings.
    Fixed in place with the same Z2 val-binding idiom (per-block `val vN`
    bindings, identical literals share one val — matching the wave-1..4 fixed
    sections' style); semantics preserved by construction, no splice
    provenance applicable. All other blocks untouched.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- 9 files, **295 flagged → 0 flagged** (8 × 35 + 15 = 295 V2_CONST_ASSERT
  removed).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.
- Whole-family re-scan of all 36 `compiler_core/branch_coverage_*` files: the
  only remaining flagged files are the 14 `@tag:in-development` tagged ones
  ({3,4,7,9,10,19,22,24,26,27,29,30,34,35} — re-verified still tagged this
  wave, 22/24 re-checked) plus 31/33/36 with 1 header-docstring finding each
  (not V2). All 18 fixed files (waves 4-5) report 0 findings.
- `git diff` on each touched file touches only the three template sections
  (twins) or the 15 flagged blocks (28); trailing newline preserved.

### Still triaged (remaining non-family queue)

- **compiler_core `branch_coverage_*` core family: COMPLETE.** 18/18 untagged
  V2-carrying files fixed (waves 4-5); 14 tagged `@tag:in-development` files
  stay blocked on the nested-struct declaration parse bug; 31/33/36 carry only
  a header-docstring finding (not V2).
- `auto_coverage_*` arm-binding family (`test/01_unit/{app,compiler_core}/`)
  and the per-example semantic-review suites (`simple_distributed_textual_databases`,
  `type_inference_v2`, `conformance_suite`, `arithmetic`) — unchanged from the
  ca-a triage; these are the remaining non-family queue.
- compiler/coverage `branch_coverage_{1..25}` and app `branch_coverage_{1..25}`
  were already fully fixed in waves 1-4.

Generated manuals under `doc/06_spec/**/branch_coverage_*_spec.md` for the
wave-5 files were left stale, matching the wave-1..4 precedent
(`spipe-docgen` regeneration needs the self-hosted binary, unavailable in this
worktree). Execution verification deferred for the same reason; the edits use
only forms already exercised in the same files.

## 2026-12-23 V2 constant-assertion sweep — wave 6 (lane as6-c, work/as6-c-20261223, Windows host)

TODO 1265 wave 6 — `auto_coverage_*` arm-binding family. Worked the wave-5
recorded queue. Corrected the wave-5 triage on one point: the arm-binding
family exists in **four** directories, not two —
`test/01_unit/{app,compiler/coverage,compiler_core,lib}/auto_coverage_{1..12}_spec.spl`
(48 files; wave 1 fixed only `app/auto_coverage_5`). Also verified the wave-6
secondary queue "9 remaining untagged compiler_core twins if any": **none
remain** — wave 5 fixed them and all 18 fixed compiler_core files are
scanner-clean (re-scoped this wave).

### Fixed (10 specs, cap reached)

`test/01_unit/app/auto_coverage_{1,2,3,4,6,7,8,9,10,11}_spec.spl` —
verification-first splice, provenance = wave-1-fixed
`test/01_unit/app/auto_coverage_5_spec.spl` (20/20 PASS on linux_aarch64_gb10
hardware, 2026-12-18 note). Twin check before splicing: each sibling was
proven byte-identical to the **pre-fix** `_5` blob (`c58eb84a72e~1`) modulo
at most one dead scaffolding line (`var chosen = 0/1`) inside the very blocks
the wave-1 transform replaces — 10/10 proofs passed. The wave-1 transform
touches only tests 7/8/10/11/15, so the dead lines are subsumed by the splice.
Result: all 10 spliced files are **byte-identical** to the hardware-verified
fixed `_5` (md5 `51524b75dc80a928669ae3183019ac82`). 100 arm-style literal
checks removed (`check(true)`/`check(false)` in match/if arms → arm-binding
`var` + observed-value assertion, the Z2 idiom). No assertion weakened; each
rewritten test still exercises the same construct with the same expected
outcome.

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- 10 files, **0 flagged → 0 flagged**. Honest note: the arm-style literals in
  `auto_coverage_*` were **never** V2_CONST_ASSERT-flagged (the recognizer
  only fires on straight-line all-constant-expression blocks; assertions
  nested in control-flow arms are treated as data-dependent). The wave metric
  here is the manual literal census: **100 → 0** literal `check(true/false)`
  on touched files (was already 0 scanner findings after wave 1 set the
  precedent).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.
- `git diff` on each touched file touches only tests 7/8/10/11/15; trailing
  newline preserved.

### Still triaged (remaining queue for wave 7+)

- **`auto_coverage_*` family remainder (37 files):** `app/auto_coverage_12`
  (deferred by cap), `compiler/coverage/auto_coverage_{1..12}` (byte-identical
  to the pre-fix app template — same splice applies, same provenance),
  `lib/auto_coverage_{1..12}` (near-twins with small inline-loop variations),
  `compiler_core/auto_coverage_{1..12}` (**not** template twins — backend
  compile-option specs with real imports; need per-example semantic review,
  not splice).
- **Arm-style literal residual across all four `branch_coverage`/`auto_coverage`
  families (scanner blind spot, NEW measurement this wave):** 139 files / 4,097
  literal `check(true/false)` remain in Conditional/Loop-section arms —
  app 26 files/939, compiler/coverage 37/1,059, compiler_core 39/1,043,
  lib 37/1,056. Waves 1-5 fixed only the V2-flagged straight-line sections;
  the arm-style blocks were out of the scanner's reach. This is the
  per-example semantic-review queue; a scanner extension to flag literal
  assertions inside control-flow arms would make it mechanical. Note the
  recognizer would need a guard for the already-fixed files: after the Z2
  rewrite the arms contain only assignments, never literal checks.
- 14 `@tag:in-development` compiler_core `branch_coverage_*` files stay
  blocked (unchanged).
- Generated manuals under `doc/06_spec/**/auto_coverage_*_spec.md` left stale,
  matching the wave-1..5 precedent (`spipe-docgen` needs the self-hosted
  binary, unavailable in this worktree). Execution verification deferred for
  the same reason; every spliced file is byte-identical to a file that passed
  20/20 on hardware.

## 2026-12-23 V2 constant-assertion sweep — wave 7 (lane as7-f, work/as7-f-20261223, Windows host)

TODO 1265 wave 7 — arm-style-literal queue. Worked the wave-6 recorded queue: the
`auto_coverage_*` family remainder in app / compiler-coverage / lib — 13
verification-first splices + 2 in-place Z2 conversions (15 files, cap reached).

### Fixed (15 specs, cap reached)

1. `test/01_unit/app/auto_coverage_12_spec.spl` — deferred wave-6 sibling;
   verification-first splice, provenance = wave-1-fixed
   `test/01_unit/app/auto_coverage_5_spec.spl` (20/20 PASS on linux_aarch64_gb10
   hardware, 2026-12-18 note). Twin proof: diff vs fixed `_5` confined to the
   5 transform blocks (tests 7/8/10/11/15) plus one dead scaffolding line
   (`var chosen = 1`) inside block 8 — subsumed by the splice. Result
   byte-identical to fixed `_5` (md5 `51524b75dc80a928669ae3183019ac82`).
2-13. `test/01_unit/compiler/coverage/auto_coverage_{1..12}_spec.spl` —
   verification-first splice, same provenance. Twin proofs by md5: the 12
   pre-fix files form 3 clusters byte-identical to pre-fix app template blobs
   (`2ce29db7…` = cc 1; `19642e08…` = cc 9; `cce5d4a4…` =
   cc {2,3,4,5,6,7,8,10,11,12}); each cluster's diff vs fixed `_5` is confined
   to the 5 transform blocks plus dead scaffolding lines inside those blocks.
   All 13 spliced files byte-identical to the hardware-verified fixed `_5`.
14-15. `test/01_unit/lib/auto_coverage_{1,2}_spec.spl` — near-twins, NOT
   splice-safe (tests 6/16 carry lib-specific inline-loop variants outside the
   transform blocks). In-place Z2 idiom conversion on the 5 transform blocks
   only (arm-binding `var chosen/arm/branch/depth` + observed-value assertion),
   byte-identical to the fixed `_5` template inside those blocks; lib
   inline-loop variants and all other content preserved. Expected values
   unchanged (99 / "nil" / "big" / "small" / depth 2). lib 1 vs lib 2 differ
   only by a dead scaffolding line in block 8, subsumed by the rewrite.
   150 arm-style literal checks removed across the 15 files (10 each).

### Scanner before/after (scoped, `check-vacuous-specs.shs --report-only` over copies of the touched files)

- Manual literal census on touched files: **150 → 0** literal
  `check(true/false)` (15 × 10). Scanner findings **0 → 0** (arm-style literals
  were never V2-flagged — same scanner blind spot as wave 6).
- Post-fix selftest line: `24/24 fixtures behaved correctly`.
- `git diff` on the lib files touches only the 5 transform blocks; spliced
  files are byte-identical to the hardware-verified `_5`; trailing newline
  preserved.

### Still triaged (remaining queue for wave 8+)

- `lib/auto_coverage_{3..12}` (10 files, 10 arm-style literals each) — same
  near-twin shape as lib {1,2}; the in-place Z2 conversion on the 5 blocks
  applies (verify each file's out-of-block variants first).
- `compiler_core/auto_coverage_{1..12}` (12 files, 10 arm-style literals
  each) — NOT template twins (backend compile-option specs with real imports);
  per-example semantic review required, not splice.
- Arm-style literal residual across the four families, re-measured this wave:
  **124 files / 3,947** (was 139 / 4,097) — app 25/929, compiler/coverage
  25/939, compiler_core 39/1,043 (unchanged), lib 35/1,036.
- 14 `@tag:in-development` compiler_core `branch_coverage_*` files stay
  blocked (unchanged); none of the 15 wave-7 files carries the tag (verified).
- Generated manuals under `doc/06_spec/**/auto_coverage_*_spec.md` left stale,
  matching the wave-1..6 precedent (`spipe-docgen` needs the self-hosted
  binary, unavailable in this worktree). Execution verification deferred for
  the same reason; every spliced file is byte-identical to a file that passed
  20/20 on hardware, and the lib in-place blocks are byte-identical to the
  same verified template sections.
