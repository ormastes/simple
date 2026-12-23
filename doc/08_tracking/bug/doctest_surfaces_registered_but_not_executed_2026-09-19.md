# BUG: the markdown and comment doctest surfaces are wired but effectively execute nothing

- **id:** doctest_surfaces_registered_but_not_executed_2026-09-19
- **status:** fix-implemented-verification-pending (2026-12-23: `SIMPLE_SDOCTEST_SPL=1 simple test <file.spl>` now runs that file's comment doctests; still needed: a recorded choice for `path_runs` in config/sdoctest.sdn, now `exclude`, and a doctest run on a self-hosted full CLI; see `doc/08_tracking/evidence/vpclean_l5_2026-12-23.md`)
- **severity:** P2 — a whole declared test surface is inert; no wrong answers, but 1,632 markdown examples and 89 comment examples are unverified while appearing to be "part of the maintained test surface"
- **found:** 2026-09-19, while running the four test surfaces end to end

README.md states: *"Executable examples are part of the maintained test
surface."* Measured below, almost none of them are.

## Surface 1 — markdown doctests: in scope, not discovered

`config/sdoctest.sdn` puts these in scope, minus an ignore list
(`doc/11_archive`, `09_report`, `06_spec`, `05_design`, `01_research`,
`03_plan`, `10_metrics`, `08_tracking`):

| source | files with a `simple`/`spl` fence | fences |
|---|---|---|
| `README.md` | 1 | 13 |
| `doc/` (after ignores) | 267 | 1,512 |
| `examples/` | 25 | 88 |
| `.claude/skills/` | 6 | 19 |
| **total** | **299** | **1,632** |

The full test manifest registered **`sdoctest_count=1`**, and that single entry
is `test/01_unit/app/simple_lab/fixtures/hello_sdoctest.md` — a fixture which is
**not in the configured scope at all**.

### Mechanism

`discover_sdoctest_files` (`src/lib/nogc_sync_mut/test_runner/sdoctest/discovery.spl:16`)
short-circuits on a CLI path:

```
fn discover_sdoctest_files(config: SdoctestConfig, cli_path: text) -> [text]:
    # If CLI path override is given, use it directly
    if cli_path != "":
        ...
        return []
    # Walk all configured sources
```

So any invocation that names a path — `bin/simple test test/01_unit`, or any
scoped run — never walks `config.sources`. It finds only markdown that happens
to live under the named path, which is why a fixture under `test/01_unit` is the
one thing registered.

This is not a wrong answer, and arguably the override is intended. What is
defective is the *net effect*: the configured markdown corpus runs only when the
path argument happens to point at it, so a normal `bin/simple test <dir>` run
reports success while executing none of it.

### It is not vacuous — pointing at the corpus finds a real defect

```
bin/simple test README.md
  SDoctest Results: 19 total, 18 passed, 1 failed, 0 skipped, 0 errors
```

18 of those 19 blocks had never been executed by any scoped run. The single
failure is a genuine documentation/implementation mismatch, filed separately as
`readme_arrow_match_arm_syntax_does_not_parse_2026-09-19` — the README documents
`| Pattern -> expr` match arms as "preferred" and the parser rejects them.

That is the argument for fixing this: the first time the surface was actually
run, it caught something.

## Surface 2 — comment doctests: opt-in, and extract zero examples

Comment doctests are gated behind `SIMPLE_SDOCTEST_SPL=1`, with the reason
stated in `discovery.spl:24`:

> Source-comment doctests (.spl) are OPT-IN: SIMPLE_SDOCTEST_SPL=1.
> 138 bodies in owned source have never executed; enabling them tree-wide by
> default would turn a silent gap into a loud red.

Census of owned source (`src/**/*.spl`, comment-embedded `simple`/`spl`/
`sdoctest` fences): **89 fences across 36 files**.

With the flag **on**, files that demonstrably contain such fences still execute
nothing. This was first seen on two files and then settled exhaustively: **all
36** fence-carrying files were swept, one invocation each.

```
SWEPT=36 TOTAL_EXECUTED=0
no-verdict files: 0

distinct verdict shapes across all 36:
     36  executed=0 passed=0 failed=1
```

Not one file varied. Every file produced a verdict — none was skipped, timed
out, or returned nothing — so this is a **measured zero**, not an absence of
measurement. (That distinction is load-bearing: earlier in the same session a
missing result was briefly misread as a behavioural difference, so the sweep
records `NO-VERDICT` explicitly rather than letting a silent skip look like a
pass. There were none.)

So the opt-in flag is not the gate that matters: even opted in, the comment
extractor yields no examples for any owned file. The `reason=zero-examples`
verdict is at least honest — it reports `ERROR`, not a pass — but nothing
routinely runs it, so nobody sees it.

Sweep detail: `SIMPLE_SDOCTEST_SPL=1 bin/simple test <file>` over every path
matching `^\s*(#|///)\s*```(simple|spl|sdoctest)` under `src/`.

## What this is NOT

`check-doctest-registration-coverage.shs` reports `FAIL — 272358
unregistered-or-undecidable fence(s)`. That number is **not** 272k broken tests
and should not be quoted as one: its dominant cause is
`md-file-not-in-sdoctest-source-scope` for files like `.claude/plan.md` and
`.codex/commands/coding.md`, which the config deliberately excludes. The guard
labels its own figure an "UPPER BOUND: raw block rows, not adjudicated defects".
The real, in-scope gap is the 1,632 + 89 above.

## Suggested order for whoever takes this

1. Decide whether a path-scoped run should still walk `config.sources` for
   markdown. If yes, that is a small change in `discover_sdoctest_files` and it
   immediately puts 1,632 fences under test — expect an initial red.
2. Fix the comment extractor's `zero-examples` result before flipping
   `SIMPLE_SDOCTEST_SPL` on by default; the flag currently hides a lane that
   would not run anyway.
3. Land `readme_arrow_match_arm_syntax_does_not_parse_2026-09-19` first or
   together, since it is the one known red in the markdown corpus.

## Related

- `readme_arrow_match_arm_syntax_does_not_parse_2026-09-19` — the defect the md
  surface caught the first time it was actually run.
- `rt_file_stat_returns_size_on_interpret_lane_2026-09-19` — same session, also
  found by exercising something nothing routinely exercises.

## 2026-11-07 Tooling/test group: legacy extraction owner (candidate)

Source review at release `b40b744b1a68f34aa56b27109a8503a6e98e4289` found that the canonical library extractor already recognizes ordinary `#` fences, preserves nested body indentation, and has authored unit coverage. The legacy `app.test_runner_new.doctest_runner.extract_doctests` still duplicates the older parser: it accepts only `##`/`///` and trims body indentation. This is a concrete remaining consumer defect; it is not proof of the historical full CLI route that produced all 36 zero-example results.

The isolated repair delegates only this compatibility API's source extraction to `std.test_runner.doctest_runner.extract_doctests`, converting its five record fields back to the existing app-local `Doctest`. Other public function signatures, the legacy two-argument execution API, markdown scope and all default/opt-in policy remain unchanged. A wholesale facade replacement was deliberately avoided because the current canonical execution owner requires an explicit binary argument.

Four discriminating regression cases cover ordinary-hash/nested indentation, double-hash should-fail metadata, triple-slash comments and an unclosed negative. A direct native fixture calls the production compatibility API and continues every case. Both are authored but not executed yet; actual producer/resource admission and independent source review are pending. Keep the broad doctest-surface bug OPEN, including its separate markdown-scope policy question and full-CLI execution qualification.

## Verification Update (2026-12-21, Wave M2, `linux_aarch64`, `M_BASE=de1317e686e168f694df64385c4bd6a212204d8d`)

- **Disposition:** HELD `verification_pending`.
- Frozen seed (`sha256: a4f0c1cc5eab853aa2946113be84f7b10d85845ef65130a20a3c4b526346436e`):
  - `test/01_unit/app/test_runner_new/sdoctest_discovery_spec.spl`: `27/27 PASS` (`rc=0`).
  - `test/01_unit/app/test_runner_new/spl_doctest_discovery_spec.spl`: `17/17 PASS` (`rc=0`).
  - `test/01_unit/app/test_runner_new/doctest_source_owner_spec.spl`: `4/4 PASS` (`rc=0`).
  - `test/02_integration/app/test_runner_sdoctest_md_lane_only_spec.spl`: `3/3 PASS` (`rc=0`).
  - `README.md` sdoctest: `1/1 PASS` (`rc=0`, `57ms`).
- **Active live failure:** `SIMPLE_LIB=src SIMPLE_SDOCTEST_SPL=1 <tip-seed> test src/compiler/15.blocks/blocks/mod.spl --mode=interpreter` still fails with `outcome=ERROR declared>=1 executed=0 passed=0 failed=1 dropped=1 unrun=1 reason=zero-examples` (`rc=1`), and `config/sdoctest.sdn` remains `path_runs: exclude` (`unknown_reason=root_cause_unknown`).
- Evidence: `doc/08_tracking/evidence/wave_m2_p1_p3_seed_vp_2026-12-21.md`.

## Verification Update (2026-12-22, Wave P2, `linux_aarch64`, `F_BASE=5f1e910f36e351bc89c58959a4b08dbde7eb362b`)

- **Disposition:** HELD `verification_pending` (narrowed blocker).
- Frozen seed (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`):
  - `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src <tip-seed> test --spl-doctest src/compiler/15.blocks/blocks/mod.spl --mode=interpreter`: **`4 passed, 0 failed, 0 skipped`** (`1955ms`, `rc=0`). Wave M2 receipt `rcpt_m2_b3_spl_comment_fail_20261221` (which omitted `--spl-doctest`) is marked `stale`.
  - `test/01_unit/app/test_runner_new/sdoctest_discovery_spec.spl`: `27/27 PASS` (`rc=0`).
  - `test/01_unit/app/test_runner_new/spl_doctest_discovery_spec.spl`: `17/17 PASS` (`rc=0`).
  - `test/01_unit/app/test_runner_new/doctest_source_owner_spec.spl`: `4/4 PASS` (`rc=0`).
  - `test/02_integration/app/test_runner_sdoctest_md_lane_only_spec.spl`: `3/3 PASS` (`rc=0`).
  - `README.md` sdoctest: `1/1 PASS` (`41ms`, `rc=0`).
- **Remaining blocker (narrowed):** markdown-scope policy decision for `config/sdoctest.sdn` (`path_runs: exclude`) and full-CLI `selfhosted_cli` qualification (`crit_p2_b1_md_scope_and_full_cli`, `not_run`).
- Evidence: `doc/08_tracking/evidence/wave_p2_vp_bug_drain_2026-12-22.md`.

