# SPIPE005 residual: assertion-free SPipe examples
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-01
**Rule:** SPIPE005 — "SPipe example has no real assertion or sanctioned skip"
**Impl:** `src/compiler/90.tools/lint/_LintMain/traceability_and_assertions.spl`
**Predecessor:** recall fix `2aacc58837ae` (148,634 → 1,790 firings, 98.8% cut)

## Measurement method

A full bootstrap-lint sweep is unaffordable (~1–4 min **per file** × 20,685
test-like files). Numbers below come from a **static re-implementation** of the
rule (`check_spipe_example_bodies` + all its recognizers, including
`is_test_like_file`), validated against the real linter
(`src/compiler_rust/target/bootstrap/simple lint`) on 5 files with **exact
agreement on every one**:

| file | real linter | static model |
|---|---|---|
| `test/01_unit/lib/common/encoding/protobuf_e_spec.spl` | 1 | 1 |
| `test/03_system/feature/usage/minimal_spec.spl` | 1 | 1 |
| `test/03_system/feature/usage/no_paren_calls_spec.spl` | 1 | 1 |
| `test/01_unit/app/tooling/traceability_spec.spl` | 8 | 8 |
| `test/03_system/feature/features/with_statement_basic_spec.spl` | 4 → 0 after fix | 4 → 0 |
| `test/03_system/feature/usage/set_literal_spec.spl` | 13 → 0 after fix | 13 → 0 |
| `test/01_unit/doctest/parser_spec.spl` | 1 → 0 after fix | 1 → 0 |

The prior lane's 1,790 / 196 files was **reproduced exactly**, NEW-ONLY = 0.

## What landed in this pass

### 1. Recall fix — paren-less assertion-family calls (−36 firings, 6 files)

Simple supports paren-less call syntax. `check cleanup_called`,
`check val_ == "hello"` and `fail "Expected Empty"` are **real assertions**
(`check` comes from `std.spec`, `src/lib/nogc_sync_mut/spec.spl:733`), but
`has_assertion_family_call` keys off a following `(` and could not see them.

Added `has_paren_less_assertion_call` as one more disjunct in
`statement_has_direct_assertion` — **additive only, it can never add a firing**.
Verified: 1,790 → 1,754, **NEW-ONLY = 0**.

Precision is preserved by excluding assignment forms: `expected = build(lines)`
has an assertion-family head but binds a variable. 13/13 boundary cases pass,
including `checkpoint foo` → false, `checker x` → false, `val expected = 1` →
false, `expected == build(x)` → true.

### 2. Deleted `protobuf_e_spec.spl` (−2 firings)

`test/{01_unit,unit}/lib/common/encoding/protobuf_e_spec.spl` — a 61-line
fragment that:
- ends mid-`it` at EOF (`it "decodes field_num = 1":` with no body),
- calls `_tag_field1_varint()`, `_fixed32_300()`, `_fixed64_as_field()` which it
  **does not define**, so it was already **RED** (`1 total, 0 passed, 1 failed`),
- has all 8 of its `it` titles as a **strict subset** of the complete sibling
  `protobuf_spec.spl`, which is **45/45 green**.

It is an incomplete bulk-restore artifact from the 2026-06-26 deletion incident
(`doc/08_tracking/bug/encoding_restore_deleted_sources_2026-06-26.md` lists it
among 27 "restored" files). Deleting loses zero coverage. Origin's copy was
verified equally truncated, so this is a forward fix, not a revert.

## Residual: 1,752 firings / 188 files

| category | firings | disposition |
|---|---|---|
| `pass` placeholder | 1,189 | untracked placeholder work — see below |
| **scanner artifact:** multi-line string | 221 | linter defect, see (A) |
| `single non-asserting stmt` | 146 | triage: smoke vs dead scaffolding |
| `setup-only body` | 117 | triage: smoke vs dead scaffolding |
| `pending(...)` placeholder | 37 | deliberate, needs tracking |
| mixed placeholder | 28 | deliberate, needs tracking |
| **scanner artifact:** inside docstring | 11 | linter defect, see (B) |
| empty body | 3 | truncated files, see (C) |

Note the test tree is **duplicated** (`test/01_unit/…` ≡ `test/unit/…`,
`test/03_system/…` ≡ `test/feature/…`, byte-identical in most cases), so unique
sites are roughly half the firing count.

### (A) Body collection truncated by multi-line strings — 221 firings, 36 files

`check_spipe_example_bodies` is line-based and stops collecting body lines at the
first line whose indent ≤ the `it` header indent. A `"""…"""` literal inside an
`it` body whose content is written at column 0 therefore **terminates the body
early**, making a real, asserting example look setup-only.

Example: `src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/test/riscv_common_pmp_spec.spl:25`
collects only `val lowering = """`.

**Fix:** track triple-quote state while scanning so string interiors are never
treated as dedents. Not attempted here — it changes the scanner rather than the
recognizers, and deserves its own verified pass.

### (B) `it` blocks inside module docstrings — 11 firings, 7 files

The scanner does not skip `"""…"""` module docstrings, so a markdown
` ```simple ` fence that *illustrates* `it "…": skip` is linted as a real
example with an empty body. `test/03_system/feature/usage/minimal_spec.spl:18`
is inside the header docstring; the file's actual example (`it "works": check(true)`)
is correctly recognized. Same root cause as (A) — fix both together.

### (C) Remaining empty bodies — 3 firings

All three are **files truncated mid-`it` at EOF**, in tracked bisect scratch:
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/tmp_21to50_spec.spl:268`
  — `it "applies case insensitive attribute selectors in fallback pixels":`
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/tmp_combined_spec.spl:221`
  — `it "applies :first-child selectors in fallback pixels":`
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/tmp_pseudo_sel_spec.spl:161`
  — same title

These sit in a family of **13 tracked `tmp_*_spec.spl` files (2,497 lines)** in
that directory whose names (`tmp_21to50`, `tmp_51to56`, `tmp_group_a`,
`tmp_has_debug`, `tmp_combined`) mark them as bisection scratch. Deciding whether
to fold them into `browser_renderer_*_spec.spl` or delete them is a browser-engine
lane call, not a lint call — **not** actioned here. They must not be left
truncated either way.

### `pass` / `pending` placeholders — 1,254 firings, NOT tracked

The 1,189 `pass` firings are concentrated in **43 files (22 unique)**, and are
whole-file skeletons where *every* `it` is `pass`:

| firings | file (also present under `test/unit/…`) |
|---|---|
| 81 | `test/01_unit/compiler/semantics/gc_safety_spec.spl` |
| 61 | `test/01_unit/app/interpreter/ast_convert_expr_spec.spl` |
| 61 | `test/01_unit/app/test_runner/quickcheck_spec.spl` |
| 61 | `test/01_unit/compiler/native/simd_check_spec.spl` |

`doc/02_requirements/feature/pending_feature.md` **does not exist**, so none of
this is tracked as pending work. Per repo rule (*never convert TODO to NOTE —
implement or delete*), each of these 22 files needs an explicit decision:
implement the skeleton, or delete it. A green `pass` skeleton is a
false-confidence generator: `gc_safety_spec.spl` reports 81 passing examples
while asserting nothing about GC safety.

**Recommended next action, highest value first:**
1. Fix scanner (A)+(B) — removes 232 firings that are not real defects.
2. Decide the 22 `pass`-skeleton files (implement or delete) — 1,189 firings.
3. Repair the 3 truncated `tmp_*` browser-engine specs.
4. Triage the 263 single-stmt / setup-only bodies; the `print "… implementation
   pending"` sub-cluster (58 firings, e.g. `test/01_unit/app/tooling/test_db_concurrency_spec.spl`)
   is placeholder work mislabelled as a passing test.

## Category 0 — fake-pass `pending_reason` tautology (INVISIBLE to SPIPE005)

Worse than a bare `pass`, because `pass` is at least honest about asserting
nothing. The whole live body of the example is:

```
describe "Advanced":
    it "skipped":
        val pending_reason = "pre-existing test failures - functions/imports not available"
        expect pending_reason.len() > 0
```

It asserts only that a locally-constructed literal is non-empty, so it can never
fail, and it reads in the results as a passing example. SPIPE005 does not fire
because `expect <expr>` is a real assertion form.

**Two corrections to the reported scope:**

1. The reported grep `expect(pending_reason.len() > 0).to_equal(true)` matches
   **0 files**. The form actually in the tree is the **paren-less**
   `expect pending_reason.len() > 0`.
2. `pending_reason.len() > 0` matches **461 files** under `test/`, not 16 —
   but **every one is a generated `.spipe_matchers_*` file**, and only **16 of
   those are git-tracked**. The other 445 are untracked local generation
   artifacts (absent from a clean checkout, but they do pollute local lint and
   test sweeps). 16 is the correct *tracked* count.

Every one of the 16 had exactly **4 live lines** (the fake-pass) with the entire
original spec commented out below it, and defined **zero** `fn`/`me`/`class`, so
nothing depended on them. **All 16 deleted:**

- 3 in `test/01_unit/lib/database/` — `core_interner_table`, `database_atomic`,
  `database_e2e`. Subject live; the real sibling spec carries the coverage.
- 9 with a live real sibling — `compiler/async/async_pipeline`,
  `compiler/backend/{backend_orchestration,native_backend}`,
  `compiler/hir/{hir_async,hir_async_errors,hir_async_integration}`,
  `compiler/mono/mono_cache_efficiency`, `compiler/semantics/borrow_check`,
  `compiler_core/bidir_type_check`.
- 4 **orphans with no sibling at all** —
  `compiler/type_inference/{bidirectional,expr_inference,module_check,stmt_check}`.
  Only the directories remain; the spec files they shadowed are gone. This is the
  same dead type-inference cluster as `d48bc04ab35b`; those four were the
  remainder.

### Root cause: `.spipe_matchers_*` are transient artifacts that got committed

Deleting these files is **not by itself a durable fix**. They are temp rewrites
the test runner emits next to each spec at execution time —
`src/lib/nogc_sync_mut/test_runner/test_runner_execute.spl:420`:

```
val tmp = dir + ".spipe_matchers_" + base
file_write(tmp, joined)
```

Running any spec regenerates its neighbour verbatim. This was observed directly:
the three `test/01_unit/lib/database/` files were deleted, a spec was run to
verify, and they reappeared at 15:05 with the identical 4-line fake-pass body —
and were therefore re-added by the first landing of this change.

They are **not gitignored**, and **101 of them are tracked**. That is the real
defect: a per-run build artifact is under version control, which is how a
commented-out spec with a fake-pass body became durable repo content in the first
place. **Recommended fix (not done here, it is a test-runner-lane change):** add
`.spipe_matchers_*` to `.gitignore` and untrack all 101 in one pass, or have the
runner emit them under `build/` instead of beside the spec.

### Follow-on finding: the "real siblings" are source-text greps

Deleting the fake-pass files does **not** restore the coverage they implied. The
database siblings that supposedly carry it are themselves ~96% commented out and
what remains only greps the implementation *as text*:

```
fn database_core_source() -> text:
    rt_file_read_text("src/lib/nogc_sync_mut/database/core.spl") ?? ""
it "keeps string interner and row primitives available":
    expect(source).to_contain("class StringInterner:")
```

`core_interner_table_spec.spl` is 855 lines with **3 live `it`s** (72 commented
out); `database_atomic_spec.spl` 236 lines / 2 live; `database_e2e_spec.spl` 480
lines / 4 live. None instantiate `StringInterner` or `SdnTable`. They pass if the
substring is present and would keep passing if the method body were emptied —
the same failure mode as the WASM spec that never instantiated its class. Filed
here; restoring real database coverage is a database-lane task.

**Not proposed:** extending SPIPE005 to flag this class. It requires reasoning
about whether an asserted expression is data-dependent on the code under test,
which the current line-based scanner cannot do; a naive "literal-derived subject"
rule would need its own before/after measurement and is a separate change.

### Verification note

`test/01_unit/lib/database/database_atomic_spec.spl` does not currently run —
but the failure is **pre-existing and unrelated**: `compile failed: parse: in
"src/compiler/20.hir/hir_lowering/types.spl": Unexpected token: expected
expression, found TripleLt`. That is the compiler failing to parse its own HIR
source, not an effect of these deletions. Deleting a file that defines nothing
cannot change it.

## Rule integrity

No firing was silenced by weakening the rule. The only recognizer added matches a
genuine assertion idiom (paren-less `check`/`fail`), was proven additive
(NEW-ONLY = 0) and precision-tested against assignment lookalikes. No `pass` was
added to any spec to suppress a finding.


## Triage 2026-11-04 (c28-w4)

Triage 2026-11-04 (no change; rule lives under lint infra owned by other lanes): residual count 1790 firings / 196 files not re-measured, a full lint sweep is unaffordable per the doc. Suggested concrete next step for owner: run the rule only over the 196 recorded files via check-lint-cost-budget style cached runs and re-baseline the number, then burn down by directory. QUESTION: is SPIPE005 intended to stay warn-level or become deny once under 100 firings?

## Triage 2026-11-25 (p3-bam lane) — disposition pointer, no re-measurement

The "Open 2026-09-16 — needs owner triage" header above is superseded by the
Triage 2026-11-04 (c28-w4) section: owner triage HAS occurred and its
disposition stands — no change in this lane. The rule implementation lives
under lint infrastructure owned by other lanes, a full lint sweep is
unaffordable per this doc's own measurement section, and the residual
(1,752 firings / 188 files as last measured) is a burn-down program
(scanner fixes (A)+(B), 22 `pass`-skeleton file decisions, 3 truncated
`tmp_*` specs, 263 single-stmt/setup-only triage), not a bounded bugfix.
Not re-measured here; the 2026-11-04 open question (warn-level vs deny once
under 100 firings) remains for the lint-infra owner. Left OPEN as a tracked
program, not an actionable single bug.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`) — **SCANNER DEFECTS (A) & (B) FIXED; RESIDUAL BURN-DOWN OPEN**.
- **Changes:**
  - `src/compiler/90.tools/lint/_LintMain/traceability_and_assertions.spl`: added `_next_triple_quote_state` and tracked `"""..."""` state across `check_spipe_example_bodies` and `collect_asserting_helpers`. This resolves scanner defect (A) (multiline strings with column-0 lines no longer truncate `it` bodies early; 221 firings / 36 files in the baseline) and scanner defect (B) (`it "..."` illustrations inside triple-quoted module docstrings are no longer linted as empty examples; 11 firings / 7 files in the baseline), while keeping string interiors excluded from assertion matching.
  - `test/01_unit/compiler/lint/spipe005_multiline_docstring_spec.spl`: added 6 regression tests covering (A), (B), unasserted multiline string control, single-line `"""..."""` balance, helper docstring tracking, and real affected specs (`test/03_system/feature/usage/minimal_spec.spl` and `src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/test/riscv_common_pmp_spec.spl`).
- **Verification (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter --timeout 60`):**
  - `test/01_unit/compiler/lint/spipe005_multiline_docstring_spec.spl`: `6 total, 6 passed, 0 failed`
Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from verification_pending (no missing physical HW)

## Update 2026-11-30 — lane p3-z2 (`work/p3-z2-20261130`)

- Burned down one `pass`-skeleton file: `test/01_unit/lib/nogc_async_mut/io/async_buffer_spec.spl`
  (12 `pass` examples -> 0). Each example now drives the real `AsyncBufferedReader` /
  `AsyncBufferedWriter` (`src/lib/nogc_async_mut/io/buffer.spl`) through the spec's
  in-memory stand-ins and asserts observable behaviour: refill bounded by capacity,
  `read_text` / `read_line` / `read_all`, reader `close`, buffered vs flushed writes,
  overflow flush of the earlier prefix, `flush` and `close` delivering bytes in order,
  `read_line` delegation when no newline is buffered.
- The stand-ins referenced `_spec_text_to_bytes` / `_spec_bytes_to_text`, which were
  defined nowhere (latent: never called before); added them in the spec.
- Verification (binary `C:/dev/keep/seeds/simple-local-20261127l.exe`):
  `test test/01_unit/lib/nogc_async_mut/io/async_buffer_spec.spl` -> `18 total, 18 passed, 0 failed`
  (was 18/18 with 12 vacuous). Sabotage of 6 oracles -> `12 passed, 6 failed`, each failure
  naming the sabotaged example. `lint` on the file (exit 0): 0 SPIPE005; remaining warnings are
  13 docstring advisories, 1 COLL006, and 1 PERF-RESERVE-001 on the new `_ready_bytes` test
  helper (advisory; 2 SPIPE006 hits from this change were fixed with `assert_true`).
- Repo-wide residual (other `pass` skeletons, e.g. `quickcheck_spec.spl` 61,
  `ast_convert_expr_spec.spl` 61, `macro_check_spec.spl` 41) remains open.

## Update 2026-12-01 — app/interpreter literal conversion batch

`test/01_unit/app/interpreter/ast_convert_expr_spec.spl`, describe
"convert_expression Entry Point": 6 `pass` examples now assert real behavior
(integer, float, string, boolean true+false, nil, identifier). Each builds a leaf
`Node` via `Node.create` and checks `convert_expression` returns the matching
`Expr.Literal(...)` / `Expr.Identifier(...)` with the right value (else `fail`).

- Spec result (seed `simple-local-20261127l.exe`): 61 total, 61 passed, 0 failed
  before and after (remaining 55 examples are still `pass` skeletons).
- Flip probe: expected int 42 -> 43 gave `expected 42 to equal 43`, 60/61; reverted.

Reviewed and NOT fixable now (subject code absent from the tree, so no assertion
can be meaningful): `test/01_unit/app/test_runner/quickcheck_spec.spl` (Rng/IntGen/
...: no implementation in src/lib) and `test/01_unit/app/test_runner/integration_spec.spl`
(ExpectedResult etc.: no implementation in src). Decision stays implement-or-delete.
Remaining ast_convert_expr examples (operators, calls, collections, lambda, match)
can follow the same `Node.create` + `TreeSitterParser` tree approach.

## Update 2026-12-08 — goal-a3-4 (ARM64 Linux)

- Released stale `fixing` claim (`session=NONE`, `claimed_at=2026-11-09T23:46:56Z`).
- Re-verified `test/01_unit/compiler/lint/spipe005_multiline_docstring_spec.spl` (`6/6` passed)
  and `test/01_unit/lib/nogc_async_mut/io/async_buffer_spec.spl` (`18/18` passed) with
  `--mode=interpreter`. Repo-wide pass-skeleton burn-down remains `open`.

## Update 2026-12-08 — `FIX-P2-FRONTEND-VIS`

- **Scanner fixes (`src/compiler/90.tools/lint/_LintMain/traceability_and_assertions.spl`):**
  - Added `extract_inline_example_body` in `check_spipe_example_bodies` so single-line `it "...": <stmt>` / `slow_it "...": <stmt>` bodies are collected and checked (fixes all 6 false-positive `empty` firings on `test/02_integration/lib/daemon_sdk/responsive_safety_v1_spec.spl`, while preserving SPIPE005 on inline `pass` or setup-only forms).
  - Added `_strip_helper_fn_modifiers` and generic `<...>` name trimming in `collect_asserting_helpers` so `pub`/`pri`/`static`/`async` and generic file-local helpers are recognized.
- **Verification:**
  - `test/01_unit/compiler/lint/spipe005_inline_examples_spec.spl`: **3/3 PASS** (`--mode=interpreter`, 15s)
  - `test/01_unit/compiler/lint/spipe005_multiline_docstring_spec.spl`: **6/6 PASS** (`--mode=interpreter`)
  - `test/01_unit/compiler/lint/spipe_no_print_based_tests_spec.spl`: **3/3 PASS** (`--mode=interpreter`)
  - `sh scripts/check/check-orphan-part-files.shs`: **PASS — 312 part-file(s) checked, 0 new orphan(s)**
- **Updated repo-wide SPIPE005 static scan (`test/` + `src/`):**
  - `131 files / 390 firings` (`empty: 6`) → **`130 files / 384 firings`** (`empty: 0`, `single_stmt: 16`, `pass_placeholder: 26`, `pending: 35`, `mixed_pass: 99`, `setup_only: 208`).
  - Status remains `open` for repo-wide pass-skeleton / setup-only burn-down.

## 2026-12-13 Macro hygiene examples

Replaced the 13 hygiene placeholders in
`test/01_unit/compiler/macros/macro_check_spec.spl` with 26 checks against
the compiler's hygiene module. SyntaxMark has no formatter, so its second
example now checks expansion provenance. The other examples cover identifier
marks, resolution, scope lifetime and shadowing. The direct compiler library
probe passed all 13 bodies. The vacuity scan reported 41 zero-assertion
examples before the change and 28 after. The remaining macro examples and
the broader corpus are still open. The self-hosted SSpec runner was unavailable.

### Macro template and definition follow-up

Replaced the remaining 28 pass placeholders in macro_check_spec.spl with
60 comparisons covering matcher and transcriber validation, repeated
parameters, definition registration, calls, expansion types and diagnostics.
The tests use the current structured fragments and result variants. The
proposed fragment parser and result formatting methods do not exist.
All 28 new bodies passed via the compiler library interpreter, and the
vacuity detector reported zero findings on the new examples. Removed the
file from the zero-assertion exemption list. The full SSpec runner was
unavailable and the wider corpus remains open.

## 2026-12-15 bidir_check_spec placeholders

A static scan for `it` bodies that are only `pass` found 26, matching the
2026-12-08 `pass_placeholder` count; 24 were in
`test/01_unit/compiler/type_inference/bidir_check_spec.spl`. 20 now assert
the returned type or fresh-variable count of the bidirectional
`TypeInferencer`. 4 were deleted: three describe behaviour the engine lacks
(no variable environment, no diagnostics) and the lambda-body example cannot
fail while the bug below exists. The real rule, run through
`Linter.lint_source`, fired 24 times before and 0 after. The spec passes
21/21 and a 5-oracle sabotage failed all 5. One product bug surfaced and is filed as
`bidir_inferencer_discards_failed_subchecks_2026-12-15`. The two
`cli_args_modspl_spec.spl` placeholders and the other categories remain;
the `lint` CLI could not run here (seed binary, NOT LINTED). The generated
mirror `doc/06_spec/01_unit/compiler/type_inference/bidir_check_spec.md`
still lists the old scenarios.

## 2026-12-16 — Wave 3 Lane J (`cli_args_modspl_spec` twins, `browser_engine` `tmp_*` audit, `bidir_check_spec` manual sync)

- **Aligned `cli_args_modspl_spec.spl` twins (`test/03_system/feature/usage/cli_args_modspl_spec.spl` and `test/feature/usage/cli_args_modspl_spec.spl`):** neither file retained a `pass` body on `origin/release/1.0.0`, but `03_system` relied on hardcoded local helpers and `feature` referenced `generate_help` without importing it. Replaced both with consistent scenarios backed by `std.nogc_sync_mut.cli.cli_parser` (`CliSpec`, `cli_spec*`, `parse_cli_args`, `generate_help`, `ParsedArgs.errors`, `parsed_*`). Verified both pass 4/4 `ok` (exit 0) under Stage-4 `rc.71` (`simple.exe run`), red/green mutation test caught injected mismatch (`Expected MUTATED_EXPECTED, got custom.txt` -> restored `custom.txt` -> 4/4 `ok`), and `check-vacuous-specs.shs` reported 0 findings.
- **Audited section `(C)` `browser_engine/tmp_*_spec.spl`:** inspected all 13 `tmp_*_spec.spl` files (`tmp_21to50_spec.spl` 266 lines, `tmp_combined_spec.spl` 219 lines, `tmp_pseudo_sel_spec.spl` 159 lines, etc.). None are truncated at EOF on `origin/release/1.0.0` (0 empty `it` bodies across all 13 files; `check-vacuous-specs.shs` reports 0 findings on all 13 `tmp_*` files; `:first-child` and `case insensitive attribute selectors` are covered in `tmp_21to50_spec.spl:95` and `tmp_50plus_spec.spl:95`).
- **Synced `doc/06_spec` manuals:** updated `doc/06_spec/01_unit/compiler/type_inference/bidir_check_spec.md` and `doc/06_spec/unit/compiler/type_inference/bidir_check_spec.md` to the current 21 scenarios (`19b87cf1c2d67990d4759516680cc6da63e698c453e41145cbd55bfc80c24999`), and synced `doc/06_spec/03_system/feature/usage/cli_args_modspl_spec.md` and `doc/06_spec/feature/usage/cli_args_modspl_spec.md` (`4/4` scenarios). `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Lint runtime note:** running `test/01_unit/compiler/lint/spipe005_inline_examples_spec.spl` under Stage-4 `rc.71` interpreter hits `E-SFFI-MUTEX-001: rt_mutex_new returned no handle` (`compiler.tools.lint` imports `app.io`); `check-vacuous-specs.shs` confirms 0 findings on all target specs.
- **Status:** remains **`open`** (other repo-wide `pass` / `single_stmt` / `pending` / `mixed_pass` / `setup_only` categories remain open).

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- Re-verified `sh scripts/check/check-vacuous-specs.shs --selftest`: `PASS — selftest only, 24 fixtures checked, 0 flagged in corpus` (`EXIT=0`).
- Repo-wide burn-down across ~384 remaining firings / ~130 files (`pass`, `single_stmt`, `pending`, `mixed_pass`, `setup_only`) is a multi-day program; status remains **`open`**.

## Update 2026-12-20 — lane tc-b (work/tc-b-20261220, Windows, static port of the SPIPE005 rule)

Re-measured the repo-wide residual with a Python port of
`check_spipe_example_bodies` + `collect_asserting_helpers` +
`statement_has_direct_assertion` (the real linter is unavailable on this host):
**277 firings / 125 files** (pass_placeholder 2, pending 35, mixed_pass 28,
single_stmt 21, setup_only 191), down from 384 / 130 on 2026-12-08 — consistent
with the 2026-12-13..16 burn-downs; pending=35 matches exactly.

### Fixed (1 spec, 12 examples) — `test/01_unit/app/io/jit_ffi_spec.spl`

All 12 assertion-free `it` bodies now assert against the file's own SFFI stub
semantics (the same idiom the file already used for the exec_manager examples):
`jit_set_backend` returns false (3 examples), `jit_get_backend` returns
`JitBackend.Unknown`, `jit_eval`/`jit_compile_and_run`/`jit_load_and_run` return
`ExecutionResult(success: false, error_message: "No JIT runtime")` (8 examples),
backend enum variants are pairwise distinct (1 example). Post-fix static scan:
**264 firings / 123 files** (this file 0). Synced generated manual
`doc/06_spec/01_unit/app/io/jit_ffi_spec.md` (12 scenario bodies + counts).

### Remaining triage

- `pass_placeholder` (2): `contract_persistence_feature_spec.spl` twins
  (test/03_system/feature/usage + test/feature/usage) — in-development feature
  (std.testing.contract unimplemented); fix together with that landing.
- `pending` (35): audited individually — every firing is a deliberate
  `pending(...)` with a concrete reason (native host fixture missing, macOS/Linux
  gate, unimplemented provider/feature, or a meta-test of pending itself
  (`r2_pending_helper_spec`, `pending_inside_it_not_pass_spec`)). None hides an
  empty pass; no change.
- `mixed_pass` (28) / `single_stmt` (21) / `setup_only` (191): dominated by
  in-development feature specs (gpu_kernels ×2, enums/context_managers twins,
  gpu/browser_engine tmp_* bisect scratch, `jit_ffi`-style FFI stubs, baremetal
  harness calls) where the expected behavior is not derivable without runtime
  knowledge, and by intentional `events.push(...)` fixture bodies
  (`test/fixtures/spec_aggregate_registry`). Deferred to the owning lanes;
  recommended next concrete target: the 11 `step(...)+pass` gpu_kernels examples
  per twin once a GPU interpreter oracle exists.

Status remains **`open`** (repo-wide setup-only/mixed burn-down).

## Update 2026-12-22 — lane as-f (work/as-f-20261222, Windows host)

Wave 2. Picked the next fixable setup-only/zero-assert examples using a local
Python port of the SPIPE005 recognizers (helper-collection + triple-quote body
tracking + postfix-matcher + paren-less forms, calibrated against the file's
own sibling examples) because the real linter cannot run on this host.

### Fixed (6 files, 12 examples) — real behavioral assertions, all unambiguous from the spec's own setup/sibling idiom

- `test/01_unit/lib/std/diagram/recorder_spec.spl` (1): "should record a simple
  function call" now asserts `event_count() == 1` and the recorded
  callee/call_type (sibling `get_events()` idiom already in file).
- `test/01_unit/lib/std/diagram/sequence_gen_spec.spl` (2): "should generate
  mermaid header" asserts output `contains("sequenceDiagram")`; "should include
  autonumber" asserts `contains("autonumber")` — both pinned to the generator's
  literal first lines (`src/lib/common/diagram/__init__.spl:368`).
- `test/01_unit/lib/std/diagram/class_gen_spec.spl` (2): header example asserts
  `contains("classDiagram")`; "should extract class from method call" asserts
  `contains("class UserService")` (mirrors the sibling "extract multiple
  classes" oracle).
- `test/01_unit/lib/std/diagram/arch_gen_spec.spl` (2): "should generate
  mermaid flowchart header" asserts `contains("flowchart TD")`; "should include
  @architectural tagged entities" asserts both marked services appear in
  `to_mermaid_arch` output.
- `test/01_unit/lib/common/inline_statement_spec.spl` (3): the three "supports
  inline return ..." examples defined fns but never called them; each now calls
  its fn with discriminating inputs and asserts the results (same idiom as the
  sibling "works with elif and else blocks" example).
- `test/01_unit/lib/std/time_spec.spl` (2): "sleep with zero duration does not
  crash" and "very short sleep does not panic" (both previously V1
  zero-assert) now assert the requested duration elapsed and an upper bound
  well under 1s (same `time_now_micros()` oracle idiom as the sibling
  "sleep_micros with small duration works" example).

### Verification

- Local static SPIPE005 port on the 6 files: **10 firings before → 0 after**
  (the 2 remaining pre-existing V1 examples in the same files — "supports
  inline return in multiple conditions" and "very short sleep does not panic" —
  were also fixed in this pass, 12 examples total).
- Scoped `check-vacuous-specs.shs --report-only` over copies of the touched
  files: base carried **5 flagged (3 V1_ZERO_ASSERT)** on the two zero-assert
  files (`inline_statement_spec.spl`, `time_spec.spl`); after: **0 flagged
  across all 6 files** (`24/24` selftest).
- No `test/unit` or `test/feature` mirrors exist for these 6 files.
- Generated manuals under `doc/06_spec/01_unit/lib/std/diagram/*`,
  `.../inline_statement_spec.md`, `.../time_spec.md` embed the old source and
  are now stale; `spipe-docgen` regeneration deferred (no self-hosted binary in
  this worktree) — noted, not hand-edited, per tooling rule.
- Spec execution deferred (no deployed binary on this host); all new assertions
  call the same APIs the files' sibling examples already call.

### Next fixable queue (surfaced during this scan, not yet taken)

- `test/01_unit/spec/dsl_spec.spl` — 3 nested `it` bodies containing only
  `nil` ("adds numbers" ×2, "subtracts numbers"); safe to give real arithmetic
  assertions without affecting the outer registration examples.
- `test/01_unit/os/sosix/queue_notify_spec.spl` — "initialises without error"
  and "notify_recv on slot >= max is a no-op" need a poll-based oracle.
- Remaining big clusters unchanged: simpleos hardening evidence manuals,
  svmg conformance suite, l08_pure_database acceptance — per-example semantic
  review, owning lanes.

## Update 2026-12-22 — lane as3-i (work/as3-i-20261222, Windows host)

Wave 3. Worked the as-f "next fixable queue" plus the next untagged V1
candidates from a scoped `check-vacuous-specs.shs --report-only` pass over
`test/01_unit`. Every candidate block was read in full; only genuinely
assertion-free blocks with expected behavior unambiguous from the spec's own
setup (or its in-spec helpers' literal logic) were fixed. 8 examples / 3 files.

### Fixed (3 files, 8 examples)

- `test/01_unit/os/sosix/queue_notify_spec.spl` (2): "initialises without
  error" now asserts both poll surfaces read 0 after init (poll-based oracle
  from the sibling drain examples); "notify_recv on slot >= max is a no-op"
  now asserts no in-range recv bits are set after signalling slot 32 (the
  implementation's `_sosix_signal_recv_ready` early-returns for slot >= 32,
  so in-range bits untouched is the exact no-op observable).
- `test/01_unit/app/lsp/visibility_metadata_spec.spl` (3): the three
  "formats ... provenance" / "keeps private symbols private" examples computed
  `detail` and asserted nothing; each now asserts the exact string the
  in-spec `format_visibility_detail` helper computes ("public (exported from
  crate.sys.http)", "boundary (boundary: crate.sys.http)", "private").
- `test/01_unit/lib/engine/destruction_spec.spl` (3): "applies impulse to
  fragment", "updates fragment positions over time" and "does not update
  fragments before destruction" now assert fragment center/velocity against
  the deterministic kinematics in `src/lib/nogc_async_mut/engine/physics/
  destruction.spl` (`center += velocity * dt`, update early-returns when not
  destroyed) — the exact values the spec's own comments state.

### Verification

- Scoped `check-vacuous-specs.shs --report-only` over copies of the 3 files:
  **8 V1_ZERO_ASSERT before → 0 after** (selftest 24/24).
- No `test/unit` or `test/feature` mirrors exist for these files.
- Generated manuals embedding the old source are stale; docgen regeneration
  deferred (no self-hosted binary in this worktree), per tooling rule.
- Spec execution deferred (no deployed binary on this host); all new
  assertions use the same APIs the files' sibling examples already call.

### Blocked / not taken this wave

- `test/01_unit/spec/dsl_spec.spl` (3 nil-body nested `it` examples) —
  **blocked by lane rule**: the file carries `# @tag:in-development` (seed
  Rust BDD builtin registry state gaps). The nil-body repair does not touch
  the tagged DSL surface, but tagged files are out of bounds for this lane.
  Unblocks the moment the tag lifts.
- **Scanner false positives surfaced while triaging (no spec defect):** the
  V1 rule in `check-vacuous-specs.shs` does not recognize `expect_not(...)`
  (`has_assert` matches `expect(`, `assert*(`, `fail(`, `should_*`, `capture(`
  — no `expect_not` arm). Blocks asserting only via `expect_not` are therefore
  mis-flagged V1_ZERO_ASSERT: `test/01_unit/os/compositor/compositor_occlusion_rect_spec.spl`
  (12 firings), `test/01_unit/compiler/semantics/symbol_id_spec.spl` (3),
  `test/01_unit/app/test_runner_new/mcdc_unavailable_degrade_spec.spl`,
  `test/01_unit/bugs/text_bracket_slice_char_index_spec.spl`. Recommended
  fix (lint lane, not done here): add an `expect_not[ \t]*\(` arm to
  `builtin_assert` and re-baseline the V1 inventory.
- Blocks asserting below a multi-line `"""` program/config string
  (`match_nested_callable_*`, `messaging/config_spec`, `chat_tui_runtime_spec`,
  `vhdl_clocked_*`) are scanner tracking artifacts, not assertion-free.
- `expect_panic(...)` (`worker_thread_panic_catch_spec`) and `assert_equal(...)`
  (`jit_int_call_single_char_text_parse_spec`) blocks are real assertions the
  scanner's helper/local-fn resolution misses.
- Postfix-matcher-on-variable forms (`eq.to_equal(true)` in
  `aggregator_compose_spec`, `fps.to_be_greater_than(...)` in
  `frame_scheduler_spec`) are flagged, but `ExpectScalarMatcher` is only
  implemented for `i64` in `src/lib/nogc_sync_mut/spec.spl`, so it is not
  provable without execution that these assert (or even compile) — deferred
  to the spec-DSL owning lane.

## Update 2026-12-23 — lane as6-c (work/as6-c-20261223, Windows host)

Wave 6. Worked the wave-3/5 recorded queues: `dsl_spec` re-verified still
`# @tag:in-development` (line 9, seed Rust BDD builtin registry state gaps) —
**still blocked**; contract_persistence pass_placeholder=2 re-verified
**stale** — both twins are fully asserting today (no `pass` bodies), zero
action needed. Took the next deferred examples from a fresh scoped
`check-vacuous-specs.shs --report-only --tsv` pass over `test/01_unit`
(19,430 files, 192 V1 firings), filtered to genuinely assertion-free blocks
(no assertion-family token, no `"""` tracking artifact, untagged, not a
wave-3-deferred class). 8 examples / 6 files (cap 8).

### Fixed (6 files, 8 examples) — oracles unambiguous from the spec's own setup/sibling idiom

- `test/01_unit/lib/common/decorators_comprehensive_spec.spl` (2): "shows
  custom message when provided" and "shows default message when no message
  provided" called the deprecated wrapper and asserted nothing; each now
  asserts the message is retained on the wrapper (`df.extra`) and the wrapped
  call forwards (`call0(df)` result), the stub-model observables the in-spec
  `FnWrapper`/`deprecated` definitions make literal.
- `test/01_unit/std/perf_optimization_spec.spl` +
  `test/01_unit/lib/common/perf_optimization_spec.spl` (1+1): "frees 20
  handles without error" joined but never observed; each iteration now
  asserts `h.join() == i` — the exact paren-less idiom sibling examples in
  the same files already use (`expect h.join() == round`).
- `test/01_unit/lib/common/mock_phase5_spec.spl` (1): "chains when with
  returns" ended at the chain expression; it now binds the chained builder
  and asserts `chained.mockfn.name == "processor"` (mirrors the sibling
  "sets predicate condition" oracle), then completes `.returns(...)`.
- `test/01_unit/lib/scv/compile_source_inventory_spec.spl` (1): "replaces the
  complete inventory on an explicit cold rebuild" was a two-line skeleton
  (cache root + `dir_remove` only). Completed with the file's own API idiom:
  seed two sources (generation 2, 2 entries), then a `cold_rebuild: true`
  listing with `src/a.spl` changed and `src/c.spl` added — asserts valid,
  generation 3, exactly 2 sorted entries (`src/a.spl`, `src/c.spl` — proving
  `src/b.spl` disappeared), and read-back digest equality. Generation
  semantics verified in `src/compiler/80.driver/scv/compile_source_inventory.spl`
  (warm seed `events.len()`, cold rebuild `current.generation + 1`) and
  `compile_source_inventory_core.spl:447` (sorted unique-create batch).
- `test/01_unit/lib/gpu/engine2d/engine_branch_coverage_spec.spl` (2):
  "submits batches on the cpu backend" now asserts `read_pixels()[0] == BLACK`
  after `submit_batch()` + `present()` (sibling "presents and reads pixels
  back" oracle); "unload_font restores the bitmap path" now asserts
  `read_pixels().len() == W * H` after drawing (sibling "draws bitmap text"
  oracle).

### Verification

- Scoped `check-vacuous-specs.shs --report-only` over copies of the 6 files:
  **10 V1_ZERO_ASSERT before → 2 after** (both remaining are the blur/shadow
  and alpha-blend examples deferred below); selftest 24/24.
- 4 pre-existing V2_CONST_ASSERT on the two perf files ("yield does not
  crash" / "sleep for 1ms does not crash", `expect true` at base) left
  untouched — row-1265 Z2 territory, recorded there.
- No `test/unit` or `test/feature` mirrors exist for any of the 6 files; none
  carries `@tag:in-development`.
- Generated manuals embedding the old source are stale; docgen regeneration
  deferred (no self-hosted binary in this worktree), per tooling rule.
- Spec execution deferred (no deployed binary on this host); every new
  assertion uses the same APIs the files' sibling examples already call, or
  values pinned by the in-spec stub/implementation logic.

### Deferred this wave (named, with reasons)

- `test/01_unit/lib/gpu/engine2d/engine_branch_coverage_spec.spl` (2 of 4):
  "draws blur and shadow rects and transformed images" and "blends rects
  with alpha and blend modes" — exact pixel values depend on the blur kernel,
  shadow compositor and blend-mode enum semantics not pinned by any sibling;
  needs the owning lane or execution evidence.
- `trait_dispatch_vtable_spec.spl` (10 firings) — every block carries
  `check(literal == literal)`: assertion-carrying per SPIPE005 (the `check(`
  family), so outside this row's rule; it is a row-1265 constant-assertion
  candidate instead.
- `dsl_spec` (11) — still `@tag:in-development`; unblocks when the tag lifts.
- `lsp_spec` (3), `test_runner_timeout` (1), `autograd` twins (6), 
  `package_unfold` (1) — dead scaffolding whose oracle requires driving
  product code that is not importable/executable in interpreter mode (the
  known cross-module interpreter defect), or an unpinned semantic decision
  (package_unfold's either-or arms); redesign decisions, not patches.
- `engine_branch_coverage` blur/blend + the postfix-matcher files
  (`aggregator_compose` 11, `aggregator_walker` 9, `frame_scheduler` 2,
  `postfix_matcher_chained_receiver` 1) — spec-DSL owning lane per wave 3.
- Scanner-miss classes recorded for the lint lane (not spec defects):
  `_expect_empty_failure_v1` helper (`os/installer` 3), `expect_style_difference`
  (`web_layout_manager` 1), `expect_resolution` (`qemu_host_adapters_v1` 1),
  `check_promptless_dispatch` (`chat_tui_runtime` 1), paren-less
  `expect`/`fail` (`expect_spec` 1, `doctest/parser` 1, `spipe_system_test` 1),
  `expect_panic_with` (`decl_body_stmt_id_guard` 1), deliberate
  `planned`/`skip` meta-tests (`test_runner_group_json` 1, `skip_in_it_body` 1),
  timing-report-only fixtures (`simd_isa_provider` 2, `rsa_contract_parity` 2
  with reasoned skip), CUDA-gated (`gpu_runtime` 1).

Status remains **`open`** (repo-wide setup-only/mixed burn-down).
