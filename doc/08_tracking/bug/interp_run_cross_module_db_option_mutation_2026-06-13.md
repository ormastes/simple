# BUG: `bin/simple run` (interpreter) loses cross-module DB Option/struct returns + field mutations

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

## Closed 2026-09-13 — Fixed: cross-module Option returns and field mutations survive `bin/simple run`

- **measured** (Rust seed `bin/simple` v1.0.0-rc.1, Windows): the entry's own repro, `bin/simple run test/05_perf/db/db_bench_driver.spl`, now emits real rows instead of omitting all three — `ram: 25495 us (100 inserts + scan)` and `persistent: 55899 us (100 inserts + scan)`, and it wrote both output docs. The driver's own note reads "separate from the now-fixed nil/Option bug".
- **measured**: a minimal 2-module synthetic — module A returns `Box?` and defines `fn bump(mut self)`, module B unwraps and mutates twice — prints `n=7`. No `None`, no lost mutation.
- **inferred**: the residual `wal: OMITTED` row is a DIFFERENT gap, named by the driver itself: "interpreter lacks Array.remove (MvccTable count_visible returns 0)". Not this bug; not filed here.
- Side effect of the verification run, recorded for honesty: it rewrote `doc/09_report/perf/perf_baseline_db_2026-06-13.md` and `doc/10_metrics/perf/perf_baseline_db_table.md`.

- **ID:** `interp_run_cross_module_db_option_mutation`
- **Severity:** P1 (db unusable from a cross-module interpreter `run` driver; works in compiled `test`)
- **Found:** 2026-06-13, perf-umbrella db benchmark driver (AC-5 emit).
- **Distinct from** `interp_unit_param_keyword_collision` (the `unit` keyword bug — already fixed).
- **measured** (interpreter lane, forced): re-run with a JIT-poison helper so the module falls back — log shows `JIT compilation failed, falling back to interpreter` — and the 2-module Option+mutation synthetic still prints `n=7`. The earlier figure was the Cranelift JIT lane; both lanes agree.
  Related to memory `feedback_cross_module_mutation_loss` ("free fn(self: Class) across modules
  loses field mutations; use me-methods + extension impl").

## Symptom
Driving the pure-Simple DB from a separate-module `fn main()` via `bin/simple run`:
- `PureDatabase.memory()` / `open_deferred()` struct/Option return resolves as `None`/empty in the
  caller module → `.unwrap()` panics (ram + persistent configs).
- `MvccTable.insert()` + `mgr.commit()` mutations are silently lost across the module boundary →
  `count_visible()` returns 0 instead of N (wal config).
The SAME db spec passes 13/13 under `bin/simple test` (compiled mode).

## Impact
- AC-5 db benchmark emission (`db_bench_driver.spl`) omits all three mode rows in interpreter
  `run` mode (honest omission, reasons printed — no fabricated numbers). The db spec's correctness
  assertions still pass in compiled `test` mode.

## Repro
`bin/simple run test/05_perf/db/db_bench_driver.spl` → all rows omitted with printed reasons.
Minimal: a 2-module program where module B calls `PureDatabase.memory()` from module A and inserts.

## Proposed next step (staged)
1. Minimal 2-module repro under `test/fixtures/` (Option return + self-mutation across modules).
2. Locate: interpreter executor cross-module value/Option boxing + receiver-mutation handling
   (likely Rust seed — confirm; if seed, scope a change like the `unit` fix).
3. Workaround meanwhile: emit db benchmark numbers from compiled (`test`/smf/native) mode, or keep
   db construction + use in one module.

## Root cause (CONFIRMED)
NOT cross-module, NOT enum-specific, NOT an Option/struct-return or receiver-mutation
boxing problem (the original framing was a red herring — a minimal cross-module
Option/struct-return + me-method mutation repro passed cleanly).

The real bug: the interpreter's `==` / `!=` (and `is`) operators compared the bare
`nil` literal and an `Option::None` value as **unequal**, because they have distinct
runtime representations:
- the `nil` literal evaluates to `Value::Nil`;
- a function declared `-> T?` that does `return nil` yields `Value::Enum { enum_name:
  "Option", variant: "None" }` (an `Option::None`).

So `if opt != nil:` was wrongly **true** when `opt` was a returned `Option::None`,
and the following `opt.unwrap()` then correctly saw None and panicked
`called unwrap on None`. In the db path this fires in `sql_parser._keyword_kind`
(returns `SqlTokenKind?`): for a non-keyword identifier like `bench` it returns nil,
but `if kw != nil:` passed and `kw.unwrap()` panicked — aborting `sql_tokenize` →
`sql_parse` → `exec` → `exec_sql` → the workload's first `db.exec_sql(...)`.

JIT was already correct (it normalizes None/nil); the db path only hits the
interpreter because its `var`-on-shared-pointer code fails JIT lowering (W1003) and
falls back to the interpreter. The W1003 fallback is a separate, out-of-scope issue.

## Fix
`src/compiler_rust/compiler/src/value.rs` — new `Value::is_nil_like()` (true for
`Value::Nil` and `Option::None`; false for `Some(_)`, `Result::Ok/Err`, and all
other values).
`src/compiler_rust/compiler/src/interpreter/expr/ops.rs` — `BinOp::Eq`, `BinOp::NotEq`,
`BinOp::Is` arms: when either operand is nil-like, the result is `both nil-like`
(checked before the `__eq__`/`__ne__` overload dispatch so a user enum's operator
can't shadow nil semantics).

Regression fixture: `test/fixtures/interp_nil_option/nil_option_eq.spl`.

## Verification
- `SIMPLE_EXECUTION_MODE=interpret simple run test/05_perf/db/db_smf_workload.spl`
  → `RESULT|db_ram_insert100|<us>|50` (the `==50` oracle passes; previously panicked).
- Default JIT mode: same RESULT row.
- Fixture passes interpreter + JIT; nil/Some/Result/int/str vs nil all behave;
  `cargo test -p simple-compiler --lib ops::` 34/34.

## Status
FIXED 2026-06-14 — interpreter `==`/`!=`/`is` now bridge the `nil` literal and
`Option::None`. db RAM-insert workload runs in interpreter/script mode.

## Verification 2026-11-25 (P1 ledger sweep, Windows worktree) — FIXED stands

Re-probed the confirmed root cause (interpreter `==`/`!=` bridging the `nil`
literal and `Option::None`) on the pinned tracked binary (`bin/simple.exe`,
38,403,072 B, Rust seed v1.0.0-rc.1) with a `fn maybe(v: i64) -> i64?` that
returns `nil` on one path:

- `maybe(-1) != nil` → `false` (returned None compares nil-like — the filed
  defect would have printed `true` and then panicked on `.unwrap()`)
- `maybe(5) != nil` → `true`

The `db_bench_driver.spl` full re-run was not repeated (it rewrites
`doc/09_report`/`doc/10_metrics` perf baselines as a side effect); the
nil/None bridge it depended on is confirmed directly above. The 2026-06-14
FIXED verdict and 2026-09-13 closure stand.
