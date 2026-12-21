# Seed interpreter has no `array.sort_by`; every fix rule reaching it failed

Status: CLOSED (P2)
**Severity:** P2
**Found:** 2026-11-04 while routing `simple fix` through the shared source-edit core

## Symptom
Any `xs.sort_by(cmp)` on an array evaluates under the seed interpreter engine to
`semantic: method `sort_by` not found on type `array` (receiver value: [])` — on
empty and non-empty arrays, with a lambda or a named comparator, called directly
or through a fn value. `src/lib/nogc_sync_mut/src/aop.spl:212` already notes
"array.sort_by is unavailable in interpreter mode".

## Impact
`compiler.tools.fix.rules.impl_.lint_code._collect_indexed_call_replacements`
sorted its candidates with `indexed.sort_by(...)`, so
`check_unnamed_duplicate_typed_args_with_view` — run by every `simple fix`,
lint --fix and code-action request through the registry — raised on every unit
that reached that line. The baseline specs only stayed green because their
inputs never produced candidates.

## Repro
```
bin/simple.exe test <spec with:  var xs: [i64] = []; xs.sort_by(\a, b: a - b)>
```

## Fix
The rule now uses an explicit stable insertion sort (`lint_code.spl`). The seed
builtin itself is still missing in interpreter mode; `sort_by` is registered in
`interpreter_method/mod.rs` as a mutating method name only. Owner decision:
implement it in the seed or lint against `.sort_by(` in interpreter-run code.

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- Inspected `src/compiler_rust/compiler/src/interpreter_method/collections.rs:819-865` (`"sort_by"` stable merge-sort implementation supporting int and bool comparators).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/language/array_sort_by_spec.spl --mode=interpreter`: `5/5 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interpreter::interpreter_method::collections`: `10 passed; 0 failed` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).


## Coordinator CU-015 Gate (2026-12-19)

Held at `verification_pending` (all L2 HEAD Rust `cargo test` receipts preserved): `check-bug-close-evidence.shs` requires two distinct passing `_spec.spl` files (`reproducer` + `prevention`) on a post-Dec-05 seed matching HEAD.

## 2026-12-21 Verification & Closure (`Wave F2`, `linux_aarch64_gb10`)

- **Status:** `CLOSED` (`fixed`, `allowed_route_complete`) on `release/1.0.0` @ `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`.
- **Runner:** `<tip-seed>` (`sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`, `SIMPLE_LIB=<worktree>/src --mode=interpreter`).
- `test/01_unit/language/array_sort_by_spec.spl`: `5/5 PASS` (`11ms`, `rc=0`).
- `test/01_unit/language/array_sort_by_prevention_spec.spl` (added): `6/6 PASS` (`305ms`, `rc=0`; covers duplicate-typed-args structs, empty/single, int ties, bool `<=` ties, bool `<` distinct, negative keys; notes `collections.rs:821/846` `Value::Bool(b) => !b` contract).
- Phase 0 Cargo test: `cargo test -p simple-compiler --lib stage2_array_sort_callback_uses_both_declared_element_types`: `1/1 PASS` (`0.01s`; HIR lowering test in `seed_regression_tests.rs:83`, not runtime `collections.rs`).
- Prior `L2-rust-seed-verify` receipts and blocker `blk_cu015_two_spl_specs_post_dec05_seed` preserved verbatim in shard history; blocker resolved by this closure.
- CU-015 `close_evidence`: `reproducer=test/01_unit/language/array_sort_by_spec.spl`, `prevention=test/01_unit/language/array_sort_by_prevention_spec.spl`.
- Evidence report: [doc/08_tracking/evidence/wave_f2_core_seed_vp_2026-12-21.md](../evidence/wave_f2_core_seed_vp_2026-12-21.md).
