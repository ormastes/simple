# `.?` on `Some("")`: interpreter says present, JIT says absent

- **Date:** 2026-11-06
- **Status:** CLOSED (2026-12-16, VP Wave B) — Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12`
- **Severity:** P2 (engine divergence)

## Defect

0b3c5ae9e36 made the seed interpreter treat `Some("")` as present, per
`syntax_quick_reference.md:593-596`: an optional passes through unchanged, and a bare `""`
is absent. The JIT lane still reports `Some("")` as absent. Also inconsistent:

- `Ok("")` is reported absent.
- `val t: text? = ""` is absent in both lanes.

So presence currently depends on how the value is stored, not just on its type.

## Fix direction

Decide and document the rule for `text?` and `Result` presence, then make the JIT `.?`
lowering match the interpreter.

## 2026-12-08 Fix (`wait-verify`, awaiting seed rebuild)

- Updated `rt_is_present` across Rust (`src/compiler_rust/runtime/src/value/objects.rs`), C (`src/runtime/runtime_native.c`), and pure-Simple (`src/runtime/simple_core/core_string.spl`) so `Option::Some("")` remains present (`is_explicit_some`), `Result::Err(_)` is absent, and `Result::Ok(v)` delegates to `v` (making `Ok("")` / `Ok([])` absent, matching interpreter `Expr::ExistsCheck`).
- Documented the rule in `doc/07_guide/quick_reference/syntax_quick_reference.md`.
- Verified:
  - `cargo test -p simple-runtime --lib dotq_presence_matches_interpreter_exists_check_rule`: 1/1 PASS
  - `cargo test -p simple-compiler --lib test_jit_some_empty_text_and_ok_empty_text_presence`: 1/1 PASS
  - `cargo test -p simple-driver --test jit_bug_regression_tests`: `jit_some_empty_text_and_result_presence_match_interpreter` PASS
  - `test/01_unit/language/exists_check_some_empty_text_spec.spl` (`--mode=interpreter`): 3/3 PASS
  - `test/01_unit/compiler/jit_some_empty_text_presence_prevention_spec.spl` (`--mode=interpreter`): 2/2 PASS

## Verification (2026-12-16, VP Wave B)

- Verified on deployed canonical seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`linux-aarch64-seed-deployed`):
  - `test/01_unit/language/exists_check_some_empty_text_spec.spl` (`--mode=interpreter`): `3/3` PASS (`RC=0`)
  - `test/01_unit/compiler/jit_some_empty_text_presence_prevention_spec.spl` (`--mode=interpreter`): `2/2` PASS (`RC=0`)
  - `test/01_unit/compiler/interpreter/core_presence_payload_spec.spl` (`--mode=interpreter`): `6/6` PASS (`RC=0`)
  - `test/01_unit/compiler/interpreter/dotq_cross_engine_parity_spec.spl` (`--mode=interpreter`): `21/21` PASS (`RC=0`)
  - Live strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`) and interpreter parity probes match (`res=10000`)
  - `cargo test -p simple-runtime --lib dotq_presence_matches_interpreter_exists_check_rule`: `1/1` PASS
  - `cargo test -p simple-compiler --lib test_jit_some_empty_text_and_ok_empty_text_presence`: `1/1` PASS
  - `cargo test -p simple-driver --test jit_bug_regression_tests jit_some_empty_text_and_result_presence_match_interpreter`: `1/1` PASS
