# Seed interpreter returns nil for i64/bool results of untyped-return functions (2026-12-09)

- **ID:** `interp_fast_fn_untyped_return_nil_2026-12-09`
- **Severity:** P2 (wrong value, silently: absence where a real int is owed)
- **Status:** fixed (seed source; needs a seed redeploy to reach `bin/local/simple`)
- **Layer:** `src/compiler_rust/compiler/src/interpreter_call/core/fast_fn.rs` (`classify_return_ty`, `call_fn`)
- **Found by:** the untyped `+=` / class `get` lane (Fable probes `fbr-get2/pgl`, `fbr-f2i/q1`)

## Symptom

On the Rust seed's tree-walking interpreter (`SIMPLE_EXECUTION_MODE=interpret`,
which `bin/simple test` forces for every spec), a function with no declared
return type returns nil whenever its body is i64/bool-only:

```
fn untr(a: i64, b):
    a + b          # untr(3, 4) -> nil on the interpreter, 7 on JIT / Cranelift / LLVM
fn ident(k):
    k              # ts[ident(2)] -> "cannot index array with type `nil`"
```

Explicit `return a * 2`, `val z = 7; z`, `a > 3` and an `if/else` tail all
came back nil. f64, text, array, struct and Optional bodies were right.
`fn typed_caller(x: i64) -> i64: return ident(x) + 1` returned 1 (nil + 1).

## Cause

`fast_fn.rs` compiles i64/bool-only bodies (untyped params accepted as
`AnyScalar`) into a slot VM. Its return classifier mapped an undeclared
return type (`None`) to "unit", and `call_fn` replaces every value of a unit
function with `FastVal::Unit` (nil). Bodies with an f64/text/struct value are
not fast-path eligible, which is why only int/bool results were lost.

## Fix

A third return kind, `FastRet::Undeclared`, mirrors `execute_function_body`:
the body is compiled with its tail value, the `return` / tail value comes back
as-is, and a body that produces none (a procedure, a bare `return`) yields
unit as before. Declared unit still drops the tail; declared `-> i64`/`-> bool`
still requires a value on every path. The pure-i64 executor is unaffected: it
admits only functions declared `-> i64` with every callee also pure i64.

## Truth table (fixture `test/fixtures/interp_untyped_return/untyped_return_shapes.spl`)

Seeds: base `6626b24708d` release build (sha256 `7dc7dd87181d3e92…`), head
this commit's release build (`eeebbed2255ad8ee…`), both without `llvm`; the
LLVM lane used an existing llvm-featured seed (`3d76d26bb4102780…`, Fable's
`fbr-get2/simple-mir`), since this change touches no codegen.

| row | interp base | interp head | JIT | Cranelift native | LLVM native |
|---|---|---|---|---|---|
| `untr(3, 4)` (i64, untyped param) | nil | 7 | 7 | 7 | 7 |
| `ts[ident(2)]` | error: index with `nil` | e2 | e2 | e2 | e2 |
| `fn(): 5` / `val z = 7; z` | nil / nil | 5 / 7 | 5 / 7 | 5 / 7 | 5 / 7 |
| `return a * 2` | nil | 42 | 42 | 42 | 42 |
| `a > 3` (bool) | nil nil | true false | true false | true false | true false |
| `if/else` tail | nil | 6 | 6 | 6 | 6 |
| f64 `2.5` / `x * 2.0` | 2.5 / 3.0 | same | same | same | same |
| text `"hi"` | hi | hi | hi | hi | hi |
| struct `Pt(1, 2)` | 1,2 | 1,2 | 1,2 | 1,2 | 1,2 |
| Optional `Some(4)` / `None` | 4 / -1 | same | same | same | same |
| `typed_caller(41)` = `ident(x) + 1` | 1 | 42 | 42 | 42 | 42 |
| procedure / bare `return` | ok | ok | ok | ok | ok |
| `ident(2.5)`, `ident("hi")`, `ident(Pt)`, `ident(Some(4))`, `untr(3, 2.5)` | right (fast VM declines) | right | right | not run | not run |

Self-hosted Stage 2 (`07f901c64313…`, an existing aarch64 lexer-intern
build) does not run this fixture at all: HIR rejects it with "untyped
function returns a value: function 'maybe' … add '-> T'". So the self-hosted
lane is strict, not nil-returning; only the seed interpreter was wrong.

## Evidence

- Rust (`cargo test --lib -p simple-compiler fast_fn`): with the classifier
  forced back to the old mapping (`None => Unit`) 3 of the 5 new tests FAIL
  (`fast_fn_undeclared_return_keeps_tail_int`,
  `..._keeps_explicit_return_and_bool`, `fast_fn_typed_caller_sees_undeclared_callee_value`);
  with the fix all 9 fast_fn tests pass. The unit-shaped negatives
  (`..._without_value_yields_unit`, `fast_fn_declared_unit_still_drops_tail_value`)
  pass both ways, as they should.
- SSpec `test/01_unit/compiler/interp_untyped_return_value_spec.spl`
  (`SIMPLE_BIN` = seed under test): base 2/3 (interpreter scalar scenario
  fails), head 3/3.
- Full `cargo test --lib -p simple-compiler` (no llvm): base 9 failed, head 10
  failed; the name sets differ only by
  `sffi_string::tests::string_eq_does_not_leak_a_runtime_string_per_call`, an
  RSS-measured test ("pre-fix mechanism grew RSS by 0 MB") that passes 3 of 3
  run alone on head.
- `bin/local/simple` (Dec 7 deployed seed) still returns nil until a seed
  redeploy.
