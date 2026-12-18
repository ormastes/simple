# JIT: an array bound through an `if` expression aliases its source

- **Filed-on:** 2026-12-01
- **Area:** compiler / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P1
- **Status:** FIXED (2026-12-18, `lane6_seed_w2`, `windows-x86_64`) — Rust `lowering_stmt.rs` `hir_expr_is_place` + `copy_control_flow_array_place` (covering `Let`, `FieldAccess`, and `Local`/`Global` `HirStmt::Assign` through control-flow wrappers) + pure-Simple `mir_lowering_stmts.spl` verified; `array_move_tests` 30/30 PASS and rebuilt `debug/simple.exe` `jit_if_expr_array_value_semantics_spec.spl` 2/2 + `jit_if_expr_array_prevention_spec.spl` 2/2 PASS.

## Symptom

`var m: [i64] = if cond: xs else: ys` followed by `m.push(v)` also grows `xs`
under `simple run`. A direct initialiser, `var m: [i64] = xs`, copies as value
semantics require. The spec runner (`simple test`) copies in both forms, so a
spec does not catch it.

Found in `js_string_concat` (PR #13385): the checkpoint array of the left
operand grew from 3 to 5 entries after two concatenations, and the second
result read a checkpoint the first one had written
(`unit_at(c2, 48)` returned 110, expected 104).

## Minimal reproduction

```simple
struct Box:
    items: [i64]

fn via_param(b: Box) -> i64:
    var m: [i64] = b.items
    m.push(9)
    m.len()

fn via_param_if(b: Box) -> i64:
    var m: [i64] = if b.items.len() > 0: b.items else: []
    m.push(9)
    m.len()

fn main():
    val b1 = Box(items: [1, 2])
    var m1: [i64] = b1.items
    m1.push(9)
    print "local struct field: field={b1.items.len()} copy={m1.len()}"
    val b2 = Box(items: [1, 2])
    val n2 = via_param(b2)
    print "param struct field: field={b2.items.len()} copy={n2}"
    val b3 = Box(items: [1, 2])
    val n3 = via_param_if(b3)
    print "param field via if-expr: field={b3.items.len()} copy={n3}"
    var xs: [i64] = [1, 2]
    var zs: [i64] = [5]
    var m4: [i64] = if xs.len() > 0: xs else: zs
    m4.push(9)
    print "local via if-expr: xs={xs.len()} copy={m4.len()}"
```

`simple run` (JIT, no interpreter fallback) prints:

```
local struct field: field=2 copy=3
param struct field: field=2 copy=3
param field via if-expr: field=3 copy=3
local via if-expr: xs=3 copy=3
```

Expected `field=2` and `xs=2` on the last two lines.

The same two `if`-expression cases as spec examples under `simple test` pass
(2 executed, 2 passed): there the source keeps length 2.

## Scope

- Reproduced with plain locals and with a struct field read through a
  parameter. Both need the `if` expression; the direct forms copy.
- Only `[i64]` and `push` were tried. Other element types, other mutating
  methods, `match` expressions and the self-hosted compiler were not tried.
- The closed records `chained_method_on_param_aliases_caller_argument_2026-09-05.md`
  and `aliased_array_mut_param_mutation_lost_interpreter_2026-08-06.md`
  describe other shapes.

## Workaround in tree

`src/lib/common/js/types/js_string.spl`, `js_string_concat`: the result's
array is initialised directly from `a.marks` (a direct initialiser copies), never bound through an
`if` expression. Remove the comment there when this is fixed.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `fixed` (verified on Windows x86_64 against `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`, rebuilt `debug/simple.exe` `sha256:1960f3a9662dc32d05ef6ea730834582cb2d1d671f555c90d6f7259f2705d572`).
- **Residual fix:** `HirStmt::Assign` local/global reassignments (`buf = if cond: box_val.items else: [9]`) still aliased in JIT because `stored_array_copy.rs` only tracks direct places (`Local`/`FieldAccess`/`Index`). Added `copy_control_flow_array_place` in `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` and `reassign_field_if`/`reassign_fresh_if` tests in `src/compiler_rust/compiler/src/mir/lower/tests/array_move_tests.rs`.
- `cargo test -p simple-compiler --lib array_move_tests`: `30 passed; 0 failed`.
- `cargo test -p simple-compiler --lib stored_array_`: `105 passed; 0 failed; 2 ignored`.
- `test/01_unit/compiler/mir/jit_if_expr_array_value_semantics_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, interpreter + `--mode=jit`).
- `test/01_unit/compiler/mir/jit_if_expr_array_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, interpreter + `--mode=jit`).
