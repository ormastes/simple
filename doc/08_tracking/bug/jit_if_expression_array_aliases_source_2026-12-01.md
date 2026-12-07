# JIT: an array bound through an `if` expression aliases its source

- **Filed-on:** 2026-12-01
- **Area:** compiler / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P1
- **Status:** Fix implemented, verification pending (Rust `lowering_stmt.rs` `hir_expr_is_place` + pure-Simple `mir_lowering_stmts.spl` `mir_expr_kind_may_alias_place` fixed; `cargo test -p simple-compiler array_move_tests` 29/29 PASS and rebuilt `target/debug/simple` `jit_if_expr_array_value_semantics_spec.spl` 2/2 PASS; awaiting fresh seed deploy in `bin/local/simple`).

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
