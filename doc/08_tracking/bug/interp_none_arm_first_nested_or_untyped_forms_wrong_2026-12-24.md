# Interpreter: a None arm written first is still wrong in nested, or-, untyped and bare-value forms

**Status:** OPEN (P1: four of the six forms answer wrong without a report)

PR 20488 repaired a bare `case None` over a present option. These forms are left. In all six the
self-hosted interpreter should take the `Some` arm, as the seed does.

| `match` with the `None` arm first | Interpreter | Expected and seed |
|---|---|---|
| `case None \| nil` over `Some(4)` | "none", silent | "some" |
| `case (None, y)` over `(Some(1), 2)` | "none", silent | "some" |
| `fn f(p)` without a type, `f(5)`, `case None` | "none", silent | "some" |
| `case Some(None)` before `case Some(Some(x))` over `Some(Some(4))` | "some-none", silent | "some-some" |
| `val q: i64? = 5`, `case None` | stops: "no match arm matched" | "some" |
| `case None if g`, `g` true, over `Some(4)` | refused in lowering with E-NARROW-001; past that error, stops: "match pattern kind not implemented" | "some" |

```simple
fn main() -> text:
    val p = (Some(1), 2)
    match p:
        case (None, y): "none"      # taken
        case (Some(x), y): "some"   # expected
```

Known cause of the bare form: `lower_pattern` gives a `None` pattern over a value without a declared
option type as a binding named `None`, which takes every value; `eval_match` skips it only when it is
the whole arm. That the nested forms share this cause is not verified.

## Evidence

2026-12-24, release 57f319b9f61: the interpreter's source run by the seed (bin/local/simple, 58,280,120
bytes, 2026-12-16), each program through `interpret_hir_module`; the seed column is the same `match`
run directly in a spec. The post-merge review of PR 20488 reports "some-none" for the seed on
`Some(None)`; this run gave "some-some". No compiled interpreter was run.
