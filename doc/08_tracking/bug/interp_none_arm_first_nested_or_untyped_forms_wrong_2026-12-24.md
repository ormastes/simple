# Interpreter: a None arm written first is still wrong in nested, or-, untyped and bare-value forms

**Status:** CLOSED (Fixed 2026-12-25 on `release/1.0.0` by Lane F3; verified in `test/01_unit/compiler/backend/interpreter_none_arm_first_nested_repro_spec.spl` and `test/01_unit/compiler/backend/interpreter_none_arm_first_nested_prevention_spec.spl`)

PR 20488 repaired a bare `case None` over a present option. These forms are left. In all six the
self-hosted interpreter should take the `Some` arm, as the seed interpreter does.

| `match` with the `None` arm first | Interpreter | Expected and seed interpreter |
|---|---|---|
| `case None \| nil` over `Some(4)` | "none", silent | "some" |
| `case (None, y)` over `(Some(1), 2)` | "none", silent | "some" |
| `fn f(p)` without a type, `f(5)`, `case None` | "none", silent | "some" |
| `case Some(None)` before `case Some(Some(x))` over `Some(Some(4))` | "some-none", silent | "some-some" |
| `val q: i64? = 5`, `case None` | stops: "no match arm matched" | "some" |
| `case None if g`, `g` true, over `Some(4)` | refused in lowering with E-NARROW-001; past that error, stops: "match pattern kind not implemented" | "some" |

Each program prints or returns the answer of `main`; the wrong arm is the first one.

```simple
# 1. None | nil
fn main() -> text:
    val p = Some(4)
    match p:
        case None | nil: "none"
        case Some(x): "some"

# 2. inside a tuple
fn main() -> text:
    val p = (Some(1), 2)
    match p:
        case (None, y): "none"
        case (Some(x), y): "some"

# 3. a bare value in an untyped parameter
fn f(p) -> text:
    match p:
        case None: "none"
        case Some(x): "some"
fn main() -> text:
    f(5)

# 4. Some(None) first
fn main() -> text:
    val p = Some(Some(4))
    match p:
        case Some(None): "some-none"
        case Some(Some(x)): "some-some"
        case None: "none"

# 5. a bare value in a declared optional
fn main() -> text:
    val q: i64? = 5
    match q:
        case None: "none"
        case Some(x): "some"

# 6. a guard on the None arm
fn main() -> text:
    val p = Some(4)
    val g = true
    match p:
        case None if g: "none"
        case Some(x): "some"
        case _: "other"
```

Known cause of the bare form: `lower_pattern` gives a `None` pattern over a value without a declared
option type as a binding named `None`, which takes every value; `eval_match` skips it only when it is
the whole arm. That the nested forms share this cause is not verified.

## Evidence

2026-12-24, release 57f319b9f61: the interpreter's source run by the seed (bin/local/simple, 58,280,120
bytes, 2026-12-16), each program through `interpret_hir_module`; the seed column is the same `match`
run directly in a spec. The seed's default `run` differs on `Some(None)`: it answers
"some-none", and "some-some" with `SIMPLE_EXECUTION_MODE=interpret` (same program, same binary).
No compiled interpreter was run.
