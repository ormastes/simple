# Self-hosted native: a function without a return type that ends in a call returns nothing

- Status: open. Severity: P1. Date: 2026-12-30.
- Related: `native_untyped_return_fn_drops_tail_value_2026-09-13`,
  `native_undeclared_return_tuple_shifted_2026-12-24`

## Program

```simple
struct Doc:
    a: i64
    b: i64

fn mk():
    Doc(a: 7, b: 9)

fn use_doc(d: Doc) -> i64:
    d.b

fn main():
    print "{use_doc(mk())}"
```

The interpreter prints 9. The LLVM IR of release `b075b1efd4d` has
`define void @mk`, which frees the record, and then `use_doc(ptr null)`.
Nothing is reported.

| Use of the result, all in one module | Release tip |
| --- | --- |
| argument, also through `val d = mk()` | null, silent |
| `return mk()` from a function with `-> Doc`, list element | null or 0, silent |
| `val d: Doc = mk()` then `d.b` | reads an undefined pointer, silent |
| `mk().b`, `val d = mk()` then `d.b` | build error E-FIELD-UNKNOWN-RECEIVER since `cc9f1b67585` |

The same holds when the last expression is a call of another function or a method
(`"x".trim()`), or an `if` with such arms. An imported function was not tried.

## What is meant

The type is inferred. `doc/07_guide/language/type_system.md`, "Function Return
Inference", says so, and so does the owner decision of 2026-11-06 in the first
related record: infer from the last expression; if that is not possible return
`Any` with W-RET-INFER-001, never a silent Unit. `coding_style.md` ("No return
type = void") shows a function that ends in `print`, which fits inference.

## Cause

`tail_value_return_type_v1` in
`src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` returns no
type for a call, a method call, `if` and `match`, because they may be procedures.
`infer_untyped_return_type` then uses Unit. A constructor is a call there.

## Repair

Not a small change: the return type of the called function is needed before its
body is lowered, for imported functions too, and Unit must stay for a real
procedure. A constructor of a record of the same module could be typed alone.
Until then write the return type. As a guard, using the value of a function whose
type is Unit should be a build error.

## Not shown

Read from LLVM IR; not run with a self-hosted compiler. That this explains the
failures in simple-ide and simple-caret-suite is likely but was not checked there.
