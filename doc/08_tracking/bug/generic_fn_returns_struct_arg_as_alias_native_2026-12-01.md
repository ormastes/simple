# Generic fn returning its struct argument returns an alias (seed native)

- **Status:** open
- **Found:** 2026-12-01, while working on
  `native_struct_arg_per_call_leak_2026-12-01.md` (Part 2)
- **Lane:** Rust seed, `compile --native` (cranelift), default and
  `--opt-level aggressive`
- **Severity:** value-semantics violation (silent wrong result)

## Reproducer

```simple
struct Memo:
    length: i64

fn gen<T>(x: T) -> T:
    x

fn concrete(x: Memo) -> Memo:
    x

fn main():
    var a = Memo(length: 1)
    val g = gen(a)
    val c = concrete(a)
    a.length = 11
    print "gen.length={g.length} concrete.length={c.length} a.length={a.length}"
```

Expected: `gen.length=1 concrete.length=1 a.length=11`

Actual (seed base `2b4cc792de4`, and with the free-on-exit change on top):
`gen.length=11 concrete.length=1 a.length=11`

`g` shares storage with `a`. The concrete function copies; the generic one
does not.

## Where to look

The site-J entry copy, `copy_param_if_value_type`
(`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`), copies only when
`type_value_kinds` names the parameter's type as a value type. A parameter
typed `T` does not resolve to `Memo` there, so no copy is made and `return x`
hands back the caller's pointer. Not yet confirmed whether the seed lowers one
erased body for `gen` or a per-instantiation body that still carries `T`.

## Not the fix

Copying every generic-typed parameter unconditionally would reintroduce the
per-call allocation that the leak record removed. The copy belongs to the
instantiation where `T` is known to be a value struct.
