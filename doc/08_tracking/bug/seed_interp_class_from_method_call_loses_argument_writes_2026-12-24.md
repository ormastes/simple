# Seed interpreter: a class object returned by a method call loses what its method writes into an argument

**Status:** CLOSED (2026-12-27, verified on fresh release/1.0.0 Rust seed 05ac1480c927 at f6ed6be52b3)

```simple
class Ring:
    n: i64

class Pairs:
    r: Ring

impl Pairs:
    fn ring() -> Ring:
        self.r

impl Ring:
    fn fill(out: [i64]):
        out[0] = 7
    fn fill_mut(mut out: [i64]):
        out[0] = 7

fn main():
    val p = Pairs(r: Ring(n: 1))
    val r = p.ring()
    var a = [0]
    var b = [0]
    var c = [0]
    r.fill(a)
    p.ring().fill(b)
    p.ring().fill_mut(c)
    print "{a[0]} {b[0]} {c[0]}"
```

| Lane | Output |
|---|---|
| `--mode=interpreter` | `7 0 0` |
| `--mode=jit` | `7 7 7` |

No error and no warning in either lane.

## Exactly when

Lost in the interpreter, kept by the JIT:
- the receiver is a **class** object and is the result of a **method** call, whether that is a `fn`, a `me` or a
  static method, and whether the object is stored or newly made;
- the called method is a `fn` or a `me` method, its parameter with or without `mut`;
- the argument is an array (`[i64]`, `[u8]`; a store at an index and `push`), a `Dict`, or a struct holding an array;
- the call is a statement of its own, or stands on the right side of `val x = ..`.

Not lost: the receiver is a name, a field (`p.r.fill(b)`), an element (`p.all[0].fill(b)`) or the result of a free
function (`make().fill(b)`); the receiver is a **struct**; the argument is a class object; the call is part of an
`if` condition.

This is not the rule that only `mut` parameters write back: `mut` changes nothing here, and a parameter without
`mut` writes back in every form that is not lost.

## Cause (read in the source of release/1.0.0 at eb04ed70907, no changed seed was built)

`handle_method_call_with_self_update` in `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs` has a
branch for a receiver that is itself a method call. The repair of
`bytebuffer_struct_param_mutation_not_persisted_2026-09-01` runs the outer call in the caller's variables, but only
`if let Value::Object { .. } = &inner_result`. A class object is a `Value::ClassInstance`. It goes to the fallback
below, which calls `call_method_on_value_with_args` on a clone of the variables and throws the clone away. The
comment there says these receivers "have no reference-typed caller storage to write back into"; the arguments do.

## Where it was met

The TCP code of ormastes/simple-os: `self.recv_ring().copy_to(0, buffer, at, count)` left the reader's buffer
unchanged, in a spec run by the interpreter. The code there names the object first; the compiled kernel was right.

## Evidence

2026-12-24, linux aarch64: seed bin/local/simple, build-commit 380c1296513, 58,280,120 bytes, 2026-12-16. All forms
above were run in both modes. A seed built from today's source was not run; the branch quoted is the same there.

## Resolution (2026-12-27)

Added a `Value::ClassInstance` branch next to `Value::Object` in `handle_method_call_with_self_update` (`src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs`) that dispatches through `find_and_exec_method` / `GLOBAL_IMPL_METHODS` directly on the caller's live `env`.
- Reproducer: `test/01_unit/compiler/95.interp/interpreter/class_from_method_call_arg_write_repro_spec.spl` (PASS in interpreter & Cranelift JIT)
- Prevention: `test/01_unit/compiler/95.interp/interpreter/class_from_method_call_arg_write_prevention_spec.spl` (PASS in interpreter & Cranelift JIT)
