# Interpreter: a function with no return annotation returns nil for an int result

Status: OPEN, P2 (db row `BUG-INTERP-UNANNOTATED-RETURN-INT-RESULT-NIL-20261209`).
Found 2026-12-09 while checking the review note on #15721 that
`ts.get(f(8))` with `fn f(k): k` answers nil on the interpreter and `e8` on
the compiled lanes.

```simple
fn dbl(x: i64):
    x * 2

fn idt(x: i64):
    x

fn f(k):
    k

fn main():
    print "dbl={dbl(4)} idt={idt(8)} f={f(8)} ftext={f("s")}"
# interpreter (seed 5cb28930357): dbl=nil idt=nil f=nil ftext=s
# JIT:                            dbl=8 idt=8 f=8 ftext=s
```

## Which lane is wrong

The interpreter. `doc/07_guide/language/type_system.md` § Function Return
Inference: `fn double(x: i64): x * 2` has its return type inferred as i64
from the final expression. The compiled lanes do that. The interpreter
returns the value for a text result (`ftext=s`) but nil for an int result,
whether the parameter is typed or not, so this is not about the untyped
parameter and not about `.get`: `ts.get(f(8))` is `ts.get(nil)`, which
answers None, and `ts[f(8)]` stops with `cannot index array with type nil`.
(`syntax.md`'s "No return type = void" example has a `print` as its final
expression, which is consistent with inference.)

Not fixed here: the fix belongs to the seed interpreter's call/return path,
outside the MIR lowering changed by the untyped `op=` / erased-receiver
`get` work.
