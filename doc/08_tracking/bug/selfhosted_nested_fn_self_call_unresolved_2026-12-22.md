# Self-hosted compiler: a nested function cannot call itself

**Status:** OPEN (P2)
**Date:** 2026-12-22

```simple
fn main():
    fn fact(n: i64) -> i64:
        if n <= 1:
            return 1
        n * fact(n - 1)
    print("{fact(5)}")
```

`simple run` on the seed prints `120`. The self-hosted compiler refuses the program:

```
HIR lowering error: unresolved name: fact at rec.spl:5:13
```

It also stops `test/01_unit/lib/common/immut/persistent_sorted_map_spec.spl` (nested `llrb_height`, lines 594-600) from compiling there.

## Measured on

- rc.78 `simple-runtime` (pure-Simple Stage 2), sha256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, source `780272508af9a753f63165f34ea8ac3493682e04`, linux aarch64.
- Rust seed sha256 `cd0ff39649dd6eced845d320c41dab1f1576b504d8197a066f65cac1ee3b503b`, source `e5b03157716`.

## Likely cause (read from the source, not proven by a fix)

`src/compiler/10.frontend/core/parser_stmts.spl` parses `fn NAME(...)` in statement position as `val NAME = <lambda>`, so the name is not in scope while the lambda body is lowered. Declaring the name earlier is not enough on its own: the closure would capture its own value before that value exists, so the self-reference also needs a lowering.

The seed's JIT has the same gap and falls back to the interpreter, with a log line saying so.
