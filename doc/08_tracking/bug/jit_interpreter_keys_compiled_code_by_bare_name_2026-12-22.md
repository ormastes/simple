# JIT interpreter keys compiled code by a function's bare name

**Status:** verification_pending (P3)
**Date:** 2026-12-22

`_jit_dispatch_step` and `try_jit_compile` in `src/compiler/70.backend/backend/jit_interpreter.spl` use `fn_.name` for the call counter, `jit_compiled`, `jit_failed`, `jit_ret_kinds` and the call into compiled code. A method has the same bare name as a free function (`get` for both `P.get` and `get`). Once the free `get` is compiled, a call to the method `get` can run the free function's code.

Found by reading the source while fixing `stage2_interp_free_fn_same_name_as_method_calls_method_2026-12-22`. **Not reproduced:** on the Rust seed the JIT backend rejects every function (`Soft JIT backend cannot compile raw serialized MIR payload`), so nothing is ever compiled there. It needs a self-hosted compiler:

```simple
fn get(a: i64) -> i64:
    a * 2

class P:
    n: i64
    fn get(a: i64) -> i64:
        self.n + a * 1000

fn main():
    val p = P(n: 7)
    var t = 0
    for i in 0..200:
        t = t + get(1)
    print "{t} {p.get(1)}"
```

Expected: `400 1007`.

**Partial update (2026-12-24):** `try_jit_compile`, `_jit_dispatch_step`, and `call_hir_function` in
`src/compiler/70.backend/backend/jit_interpreter.spl` now bypass bare-name JIT state for methods and static methods
(`fn_.is_method or fn_.is_static`), interpreting them directly (and returning `Err` from `try_jit_compile` in `AlwaysJit`
mode). Verified by `test/01_unit/compiler/backend/jit_interpreter_method_bare_name_spec.spl` using a compiled free
`get` sentinel. Kept `OPEN` pending self-hosted MIR-JIT verification and qualified naming for cross-module free
functions / JIT-compiled methods.
