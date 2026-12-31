# Native: some ways to use a function as a value are refused

Status: open (2026-12-31). P2: a compile or link error, no wrong value. The interpreter runs
every program here. Seen natively with LLVM on Windows x86_64 and Linux x86_64, release
fdbc96e7088 run by the seed. The programs with an imported function give the same messages
after 1e43d3793a1; the variants in one module ran on Windows, before it, only.

`k` and `twice` are `fn(n: f64) -> f64`.

| program | message | right today |
|---|---|---|
| `val f = k`, `k` imported and declared without `->`, with or without a value | `indirect callable lacks a proven function signature` | the same in one module; `val f: fn(f64) -> f64 = k` |
| `val f = if c: twice else: k` | `indirect callable lacks a proven function signature` | with the type written at `f` |
| `var hook = k` in a module, then `hook(3.5)` | `indirect callable lacks a proven function signature` | `var hook: fn(f64) -> f64 = k` |
| `fn run(f = k)`, then `f(3.5)` in it | `dynamic callable requires proven arity before indirect emission` | `f: fn(f64) -> f64 = k` |
| `val f = Calc.twice`, a static method | `undefined variable Calc` | the direct call `Calc.twice(1.5)` |
| `extern fn rt_math_sqrt(x: f64) -> f64`, then `val f = rt_math_sqrt` | link error, undefined `__simple_local_rt_math_sqrt` | the direct call |

Except for the first row, one module is enough. The extern fails the same when it is imported
from another module.

Cause of the link error, by reading: the name of an extern used as a value goes through the
rename that a local function with a runtime name gets (`mir_call_ownership.spl`). For the
others the value has no written type, and the lowering does not take it from the function.
Which step loses it was not examined.

Workaround: write the type of the value. For a static method or an extern, wrap the call in a
function and name that; the wrapper itself was not run.

Related:

- `native_module_function_value_bound_in_body_not_callable_2026-12-25`: the same message for a
  lambda in a module value.
- `imported_untyped_callable_surface_param_types_nil_2026-11-12` (closed): an imported function
  without `->` has no parameter types on its symbol. It names free functions without `->` as not
  covered by its repair, so the first row may be a reason to open it again.
- `jit_extern_fn_as_value_still_miscompiles_2026-08-08` (fixed): the JIT of the Rust seed, which
  now refuses an extern named as a value and runs the program in the interpreter. The extern row
  here is the LLVM backend written in Simple.
- `extern_shadow_blocks_imported_fn_value_2026-11-20`: the native build of the Rust seed, where an
  `extern fn` of the same name hides an imported function. The program here has one function of
  that name only.
