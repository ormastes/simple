# Stage 2 interpreter: a free function call runs a method with the same name

**Status:** CLOSED (P2) 2026-12-23: verified on a Stage 2 that has the fix, see [the evidence](../evidence/bugclose_c2_2026-12-23.md)
**Date:** 2026-12-22

## Symptom

```simple
class P:
    n: i64
    me add(v: i64):
        self.n = self.n + v

fn add(mut xs: [i64], v: i64):
    xs.push(v)

fn main():
    var a = [1, 2]
    add(a, 5)
    print a
```

- Rust seed `run`: `[1, 2, 5]`
- Stage 2 `run`: `field access on non-struct value at collide.spl:4:18`, exit 1. Line 4 is the body of `P.add`, so the free call `add(a, 5)` ran the method.

No `P` value is ever created. The class only has to exist in the file.

## Variants on Stage 2

| change | result |
|---|---|
| as above | fails |
| free `fn add(xs, v) -> i64` without `mut`, method is a plain `fn` | fails the same way (the seed prints 7) |
| method renamed to `addm` | `[1, 2, 5]` |
| class removed | `[1, 2, 5]` |

So `mut` is not needed; the shared name is the trigger.

## Measured on

Stage 2 sha256 `96b20877db57c5a96084907d8a8d8fc883313f2768f7d812bd3c139cbb646d34`, built from `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`, linux x86_64.

## Possible cause (not proven)

`interp_build_module_index` in `src/compiler/70.backend/backend/interpreter_calls.spl` fills `fn_index[pf.name] = pf` for every function of the module. If methods are in `m.functions` under their bare name, the later one replaces the free function.

## Root cause (2026-12-22)

HIR lowering stores every function of a module in `HirModule.functions`, and a method or `static fn` keeps its bare name there (`add`, with `is_method` or `is_static` set; the symbol is `p.P::add`). `interp_build_module_index` wrote all of them into `fn_by_name`, and the method came last.

The same bare-name rule was used in seven other places: the scan `resolve_function_by_name` uses without an index, the provider table `fn_owner`, the two lookups for the entry function, the module globals, and the globals and `main` lookup of the JIT interpreter. So these failed too:

| program | before |
|---|---|
| `static fn make` beside free `make` | the static ran |
| trait default method beside a free function | the method ran |
| free function passed as a value | the method ran |
| imported free function whose module has such a method | the method ran |
| method named `main` | JIT entry ran it instead of the free `main` |

## Fix

A method or static no longer answers a bare name in any of those places. Methods are still found by receiver through `method_by_key` and by symbol id. The seed also rejects a bare call that only a method could answer (`error[E1002]: function mk not found`).

Spec: `test/01_unit/compiler/backend/interpreter_free_fn_method_name_collision_spec.spl`, 2 of 11 pass before, 11 of 11 after. Evidence is P1-seed: the Rust seed ran the interpreter's `.spl` sources. A rebuilt Stage 2 has not run the program above.

Still open: `jit_interpreter_keys_compiled_code_by_bare_name_2026-12-22.md`.
