# Stage 2 interpreter: a free function call runs a method with the same name

**Status:** OPEN (P2)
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
