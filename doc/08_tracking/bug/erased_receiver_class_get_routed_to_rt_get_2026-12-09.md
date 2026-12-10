# Compiled lanes: a class's own `get` through an untyped receiver answers `rt_get`

Status: FIXED 2026-12-09, P1 (db row `BUG-ERASED-RECEIVER-CLASS-GET-ROUTED-TO-RT-GET-20261209`).
Found 2026-12-09 by the Fable review of #15721 (probe `pi.spl`).

```simple
class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

fn ug(b, i: i64) -> i64:
    b.get(i)
# ug(Bag(base: 100), 3): interpreter 103; JIT, Cranelift native, LLVM native 3
```

A struct with the same method is right (203), and so is a class method with
another name (`fetch`).

## Root cause

`b` has no static type, so MIR finds no owner for `.get(i)` and the
erased-receiver fallback emits `rt_get(b, i)` (the backends did the same
through `is_bare_builtin_collection_method` before #15721). `rt_get` answers
for arrays, tuples, text and dicts only; a class object comes back as nil,
which the `-> i64` return decodes as 3. The struct case is right only
because a value-struct argument specializes the callee (`ug$__spec_0`, with
`b: Shelf`), so its call is static; a class argument keeps the one erased
body. `fetch` is right because no builtin claims that name, so the backend
binds the unit's only `fetch` owner.

## Fix

`mir/lower/lowering_expr_method.rs`: before the `rt_get` fallback, the
erased-receiver path tests the receiver against each class or struct of the
unit that declares an instance `get` of the same arity
(`rt_struct_check_type`, the runtime type test the class-pattern match on an
erased value already uses). A hit calls that owner's method with its declared
parameter types and boxes its declared return type into the tagged result;
a miss reaches `rt_get` as before. The decision is made in MIR from the HIR
signatures; no backend guesses.

Native lanes needed a second change. The native project pass qualifies every
`StructInit` owner to `{module}__Name`, and the allocation's runtime type id
is hashed from that qualified name, while the tested id was hashed from the
bare name, so every native type test missed. This also broke the existing
`match v: case Bag(..)` on an erased value (natives answered the `_` arm).
`qualify_native_struct_layouts` now qualifies the tested id the same way.

LLVM needed a third: it typed the allocation only once
`rt_struct_check_type` was declared in the module, and that i8-returning
runtime function is declared on its first call, so a class allocated in a
function compiled before the first type test stayed untyped (`erased(make(),
3)` answered 3; Fable probe `p6`). `codegen/llvm/functions/objects.rs` now also
accepts `rt_struct_alloc_typed`, which is pre-declared before any body
whenever the module references a type test.

## Limits

- The allocation is typed (`rt_struct_alloc_typed`) only in a module that
  contains a type test. An object built in another module is not registered,
  the test misses, and the call falls back to `rt_get` as before. The class
  pattern match has the same limit.
- Only `get` is covered on this path. The other bare builtin-collection
  names (`contains`, `remove`, `find`, `starts_with`, ...) on an erased class
  receiver still go to their runtime builtin (measured on the fixed seed:
  a class's own `contains` through an untyped receiver answers false on the
  JIT, true on the interpreter). Extending the chain needs each builtin's
  result representation fixed in MIR first.
- **Miss-path cost: bounded (owner 2026-12-09).** The chain reads
  `rt_struct_type_id(recv)` once (0 for anything that is not a typed
  struct), branches on 0 to the fallback, and compares the id inline with
  each owner. `rt_struct_type_id` reads the C-only struct type registry and
  is a designed-C-only row in the rt dual-implementation ratchet. Both
  backends type its result as `i64` (`build_vreg_types`, LLVM
  `functions.rs`); untyped, every inline compare became an `rt_native_eq`
  call (32-owner hit 1.69 s). 10M calls, native Cranelift, min of 12
  alternated runs, base `dd2cccdd74b`:

  | case | base | head |
  |---|---|---|
  | miss, 1 / 8 / 32 owners | 0.10 / 0.10 / 0.10 s | 0.12 / 0.13 / 0.13 s |
  | miss, std import closure (c0lib) | 0.10 s | 0.10 s |
  | hit, 32 owners, first / last | 0.29 / 0.29 s (wrong value) | 0.16 / 0.19 s |

  The miss path keeps one registry read per erased call (~2-3 ns); a typed
  receiver pays nothing. Typed allocation also registers every struct
  allocated in such a module.

Regression tests: `mir/lower/tests/erased_receiver_owner_dispatch.rs`,
`tests/seed_jit_untyped_assign_class_get.rs`,
`test/01_unit/bugs/untyped_assign_class_get_spec.spl`,
`test/01_unit/bugs/untyped_assign_class_get_repro_spec.spl`.
