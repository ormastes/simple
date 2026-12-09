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
- **Miss-path cost is linear in the owners (open).** Each owner is one
  `rt_struct_check_type` call (read lock + hash probe) on every erased call
  that misses, e.g. every `.get` on an untyped array. Owners are every class
  of the unit declaring the method, including ones only reachable through an
  imported module's closure (12 `*Table.get` owners for one
  `use std.db.dbfs_engine.schema.{InodeKey}`). Fable review of 92b000ef279,
  10M untyped array `.get`, native Cranelift: 8 owners 0.10 -> 0.20 s,
  32 owners 0.26 -> 0.60 s. The bounded form reads the id once
  (`rt_struct_type_id`) and compares inline; it needs a new runtime entry,
  which the rt dual-implementation ratchet rejects as C-only, so it waits on
  an owner decision (designed-C-only row, or a Rust lane). Typed allocation
  also registers every struct allocated in such a module.

Regression tests: `mir/lower/tests/erased_receiver_owner_dispatch.rs`,
`tests/seed_jit_untyped_assign_class_get.rs`,
`test/01_unit/bugs/untyped_assign_class_get_spec.spl`,
`test/01_unit/bugs/untyped_assign_class_get_repro_spec.spl`.
