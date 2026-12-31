# rc.91: a struct argument with a list and a dictionary is copied whole on every call

- **Id:** struct_param_deep_copied_per_call_when_entry_stored_2026-12-31
- **Severity:** P1: programs get slower with the size of their data; `ormastes/simple-engineering` runs about 6 times slower
- **Status:** verification_pending

A function takes a struct by value, reads one entry of its list and pushes that entry on a list of its own. rc.91 clones
every container of the struct at each call. rc.89 does not.

## Measured, linux-x86_64 in CI, 2026-12-31

`plain` below, 1000 calls, by the number of entries (run 52850121167 of `ormastes/simple-engineering`, one run each).
The program measured there also calls the evaluator of simple-engineering, which grows the same way.

| Entries | rc.89 | rc.91 |
|---|---|---|
| 500 | 0 ms | 339 ms |
| 1000 | 0 ms | 814 ms |
| 2000 | 0 ms | 1204 ms |
| 4000 | 1 ms | 2702 ms |

The workbench of simple-engineering, `partdown check` of a part of 1000 steps, median of 40 runs, both on one machine
(run 52830952797): rc.87 90 and 80 ms, rc.91 488 and 494 ms. The files both write are the same.
2000 steps (run 52846354510, a machine each): rc.89 222 ms, rc.91 1365 ms.

Callgrind, 1000 steps: 0.75 billion instructions with rc.89, 5.41 with rc.91, of which half are in `rt_struct_alloc_typed`.
On the small program the callee itself calls `rt_dict_keys` and `rt_dict_new` once a call, and `rt_dict_set`,
`rt_array_push` and `rt_struct_alloc_typed` once an entry. For 7,640,000 structs allocated there it calls `rt_free`
8,000 times, so the copies may also stay allocated; memory was not measured.

## Cause, read in the source and not tried

The entry copy of a by-value struct parameter clones its containers unless `rsf_param_is_container_read_only_v1`
(`src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl`) proves that they are only read. An entry that is a struct
counts as a mutable alias of the parameter, so storing it elsewhere is an escape. A function that only reads a field of
the entry keeps the fast path: 20000 such calls took 0 ms with rc.91 (run 52849791224). The entry is a value too, so
copying that one entry where it is stored would do.

## Reproduce

`simple compile main.spl --format=native -o out`

```simple
extern fn rt_time_now_unix_micros() -> i64

struct Item:
    num: i64
    den: i64

struct Names:
    at: Dict<text, i64>
    values: [Item]

fn plain(names: Names, key: text) -> i64:
    var stack: [Item] = []
    stack.push(names.values[names.at[key]])
    stack[0].num

fn main():
    for n in [500, 1000, 2000, 4000]:
        var at: Dict<text, i64> = {}
        var items: [Item] = []
        for i in 0..n:
            at["v{i}"] = i
            items.push(Item(num: i, den: 1))
        val names = Names(at: at, values: items)
        var total = 0
        val start = rt_time_now_unix_micros()
        for i in 0..1000: total = total + plain(names, "v5")
        print "{n}: {(rt_time_now_unix_micros() - start) / 1000} ms, {total}"
```

## Fix and Verification (Wave 5F-55b, 2026-12-31, linux-x86_64)

- Updated `rsf_param_is_container_read_only_v1` and private helpers in
  `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` to:
  1. Resolve `Index`, `Unwrap`, `NullCoalesce`, qualified struct layouts, and
     single-assignment local types (`inferred_sym_types`).
  2. Track provably freshly-allocated local container/struct symbols and
     recognize M6 value-struct copying sinks (builtin `Array`/`Slice` `push` /
     `insert` on non-trait slots of frame-fresh local arrays, plain non-`mut`-param
     `Assign` to frame-fresh local struct/array/dict/field slots, `DictLit` value,
     `TupleLit`) when storing a direct place read (`Var`/`Field`/`Index`, never
     bare `target_id`) of a concrete non-generic value `struct` whose fields are
     recursively M6-deep-copyable (`copy_struct_value_recursive(..., clone_containers = true)`
     within `m6_array_copy_depth < 2`, excluding uncloned `Optional`/`Result`/`Enum`/`Any`/`Trait` fields).
  3. Enforce disjoint-frame mutation isolation (`poke_direct` aliasing guard):
     fail closed whenever any statement or expression in `body` writes to a target
     not rooted at a provably frame-fresh local (rejecting mutations to class
     fields, caller parameters, module globals, or wrapped class references) or
     invokes any `Call` / `StaticCall` / `MethodCall` / closure / operator outside
     proven read-only builtins, complete value-struct constructors, and isolated
     frame-fresh container mutators.
  4. Accept calls that write nothing the caller can reach (`rsf_harmless_callees_v1`): the print
     builtins, `panic`, `str`, `text` and `int` with scalar or text arguments, and a plain function of
     the same module whose body passes the audit of item 3, with everything it calls. Each function is
     audited once per module, up to 2000 HIR nodes and 16 calls deep. Still copied: recursion, imported
     functions (their body can change without this module being compiled again), every extern, methods,
     closures, trait calls, `mut` or defaulted parameters, and an argument that is itself a part of the
     struct. A callee that interpolates anything but a scalar or text is refused too.
     3000 entries, 40 calls of a reader that calls `fn helper(k: text) -> i64: k.len()`: 534568 us
     before this item, 10 us with it (native, busy host).
- Added MIR lowering unit spec
  `test/01_unit/compiler/50.mir/struct_param_entry_store_clone_elision_spec.spl`
  proving `plain` emits 0 `rt_dict_keys` / `rt_dict_new` / `m6_arrfield_clone` /
  `arrcopy_body` while still emitting the `Item` value copy at `stack.push(...)`,
  and proving `RichItem(xs: [i64])` deep-clones only the pushed `RichItem.xs`.
- Status stays `verification_pending` until a rebuilt Stage-2 (`S2_V4`) compiler
  measures the live native 4000-entry `plain` reproducer timing.
- **Advice, 2026-12-31:** advice is woven in after this decision, so a program with advice keeps the copy
  (`advice_follows`, `function_lowering.spl`). Before that, advice on a harmless helper or on a field read
  that changed the caller's variable showed through the parameter: 106 instead of 6, and 105 instead of 5.
  Test: `test/01_unit/compiler/mir/struct_param_advice_copy_native_spec.spl`.
- **`pop`, 2026-12-31:** the type of `stack.pop()` was not known to the proof, so `.unwrap()` on it was refused. It is
  now resolved like `first` and `last`. 3000 entries, 40 calls of a reader that pushes two entries and pops both: 49 ms
  before, 0.07 to 0.12 ms with it. A pop from the parameter, a module variable or an
  object stays a write. Test: `test/01_unit/compiler/mir/struct_param_pop_native_spec.spl`.
- What is still copied, with times: `struct_param_still_copied_in_common_readers_2026-12-31`.
