# rc.91: a struct argument with a list and a dictionary is copied whole on every call

- **Id:** struct_param_deep_copied_per_call_when_entry_stored_2026-12-31
- **Severity:** P1: programs get slower with the size of their data; `ormastes/simple-engineering` runs about 6 times slower
- **Status:** open (repaired for a function that calls only functions of its own module; with an imported function it still copies)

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
(`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`) proves that they are only read. An entry that is a struct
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

## Where the copy comes from, and what it is for

f31da591256 (2026-12-27) made the copy of a struct parameter deep, so rc.90 has it and rc.89 does not. f6b87ccacc7 left the
lists alone for a parameter that is only read; a stored entry never had that exemption. The copy protects the callee from
a change that somebody else makes during the call: the caller may pass a module variable or a field of an object, and
something the callee calls may change it. "Copy only the stored entry" is therefore wrong on its own.

## Repair for one module

`spe_param_only_gives_entries_away_v1` (`src/compiler/50.mir/_MirLowering/struct_param_entry_store_v1.spl`) leaves the lists
and dictionaries of the parameter alone when

- the parameter is read only, except that a struct read out of it may be pushed, appended, inserted or assigned: those
  stores copy the entry with its own lists; and
- nothing that the function runs, followed through the functions of the module, changes a value outside of it.

Everything not recognized keeps the copy: a call through a function value, a trait or class method, an imported or extern
function, an operator on a struct, `async`. `return p.values[i]`, `val e = p.values[i]` and a struct literal with the entry
keep it too, because they do not all copy (`struct_read_from_list_shares_with_its_place_2026-12-31`).
Spec: `test/01_unit/compiler/50.mir/struct_param_entry_store_no_clone_spec.spl`; it counts `rt_dict_new` in the IR.

## Imported functions

The evaluator of simple-engineering calls the functions of `quantity.spl`, another module. A cut-down copy of it, called
with a field of an object as in `model.spl`, grows the same way in one module and in three (e44cbc7d45a, linux-x86_64,
2026-12-31, one run each, results right):

| Steps | One module | Three modules |
|---|---|---|
| 250 | 23 ms | 24 ms |
| 500 | 89 ms | 97 ms |
| 1000 | 262 ms | 303 ms |
| 2000 | 1013 ms | 1149 ms |

The repair above does not help the form with imports: the first call of an imported function means "keep the copy".

**Until then: `mut scope: Scope`.** A `mut` parameter is the caller's value and is not copied. The three modules, native-build on
linux-x86_64, 2026-12-31, median of three runs, results right:

| Steps | rc.90 by value | rc.90 `mut` | e44 by value | e44 `mut` |
|---|---|---|---|---|
| 250 | 32 ms | 9 ms | 30 ms | 7 ms |
| 500 | 114 ms | 18 ms | 108 ms | 18 ms |
| 1000 | 412 ms | 52 ms | 322 ms | 46 ms |
| 2000 | 1632 ms | 103 ms | 1444 ms | 89 ms |

With e44 it stays linear up to 16000 steps (669 ms). A write to a `mut` parameter changes the caller's value, so this is for a
function that only reads it. A class instead of the struct, or a method of the object that holds it, is as fast.

Options for the form with imports, on paper only:

- **B, look into the imported bodies before lowering.** Does nothing in a default build: a worker holds its imports
  without bodies.
- **B2, the module that owns a function publishes "changes nothing outside"** in its interface summary. Needs the summary
  format, the interface digest, and an order, because the fact depends on the imports of that module.
- **C, the caller decides:** a local variable that nobody else can reach needs no copy, whatever the callee calls. Does not
  help here, because the argument is a field of an object.
- **D, by type:** a callee that is given only values reaches the caller's object through a module variable or not at all.
  Needs the types of all module variables of the import closure, private ones too, and a digest over that closure.
