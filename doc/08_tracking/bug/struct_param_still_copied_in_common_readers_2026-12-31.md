# A function that only reads its struct parameter still copies it in common forms

- **Id:** struct_param_still_copied_in_common_readers_2026-12-31
- **Severity:** P2: speed and memory, values are right
- **Status:** open
- **Found:** 2026-12-31, while testing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

A by-value struct parameter is not copied when the function is proven to write nothing that the caller can reach
(`rsf_param_is_container_read_only_v1`). The proof refuses the forms below, so every call copies all lists and
dictionaries of the argument.

## Measured, 3986cfd56af1, linux_aarch64, native, busy host

3,000 entries (the timed `Item` also had a text field), 40 calls. An accepted form takes about 0.02 ms.

| Form in the body | Time |
|---|---|
| pushes a call's result: `stack.push(sum(a, a))` | 32 ms (one run) |
| passes an entry on: `number(names.values[i])` | 44 ms (one run) |
| calls a helper that calls itself | 35 to 244 ms (three runs) |
| calls itself with the whole parameter | 137 ms (one run) |
| calls a method of a struct: `stack[0].value()` | 50 to 138 ms (three runs) |

## More forms, measured on 7a5f7e5a99e

Windows, native, release source run by a seed, busy PC, median of six rounds. 2,000 entries, 100 calls, everything in one
file. An accepted form takes 0.1 to 0.2 ms.

| Form in the body | Time |
|---|---|
| pushes a call's result: `stack.push(negated(a))` | 87 ms |
| `val r = checked(a)?`, then returns `Ok(...)` | 94 ms |
| pushes an `if`: `stack.push(if a.num < 0: Quantity(...) else: a)` | 77 ms |
| calls nothing, but returns `Ok(...)` or `Err(...)` | 131 ms |

`?` itself is not refused (read in the source). A function that uses it returns a `Result`, so it ends in `Ok(...)`, and that is
the refused form.

A way around for the first: `val r = negated(a)`, then push a new struct built from the fields of `r`: 0.2 ms.
The evaluator of `ormastes/simple-engineering` has all of these forms and also calls another file, see
`struct_param_copied_when_callee_is_imported_2026-12-31`. The programs are described there.

## What a repair has to prove

- **Call result:** the callee returns a fresh struct. A function can return an entry of its parameter without a copy
  (form (a) of `struct_read_from_list_shares_with_its_place_2026-12-31`), so a call result is not fresh by itself.
  The record of that form says c072ae26b37 repairs it. Check that natively before relying on it.
- **Recursion:** a function met again while it is audited is refused. It can be accepted when the whole group passes.
- **Method:** the body of the method that is called, which must be the only one that the call can reach.

How often these forms occur in real programs was not counted.

```simple
struct Item:
    num: i64
    den: i64
struct Names:
    at: Dict<text, i64>
    values: [Item]

impl Item:
    fn value() -> i64: self.num

fn sum(a: Item, b: Item) -> Item: Item(num: a.num + b.num, den: a.den)
fn count_down(k: i64) -> i64:
    if k <= 0: return 0
    1 + count_down(k - 1)

fn pushes_call(names: Names, key: text) -> i64:
    var stack: [Item] = []
    val a = Item(num: 1, den: 1)
    stack.push(sum(a, a))
    stack.push(names.values[names.at[key]])
    stack[0].num + stack[1].num
fn recursion(names: Names, key: text) -> i64:
    var stack: [Item] = []
    stack.push(names.values[names.at[key]])
    stack[0].num + count_down(3)
fn method(names: Names, key: text) -> i64:
    var stack: [Item] = []
    stack.push(names.values[names.at[key]])
    stack[0].value()
```
