# `before` advice runs before the struct parameter is copied

- **Id:** before_advice_runs_before_struct_param_copy_2026-12-31
- **Severity:** P2: a parameter shows a change made after the call began; only with advice that writes
- **Status:** open
- **Found:** 2026-12-31, while testing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

The callee copies its by-value struct parameter at its start. `before` advice on that function is placed ahead of the
copy. When the advice changes the variable that was passed, the copy already contains the change.

Measured on 3986cfd56af1, linux_aarch64, native, through the driver with weaving: `reads` gives 105. Expected 5, the value
at the call. The entry copy makes no difference. Advice on a helper that `reads` calls, or on a field read inside it, is
right since `struct_param_advice_copy_native_spec.spl`.

To decide first: whether advice on a function belongs before or after its arguments are taken. The guide was not
searched for a rule.

```simple
struct Item:
    num: i64
struct Names:
    values: [Item]

var shared: Names = Names(values: [])

fn change_shared():
    shared.values[0].num = shared.values[0].num + 100

fn reads(names: Names) -> i64: names.values[0].num

on pc{ execution(* reads(..)) } use change_shared before priority 10

fn main() -> i64:
    shared = Names(values: [Item(num: 5)])
    print "{reads(shared)}"
    0
```
