# A module variable that starts from `10u64` could not be assigned

Status: fixed in source 2026-12-31. Checked with the compiler sources run by the
seed, and with the native programs they build; no self-hosted compiler has built it.

```
var x = 10u64

fn set():
    x = 11u64
```

stopped with "assignment target has no local binding".

Cause: `10u64` is lowered to `10 as u64`, and neither rule that gives an untyped module
value its type knew a cast. Without a type the variable got no storage. The same
held for every other suffix, a written `3 as f64`, `not true`, `var x = y` where `y` starts
from a suffixed literal, and a tuple with such members.

Fix: `lowered_const_value_type` (`trait_impl_lowering.spl`) takes the type of a cast to a
number, and `bool` for `not`.

39 small native programs, before and after: 22 failed before, 21 of them print the
right values now, and none of the 17 others changed.

Still open: `var x: char = 'c'` at module level. The static gets the text `"c"` where a
character is declared, and clang refuses the module ("constant expression type
mismatch"). Without the written type it works. No wrong value is possible.

Spec: `test/01_unit/compiler/50.mir/module_variable_suffix_type_spec.spl`.
