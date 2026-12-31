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

A list with such members takes its type as well (`[1i32]` at module level did not build).
A tuple that also has an optional member, `var x = (opt(), 1u64)`, is still refused with "add an
explicit annotation", also inside another tuple, a list or a dictionary, and with `val y = 1u64`
in place of the literal: typed, `x = (3, 2u64)` would store the word of nil for the 3.

Still open: `var x: char = 'c'` at module level does not build, see
`native_module_char_variable_does_not_build_2026-12-31.md`.

Spec: `test/01_unit/compiler/50.mir/module_variable_suffix_type_spec.spl`.
