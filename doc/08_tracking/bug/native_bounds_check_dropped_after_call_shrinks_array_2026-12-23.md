# Native: a read past the end of an array that a function made shorter gives 0

**Status:** RESOLVED (P1)
**Date:** 2026-12-23

```
fn shrink(xs: [i64]):
    xs.pop()
fn main():
    var vs = [4, 5]
    shrink(vs)
    print "{vs[1]}"      # native: 0, exit 0; interpreter: array index out of bounds: index is 1 but length is 1
```

It is the same after a method of an object that holds the array (`val h = Holder(xs: a); h.cut(); a[1]`), after the array was pushed
into another array and shortened there, and for a `var` of the module that another function shortens.

The type of an array literal names its first size, and `bounds_check_elim` takes that size as a proof. `_bce_drop_resized_arrays` gave
it up only for an array that goes to a runtime call (`name.starts_with("rt_")`).

Repair:

- A local keeps its size only if each use of it, and of every copy, is known to keep the length: element read and write, length, bounds
  check, push or insert into it. Any other call, and a store into a field, a global, an aggregate or another array, drops the size.
- The static of a `var` array has no size (`lower_module_initializer_v1`). A `val` array refuses `pop`, so a constant table keeps it.

Cost, measured on the lowered IR. Seven loop programs are the same line for line (tables read in single and nested loops, writes, a call
that gets the element, a push into another array, a `while` over `.len()`, texts), and so is a loop over a `val` table of the module. One
check more: a program that passes the array to a function, also if that function only reads it, and a read or write at a constant index
(`table[1]`) of a `var` array of the module. A loop variable as index over such an array is the same line for line: it had the check
before. A per-function fact "does not shorten its argument" would give the first back, the n of `var t: [T; n]` the second
(`hir_drops_declared_array_length_2026-12-23`, with times).

Not covered: a `val` table of the module that is passed to a function which shortens it.

Specs: `test/01_unit/compiler/mir/array_element_native_reads_spec.spl` (native programs),
`test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl`.
