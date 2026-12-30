# Native: a read past the end of an array that a function made shorter gives 0

**Status:** VERIFICATION PENDING (P1; repaired in source, closes when an admitted Stage 2 that contains e4279b4317f stops, LLVM and Cranelift; see the row)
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
- A variable that gets an array of another or an unknown size has no size (`var vs = [4, 5]; vs = [9]; vs[1]` gave 0; the same on one
  branch and after a swap).
- The static of a module array has no size, `val` or `var` (`lower_module_initializer_v1`): a function can shorten both,
  because `val` fixes the binding, not the contents (decision 23).

Cost, measured on the lowered IR. Loops with a loop variable as index are the same line for line, over a local, a `val` table and a
`var` array of the module: they had the check before, or have the proof `i < t.len()` still. One check more:

- an array that was passed to a function, also if that function only reads it;
- a read or write at a constant index (`table[1]`) of a module array, `val` or `var`.

A per-function fact "does not shorten its argument" would give the first back, the n of `[T; n]` a part of the second
(`hir_drops_declared_array_length_2026-12-23`, with times).

Specs: `test/01_unit/compiler/mir/array_shrunk_native_reads_spec.spl` (native programs),
`test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl`.
