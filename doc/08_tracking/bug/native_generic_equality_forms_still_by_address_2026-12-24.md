# Native: four more forms of == on a type parameter still compare addresses

**Status:** FIXED (2026-12-27, W11-E + wave2d2) — all five forms (`eq(t, (1u8, 2u8))`, `pair_eq<T>(a: (T, i64), b: (T, i64))`, `xs.filter(\p: eq(p, (1, "a")))`, `xs[i] != x` in recursive `[T]` functions over records and tuples, and `same<T>(a: Box<T>, b: Box<T>)` over generic enums) now compare by value natively (`generic_struct_spec_v1.spl` + `expr_dispatch.spl`). Verified natively via `test/01_unit/compiler/mir/native_generic_equality_forms_repro_spec.spl` and `test/01_unit/compiler/mir/native_generic_equality_forms_prevention_spec.spl`.

After 165193794e5 (row native_generic_struct_tuple_equality_by_address_2026-12-23 names another module and two type parameters as open) these give false natively for equal values, true on the interpreter: (1) a tuple of suffixed literals against a local, eq(t, (1u8, 2u8)) with t: (u8, u8) (two locals work); (2) a type parameter inside a tuple parameter, fn pair_eq<T>(a: (T, i64), b: (T, i64)) -> bool: a == b; (3) a lambda over an unannotated tuple array, val xs = [(1, "a"), (2, "b"), (1, "a")]; xs.filter(\p: eq(p, (1, "a"))).len() is 0 for 2 (an annotated array works); (4) xs[i] != x in a recursive generic with a [T] parameter. Silent.

## Evidence

2026-12-24: review 132, probes rev132/a.spl cases 10, 12, 16 and c.spl case 8; same result on the parent a785e6fc3a0. Not run: Cranelift, self-hosted binary, optimised levels.
