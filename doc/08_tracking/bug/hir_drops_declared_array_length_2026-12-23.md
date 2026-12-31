# HIR drops the n of a declared `[T; n]`

**Status:** OPEN (P3)
**Date:** 2026-12-23

`src/compiler/20.hir/hir_lowering/types.spl` lowers an array type with `HirTypeKind.Array(lowered_elem, None)`, so `[i64; 8]` and
`[i64]` are the same type after HIR. Nothing later can take the declared length as a proof.

Seen with `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23`: an array of the module has no known size any more,
because any function can shorten it. For `table: [i64; 8]` that is more careful than needed: `table[1]` has a bounds check that the
literal's length removed before.

Cost, for `table[0] = i; sum = (sum + table[1] + table[0]) & 1048575` in a loop of 400,000,000 rounds (LLVM IR, `clang -O2`, linux_aarch64,
loaded machine, five alternating runs of 3.6 to 7.4 s): 3 checks in place of none, best user time 3.62 s with and 3.68 s without
them. No difference above the noise. For a `val` table read at two constant indexes in such a loop: 2 checks in
place of none, 14 alternating runs each, best user time 2.56 s with and 2.52 s without, median 3.4 s and 2.6 s. The machine was busy, so the
median is no clean number, but some cost is likely.

Repair: keep n in HIR when it is a constant, refuse `pop`, `remove`, `clear`, `push` and `insert` on a `[T; n]`, and give the static its size.
Without the refusal the size is no proof.

**2026-12-31.** The length was kept for a short time and is taken back. It made `[f64; 3]` and `[f64]` two types, so
`pick<T>(a: T, b: T, c: bool)` with one of each returned 72057594037927936 in place of 9.5, and `var b = a; b.push(4)` with
`a: [i64; 3]` was a compile error. A declared array length is not used until values entering the slot are length-checked:
arguments, assignments, fields and returned values. Pinned by `test/01_unit/compiler/mir/native_declared_array_length_spec.spl`.
