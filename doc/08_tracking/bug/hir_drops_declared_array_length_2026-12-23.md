# HIR drops the n of a declared `[T; n]`

**Status:** OPEN (P3)
**Date:** 2026-12-23

`src/compiler/20.hir/hir_lowering/types.spl` lowers an array type with `HirTypeKind.Array(lowered_elem, None)`, so `[i64; 8]` and
`[i64]` are the same type after HIR. Nothing later can take the declared length as a proof.

Seen with `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23`: a `var` array of the module has no known size any more,
because any function can shorten it. For `var table: [i64; 8]` that is more careful than needed: `table[1]` has a bounds check that the
literal's length removed before.

Cost, for `table[0] = i; sum = (sum + table[1] + table[0]) & 1048575` in a loop of 400,000,000 rounds (LLVM IR, `clang -O2`, linux_aarch64,
loaded machine, five alternating runs): 3 checks in place of none, best user time 3.62 s with and 3.68 s without them. No difference
above the noise.

Repair: keep n in HIR when it is a constant, refuse `pop`, `remove`, `clear`, `push` and `insert` on a `[T; n]`, and give the static its size.
Without the refusal the size is no proof.
