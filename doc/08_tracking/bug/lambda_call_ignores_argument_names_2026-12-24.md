# A call of a lambda or function value ignores argument names on both lanes: lam(b: 1, a: 2) answers 12

**Status:** OPEN (P1)
**Found:** 2026-12-24

val lam = \a, b: a * 10 + b; lam(b: 1, a: 2) gives 12 in the HIR interpreter and in native code (LLVM); 21 is what the names say. Nothing is reported. Expected (coordinator): refused at compile time when the callee is a value whose function type carries no names; decision 35 asked.

- 2026-12-24: found with the named-argument repair of the interpreter; probe ~/.cache/c21f/values4-keep/argorder/e_lam.spl. No stop built.
