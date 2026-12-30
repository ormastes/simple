# A call of a lambda or function value ignores argument names on both lanes: lam(b: 1, a: 2) answers 12

**Status:** CLOSED (P1)
**Found:** 2026-12-24
**Fixed:** 2026-12-25 (`[E-NAMED-ARG-FUNCTION-VALUE]` compile-time error in `call_arity.spl` and HIR interpreter `Value.Closure` refusal in `interpreter_calls.spl`)

val lam = \a, b: a * 10 + b; lam(b: 1, a: 2) gives 12 in the HIR interpreter and in native code (LLVM); 21 is what the names say. Nothing is reported. Expected (coordinator): refused at compile time when the callee is a value whose function type carries no names; decision 35 asked.

- 2026-12-24: found with the named-argument repair of the interpreter; probe ~/.cache/c21f/values4-keep/argorder/e_lam.spl. No stop built.

- Same class: a nested `fn` called by name gives 12 on both lanes; a function value called by name (`val fv = total; fv(k: 3, xs: [1, 2])`) answers 23 in the interpreter and prints 211670806086305 in native code.

- Decision 35: the nested `fn` is bound by name on both lanes since nested_fn_named_call_v1 (HIR). Lambda and function-holding values stay open (counted warning, then refusal).
