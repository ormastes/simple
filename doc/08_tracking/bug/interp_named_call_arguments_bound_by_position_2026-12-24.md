# The HIR interpreter binds named call arguments by written position: f(c: 1, a: 2, b: 3) answers 123, native 231

**Status:** VERIFICATION PENDING (P1)
**Found:** 2026-12-24

Silent wrong value in `run` of the self-hosted binary (rc.78, cdc0412) and in the interpreter of release source; native code and the seed are right. HIR keeps the names (HirCallArg.has_name/name); every interpreter call site evaluated the arguments in written order and the callee bound value i to parameter i. With defaults g(c: 1, a: 2) gave 128 for 271, a method s.m(b: 1, a: 2) 912 for 921.

- 2026-12-24: repaired in dispatch_named_hir_call (interpreter_calls.spl): the slot of each argument comes from mir_call_argument_slots_v1, the resolver native lowering uses; values, transfer indices, call-site argument places and the callee `mut` copy-out move with the argument; a parameter left out before the last supplied one is published as a hole and its default is evaluated in the callee frame. Arguments are still evaluated in written order, defaults after them.
- 2026-12-24: 28 call forms equal to native code (test/fixtures/compiler/named_call_args/calls.spl): free function, method, static, trait method, generic, positional with named, default in the middle and at the end, default reading an earlier parameter, side effects, enum payload, constructor, mut array parameters out of order, extern, owned array, recursion, narrow parameter; two modules (imported function, method of an imported type) on the interpreter. Spec interpreter_named_call_arguments_spec 2/3 before, 4/4 after.
- 2026-12-24: not covered: a call through the JIT dispatch with a default in the middle runs on the interpreter (the JIT entry takes no holes); validate_param_args_contextual_integers (interpreter.spl) keeps its own name-to-parameter loop for the literal range check; lambdas ignore names on both lanes (row lambda_call_ignores_argument_names_2026-12-24).

- Follow-up: the static function of an imported type goes through the same entry; static `new` with a default in the middle, a trait-typed parameter, a `mut` array at a computed index and a tail default after a positional argument equal native code.
