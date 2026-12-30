# interp_static_type_taken_from_method_name_2026-12-26

Status: fixed (verified 2026-12-27 on origin/release/1.0.0 commit 226ffef4af; `interpreter_user_method_static_type_spec.spl` 7/7 PASS, `interpreter_user_method_static_type_prevention_spec.spl` 2/2 PASS), P2. Lane: self-hosted interpreter.

`resolve_expr_hir_type` looked at the name of a method before it looked at the
method. A user type with `fn to_u64() -> i64` got the type of the built-in
`to_u64`, so -1 printed as 18446744073709551615 and compared as unsigned.
`take`, `sorted`, `filter` and others got the type of the receiver, so a `u64`
result printed signed. A function imported from another module had no type.

Repair: first the method the call resolves to, then the method the receiver's
declared type has, and only for a built-in receiver the name. When the
receiver's type is not known, `to_u64` and the like count as built-in only if
the program declares no method of that name.

Spec: `test/01_unit/compiler/backend/interpreter_user_method_static_type_spec.spl`.
