# `pass` in a function declared `-> ()` was refused as an optional value

Status: fixed in source 2026-12-30. The type checker was run by the seed; no
self-hosted compiler and no native build has run it.

`me f(t: text) -> (): pass` gave "optional value of type ... cannot satisfy the
non-optional return type 'HirTypeKind::Unit' of function 'f'". The same with
`pass_do_nothing`, with a `pass` after other statements, and with `pass` in one
branch of an `if` or `match`. Without `-> ()`, or with `()` as the body, it built.

Cause: `pass` is lowered to `nil`, and `nil` has an optional type. Fix in
`src/compiler/30.types/type_infer/`: where `()` is declared, an optional of
nothing known is accepted, and branches need not agree among themselves. Each
branch is still checked, so an `i64?` in one of them is still refused.

Spec: `test/01_unit/compiler/type_infer/pass_in_unit_function_spec.spl`.
