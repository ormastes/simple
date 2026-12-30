# `pass` in a function declared `-> ()` was refused as an optional value

Status: fixed in source 2026-12-30, not yet verified by a self-hosted compiler
built from it. The type checker was run by the seed.

`me f(t: text) -> (): pass` gave "optional value of type ... cannot satisfy the
non-optional return type 'HirTypeKind::Unit' of function 'f'". The same with
`pass_do_nothing`, `return pass` and a `pass` after other statements. rc.87
refuses it natively; with `()` as the body it builds and runs.

Cause: `pass` was lowered to `nil`, and `nil` has an optional type.

Fix:

- `_FlatAstBridge/convert_nodes.spl` lowers `pass`, `pass_do_nothing` and
  `pass_dn` to the empty tuple, as `()` and `pass_todo` already were.
- `type_infer/core.spl`: the type of a written `()` is the tuple of no elements
  and a declared `()` is `Unit`; the two now unify. Before, `simple lint`
  refused even `fn f() -> (): ()` and `Ok(())` for `Result<(), text>`.
- `type_infer/inference_expr.spl`: `pass` was also read as an absent value
  where `T?` is wanted. As the empty tuple it would be read natively as
  `Some(0)` (measured with rc.87 and `()`), so `()` and `pass` there, also as a
  branch, now stop a default build with `[E-UNIT-INTO-OPTION]`. Write `None`.
  A build under `SIMPLE_BOOTSTRAP=1` is not stopped, as for the rest of that
  class.
- `95.interp/mir_interpreter.spl`: the one place in the tree that had such a
  `()`: `ScalableVecFence` in a function that returns `InterpError?`.

`nil` is accepted nowhere it was refused before.

Open: `val x = match n: case 1: n; case _: pass`, with no declared type, is
reported by lint as a mismatch but does not stop a build; `x` is then 0.
No file of the tree does this.

Spec: `test/01_unit/compiler/type_infer/pass_in_unit_function_spec.spl`.
