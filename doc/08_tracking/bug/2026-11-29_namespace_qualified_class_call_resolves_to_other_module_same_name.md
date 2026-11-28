# `ns.Class(...)` through a whole-module import constructs another module's same-named class

- **Date:** 2026-11-29
- **Status:** OPEN (fix on branch work/compm-4-20261129; becomes verification-pending only once it lands)
- **Severity:** Medium - wrong class silently chosen, surfaces as "class `X` has no field named `f`"
- **Area:** seed interpreter, `src/compiler_rust/compiler/src/interpreter_method/mod.rs` (module-style call, `Expr::FieldAccess` callee)

## Summary

Two modules each declare a class/struct named `CheckResult` with different fields. A spec that
imports the second as a namespace (`use ...result_b as rb`) and writes
`rb.CheckResult(file_results: [...])` fails with
`class CheckResult has no field named file_results` when the first module is also loaded
transitively. The call re-resolved the bare name `CheckResult` from the caller's scope and picked
the other module's definition. The value form `rb.CheckResult` (no call) already resolves
owner-exactly via `owner_qualified_namespace_class_symbol`; the call form did not.

Found by `test/01_unit/compiler/verification/tool_checker_spec.spl` ("aggregates verification
summary counts"): `compiler.tools.verify.checker.CheckResult` vs
`verification.lean.verification_checker.CheckResult`.

## Repro

`test/01_unit/compiler/same_name_class/same_name_class_resolution_spec.spl` (fixtures beside it).

## Fix

In the module-style call path, resolve `ns.Name(...)` with `owner_qualified_namespace_class_symbol`
before any bare-name lookup and instantiate that owner-exact class.
