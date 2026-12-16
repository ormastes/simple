# Bootstrap-erased `-> fn()` return trips the E-TYPE-FN-VALUE gate

**Status:** FIX IN REVIEW 2026-12-16 (see the PR that adds this file).
**Severity:** Blocking. Every Linux x86-64 Phase 2 build of `release/1.0.0` since
`f3089cc6a72` (2026-12-14) fails with 78 modules blocked.

## Symptom

```
[typecheck] ...src.lib.nogc_sync_mut.io.signal_handlers: E-TYPE-FN-VALUE: 287:1:
type mismatch: expected HirTypeKind::Int(64, true), found HirTypeKind::Function([], <invalid-heap:...>, [])
|||RELATED:259:1:expected type defined here
```

Seen with a seed-built Phase 1 at `0c3f0bba993` and at `b3ce508ad8c`. About 4.5
minutes into the Phase 2 `native-build`, after ~7 hours the build ends with the link blocked.

## Root cause

- `src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl` (bootstrap
  arm, `ambient_bootstrap_enabled()`): a declared return outside
  `Str | Bool | Float | Unit | TypeParam` is erased to
  `bootstrap_builtin_return_type(name, fn_.span)` (i64, stamped with the
  FUNCTION's span). `create_signal_cleanup_handler(...) -> fn()` (line 259)
  becomes `-> i64`.
- HM `infer_function` checks the body against `fn_.return_type`, so the tail
  `run_created_signal_cleanup` (line 287) is a function value checked against
  i64.
- Until `f3089cc6a72` that HM mismatch stayed at pass severity. The commit made
  `E-TYPE-FN-VALUE` mandatory in default builds
  (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`), so the erasure
  artifact became a hard error.

Keeping `Function` declared returns in the bootstrap lowering is not a safe
fix: MIR lowers `Function` to `FuncPtr`, not the I64 the erased ABI uses.

## Fix

`bootstrap_erased_return_keys_v1` keys every function whose HIR return is i64
with the function's own span (an erased return; a written `-> i64` keeps its
annotation span). `_mandatory_abi_mismatch_msg_v1` leaves a mismatch whose
expected type is such an erased return at pass severity. A written `-> i64`
that returns a function value is still an error.

Prevention spec:
`test/01_unit/compiler/type_infer/bootstrap_erased_fn_return_gate_spec.spl`.

Also exposed by the same class once their modules enter a bootstrap closure:
`src/lib/nogc_sync_mut/spec/decorators.spl` (`-> fn(text, fn())`),
`src/lib/nogc_sync_mut/io/http_server_core.spl` (`-> fn(HttpRequest) -> HttpResponse`).
