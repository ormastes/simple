# Stage 2 sanity SEGV: BootstrapHirStore built with a null port (cross-module init order)

- **Date:** 2026-12-14
- **Status:** fix-implemented-verification-pending
- **Severity:** release-blocking (Stage 2 sanity rejects the compiler)
- **Introduced by:** c778020a5e4 (PR #17154), "Resolve HIR publication callbacks in their declaring module before store initialization"

## Symptom

Stage 2 at release/1.0.0 `6e511674a83` built, then failed sanity: the
`SIMPLE_BOOTSTRAP=1` frontend smoke on `compiler.bootstrap_admission.p2_add`
exited 139 during HIR lowering (`frontend_status=139`). The `SIMPLE_BOOTSTRAP=0`
pass and Stage 2 at `30739ee61e8` were fine.

## Evidence

Reproduced with the rejected Stage 2 binary
(`stage2/aarch64-unknown-linux-gnu/simple.rejected`) under gdb:

```
#0 BootstrapHirStore.add+112          ldr x28, [x9, #24]   ; x9 = self.port (null)
#1 bootstrap_hir_modules_add
#2 HirLowering.lower_parser_module_unstub
#3 CompilerDriver.lower_retained_surface_module
...
```

`BootstrapHirStore`'s first field is `port: HirPublishPort`; offset 24 of the
port is `scope_running` (`self.port.scope_running`, bootstrap_hir_store.spl
line 207). The store's port was a null pointer.

## Root cause

c778020a5e4 moved the port into a module-level value of the declaring module:

```
pub val BOOTSTRAP_HIR_RUNTIME_PORT: HirPublishPort = hir_publish_port_runtime()   # bootstrap_hir_store.spl
var _bootstrap_hir_store = bootstrap_hir_store_with_port(BOOTSTRAP_HIR_RUNTIME_PORT)  # lowering_helpers.spl
```

`lowering_helpers`' module initializer now reads ANOTHER module's global.
Native module initializers have no guaranteed cross-module order, so it read
the global while still zero, and the store was built with a null port.

## Fix

Keep the intent of c778020a5e4 (resolve the private SFFI callbacks in their
declaring module) without a cross-module global read:
`bootstrap_hir_store.spl` exports a function,
`bootstrap_hir_store_runtime()`, that builds the store there, and
`lowering_helpers.spl` calls it in its initializer. A cross-module function
call in an initializer is the form used before c778020a5e4 (Stage 2 sanity
passed at 30739ee61e8).

## Verification

- Seed: `bootstrap_hir_atomic_owner_source_spec` 1/1 (updated for the new
  form), `bootstrap_hir_cold_import_spec` 1/1, `bootstrap_hir_store_spec` 11/11.
- Pending: Stage 2 sanity (`SIMPLE_BOOTSTRAP=1` p2_add) on a Stage 2 built
  from this fix; the next release pipeline run provides it.

## Prevention

Avoid module-level `val`/`var` initializers that read another module's
module-level value; call a function in the declaring module instead.
