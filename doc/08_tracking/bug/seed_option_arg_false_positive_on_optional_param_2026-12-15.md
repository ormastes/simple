# Seed E-OPTION-ARG fires when the callee parameter is already T?

- **ID:** seed_option_arg_false_positive_on_optional_param_2026-12-15
- **Severity:** P2
- **Status:** open
- **Component:** Rust seed HIR lowering
  (`src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`, `check_optional_binding_argument`, about :1855)
- **Related (not a duplicate):** `seed_interp_glob_evicts_selective_import_and_option_arg_unchecked_2026-12-08.md`
  (that bug is the check UNDER-firing; this one is it OVER-firing).

## Symptom

`check_optional_binding_argument` returns a hard `Err` (`E-OPTION-ARG: argument N of `f`
expected `T`, found `T?` without a presence guard`), not a warning. When the seed interprets
`native_build_main.spl` it reports this for calls whose callee already declares that parameter
as `T?`. Each callee below has exactly one definition:

| callee | arg | notes |
|---|---|---|
| `compile_source_inventory_publish_read_base_v1` | 3 | declared `prior_read: CompileSourceInventoryReadV1?` at `src/compiler/80.driver/scv/compile_source_inventory.spl:875`; the caller at :830 passes `prior_read` through |
| `scv_compile_snapshot_acquire_layout_cost_v1` | 4 | |
| `_mir_hir_project_verified_module_in_owned_scope_v1` | 6 | |

## Likely cause (unconfirmed)

The callee is declared after its caller and has a multi-line signature, so the check sees the
unwrapped parameter type.

## Impact

Stage 2 native-build compiled 1927/0 after #17566, so this does not block Stage 2 today. It is
a latent hard failure for any lane that lowers these modules through the seed interpreter path.

## Fix direction

Resolve the callee parameter type from the full (multi-line, forward-declared) signature before
checking, and skip the error when the declared parameter type is already `T?`. Add a seed
regression test with a forward-declared callee with a multi-line `x: T?` signature.
