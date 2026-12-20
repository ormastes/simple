# Seed E-OPTION-ARG fires when the callee parameter is already T?

- **ID:** seed_option_arg_false_positive_on_optional_param_2026-12-15
- **Severity:** P2
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `optional_call_argument_spec` 1/1 / `cargo test optional_call_argument` 16/16, `try_op_optional_param_implicit_some_spec` 6/6, `native-build --help` 0 E-OPTION-ARG)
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

## Cause (confirmed)

Not the multi-line signature. Under import flattening the callee is a flatten-owned function
(`__simple_flatten_module_owner__` attribute), and one declared after its caller has no HIR
`Function` type yet (`globals` holds its result type). `lower_call` then takes the slot types from
`fn_param_type_names`, whose row maps `x: T?` to `T` (`simple_param_type_name`), so
`check_optional_binding_argument` compared the `T?` binding against `T`. Reproduced on the base
seed: `simple native-build --help` printed exactly the four E-OPTION-ARG errors above.

## Fix (work/seed-fixes-wave2-20261215)

`fn_param_optional_slots` (parallel to `fn_param_type_names`, recorded in `collect_fn_param_defaults`)
marks the declared `T?` parameters; the forward-callee path skips E-OPTION-ARG for those slots only.
The enum / float / literal slot checks keep the inner type as before.

Evidence: `src/compiler_rust/compiler/tests/optional_call_argument.rs`
`forward_flattened_optional_slot_accepts_optional_binding` (forward, flatten-owned, multi-line
`prior_read: ReadV1?`) failed on the base source with this exact E-OPTION-ARG and passes;
`forward_flattened_required_slot_still_rejects_optional_binding` and the earlier true-positive
tests pass on both (8/8). `simple native-build --help` on the fixed seed: 0 E-OPTION-ARG lines
(base: 4). The next JIT demotion there (`cannot infer field type while lowering
compile_portable_text_fragment_v1`) is unchanged from the base seed and unrelated.
