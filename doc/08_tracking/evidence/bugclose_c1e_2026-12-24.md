# Lane C1: function lookups by symbol number (2026-12-24)

Base: release/1.0.0 `60033c60bad`, linux aarch64. Row:
`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` (stays open: the
seed still keys a struct by address; this change repairs lookups in the compiler).

## Fault

In code built by the seed, `module.functions[SymbolId(id: n)]` misses although
the function exists. The key object from `keys()`, used by index, hits.
`struct_key_by_number.spl` built with the seed (`compile --native`) prints
`new key false`, `by number true`, `value true`.

## Repair

`hir_functions_by_symbol_number_v1` (`20.hir/hir_function_lookup.spl`) builds a
`Dict<i64, HirFunction>` from the stored keys. It walks all functions, so
no user builds it inside a loop over symbols, bindings or calls. A strict module
still builds it about four times per admission round (callback receipts twice,
the driver, the inference). The walk in `ownership_source_authority.spl` is not
charged to the work budget; it visits each function once, as the charged loop
after it does.

| Site | What a miss did (read from the source) |
|---|---|
| `driver_hir_pipeline_support.spl` | refused strict modules (NOGC-CONTRACT-001) |
| `short_call_contracts.spl` | published no short-call contract |
| `ownership_source_authority.spl` (2) | refused the ownership proof |
| `short_param_validation.spl`, `infer.spl`, `imported_callback_receipts.spl`, `imported_effect_receipts.spl` | treated a local function as imported |
| `collection_driver_binding_v1.spl`, `driver_collection_planner.spl`, `collection_archive_analysis_v1.spl` | refused every collection binding |
| `hir_ownership_facts.spl` (constants, structs, classes, functions) | by reading: a field used as an argument is refused; reached only since strict modules are admitted. Native effect not shown, see below |
| `mir_opt/mod.spl` | module receipt found no function |
| `_Inline/driver.spl` | added a second entry for a changed function |

## Runs

Seed interpreter, final sources:

| Spec | Result |
|---|---|
| `collection_binding_owner_spec` | 3/3 |
| `driver_collection_planner_mcdc_spec` | 8/8 |
| `driver_nogc_param_effect_gate_spec` | 15/15 |
| `imported_callback_receipts_spec` | 4/4 |
| `nogc_admission_truth_spec` | 12/12 |
| `nogc_contract_behaviour_gaps_spec` | 9/9 |
| `nogc_contract_behaviour_spec` | 23/23 |
| `param_effects_collection_contract_spec` | 21/21 |
| `short_escape_spec` | 36/36 |
| `pass_scope_enum_owner_spec` | 6/6 |
| `inlining_spec` | 21/21 |
| `ssa_alloca_inline_asm_spec` | 3/3 |
| `param_effects_inference_spec` | 38/41; same 3 failures without the change |
| `pass_structural_verifier_spec` | 17/20; same 3 failures without the change |

The interpreter compares struct keys by value, so these specs show only that
behaviour is unchanged. The repair itself is shown by native code from the seed
(`SIMPLE_NATIVE_BUILD_RUST=1 ... native-build --backend cranelift --entry-closure`):

| Program | With the repair | Without |
|---|---|---|
| `hir_function_by_number.spl` | `binding true` | `binding false` |
| `mir_function_by_number.spl` | `receipt valid true blocks 1` | SIGSEGV |

Seed `7822808ad2d7`. "Without" is `c35a2851217`, which has the old lookups; there the
first program calls the validator without the new index argument.

## Not shown

No self-hosted compiler was built from these sources. After the next Stage 2,
`strict_two_functions.spl` must compile (rc 1 on stage2-w9).

## Ownership facts: what is and is not shown

`hir_ownership_facts.spl` looks up constants, structs, classes and functions by
symbol number. The two new examples in `hir_ownership_preflight_spec.spl` pass
(23/23), but they run in the interpreter, which compares struct keys by content,
so they guard the behaviour and do not show the repair. They were not run
without the change. The native effect is not shown: the build of
`strict_field_argument.spl` with the change stopped at its limit of 3600 s on a
loaded machine, so no native answer exists with or without it. The reason for
the change is the source: the same lookup by a copied `SymbolId` that
`struct_key_by_number.spl` shows to miss in native code of the seed.

## Found on the way

- `seed_if_val_dict_contains_key_bool_mistyped_2026-12-24` (P1)
- `seed_llvm_in_operator_result_is_wrong_bool_2026-12-24` (P1)
- `interpreter_struct_dict_key_float_not_compared_as_eq_2026-12-24` (P3)
- `strict_nogc_refuses_constructor_with_named_argument_2026-12-24` (P2)
