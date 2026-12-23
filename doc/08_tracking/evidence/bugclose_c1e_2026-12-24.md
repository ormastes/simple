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
`Dict<i64, HirFunction>` from the stored keys. It walks all functions, so each
user builds it once per module and pass, outside every loop.

| Site | What a miss did (read from the source) |
|---|---|
| `driver_hir_pipeline_support.spl` | refused strict modules (NOGC-CONTRACT-001) |
| `short_call_contracts.spl` | published no short-call contract |
| `ownership_source_authority.spl` (2) | refused the ownership proof |
| `short_param_validation.spl`, `infer.spl`, `imported_callback_receipts.spl`, `imported_effect_receipts.spl` | treated a local function as imported |
| `collection_driver_binding_v1.spl`, `driver_collection_planner.spl`, `collection_archive_analysis_v1.spl` | refused every collection binding |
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
