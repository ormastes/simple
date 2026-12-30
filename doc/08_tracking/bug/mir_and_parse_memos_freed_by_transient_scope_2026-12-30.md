# Four compiler memos are freed by the transient scope they were filled in

- Status: closed (verified on fresh Stage-2 `S2_V3` `be92862981`, `linux-x86_64`)
- Severity: P1: a read of freed memory in the compiler. Date: 2026-12-30.
- Spec: `test/01_unit/compiler/mir/transient_global_dict_promote_spec.spl`, last example (wiring only)

Same class as the open value calls repaired in #22462: a module-level `var` gets a value
while a scope is open, the scope ends, and the value is read again.

| `var` | filled in | read again by | since |
|---|---|---|---|
| `_rsf_fresh_scalar_prim_array_returns_v1` | the start of a module | every function after the 16th (scope checkpoint) | 743d4811076 |
| `_rsf_owned_struct_array_fields_v1` | the driver's struct prescan | every module | c93c943ed9d |
| `_list_sum_copies` | the parse of a file | the next file with that warning | a0ae13e8be9 |
| `_interp_expr_hole_printed` | the parse of a file | the next file with that warning | e755827bf87 |

## Fix

Each one is promoted while the scope is paused, next to the values that already were. A promotion walks
every entry, so it only runs when a flag says that something was added. The two print memos start again in
`driver_hir_print_replace_warnings_rest_v1`; its five callers run after the scope of their module has ended.

## Checked and safe

- The other `_rsf_*` dictionaries: replaced when a function or an initializer starts.
- `_erased_callback_hir_bindings_v1`, `_erased_lambda_opt_*`, `mir_lower_parent_expr_file`: put back by the function that sets them.
- `_mir_lambda_lift_counters_by_module`, `_mir_no_mangle_leaf_owners`, `_bootstrap_*`, `interp_expr_hole_warnings`: promoted already.
- `_sum_owner_scan`: replaced for each file.

Not checked one by one: memos in `80.driver`, `90.tools`, `35.semantics` and the interpreter.

## Not proven

The seed frees nothing when a scope ends, so no spec run by the seed can show the fault or the repair.

## Stage-2 Verification (Wave 6A-7, 2026-12-30, `linux-x86_64`)

Verified on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`) with a multi-module native build (>16 functions returning fresh arrays, structs with owned array fields, list-concat loops, and multi-file `W-STR-BRACE-001` warnings) under `MALLOC_PERTURB_=165 SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=4`: `BUILD_RC=0`, `RUN_RC=0`, zero UAF/SIGSEGV (`a=5:7 b=10:12 s=56 wa_len=12 wb_len=12`). Specs `transient_global_dict_promote_spec.spl` (4/4) and `unit_function_value_use_spec.spl` (21/21) PASS on `SEED`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
