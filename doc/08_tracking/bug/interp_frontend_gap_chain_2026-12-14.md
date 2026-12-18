# Interpreted frontend gap chain: Stage 2 cannot run the frontend inside the backend interpreter

- **Severity:** P2
- **Found:** 2026-12-14, lane sub4-s2-me-topup
- **Component:** self-hosted backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** open
- **Branch carrying candidate fixes:** `work/interp-frontend-gaps-20261214` (off
  release/1.0.0, pushed, no PR; tip `1031e36c11c`)

## Symptom

Three specs run `parse_full_frontend` and HIR lowering *inside* the backend interpreter:
`interpreter_mut_param_copyout_spec`, `interpreter_backend_index_store_owned_spec` and
`interpreter_backend_walker_slice4_spec`. On Stage 2 they stop at successive interpreter
gaps. Each fix exposes the next one:

| Stage 2 (built from) | First error | Candidate fix (on the gaps branch) |
|---|---|---|
| `stage2_1401c05` (sha256 `5b50b74cc4718d55`) | `unwrap of None at src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:2300:20` (`if lane_stmt != None`) | `2e64c271b4c`: `values_equal` gains a `Value.Option` arm |
| `stage2_0fa4af4` (sha256 `a38eb5cd83ab635b`) | `unbound extern function: rt_session_heap_id` (`module_import_resolution.spl`) | `d1b4addc09a`: binds 6 session/transient externs to the C runtime's no-session answers |
| `stage2_af76e2f` (sha256 `e4df4542f5c9a07f`) | `unresolved method call: empty (receiver kind function) at src/compiler/20.hir/hir_lowering/types.spl:808:33` (`ModuleSurfacesByName.empty()`) | `1031e36c11c`: static dispatch on an imported type's `NamedVar` |
| next | unknown | — |

Logs: `~/.claude/handover/sub4-20261213/me_lane/s2_gate_{1401c05,0fa4af4,af76e2f}/`.

## Acceptance for each deferred commit (each needs a red→green direct spec first)

- `2e64c271b4c` Option equality: a direct spec pinning `None == None`, `Some(1) != None`,
  `Some(3) == Some(3)` and `Some(3) != Some(4)`. It must be red without the arm.
- `d1b4addc09a` session externs: pin each no-session answer (id 0, begin/end/share
  `false`, adopt `false`, box free `0`). Confirm that `rt_transient_heap_adopt` returning
  `false` at `src/compiler/20.hir/hir_lowering/_Items/bootstrap_hir_store.spl:45` does not
  drop a store; that is, check that the caller's fallback keeps the value.
- `1031e36c11c` static dispatch: a failing spec first. A two-module slice4 repro
  (`Reg.empty()` from another module) resolves statically and passes without the fix,
  so the reproducer must match the exact unresolved shape seen at `types.spl:808`.

## Closing gate

The full `interpreter_mut_param_copyout_spec`, `interpreter_backend_index_store_owned_spec`
and `interpreter_backend_walker_slice4_spec` pass on a Stage 2, with peak RSS < 6 GB
(see `interp_frontend_hir_lowering_rss_over_6gb_2026-12-14`).

## Rebase note

`work/interp-frontend-gaps-20261214` was cut from release *without* the core
(`42e84544b46`). The cherry-pick conflict dropped the `rt_allocation_owner_identity_v1`
and `rt_array_free` hunks from `d1b4addc09a`, so the branch must be rebased onto release
once the core (`work/sub4-s2-me-topup-20261213`) lands.


## Update 2026-12-18 (thor linux_aarch64 verification)

- **Status:** `verification_pending` (`source=8717501defd`, `seed=7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `stage2=519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`).
- **Direct gap specs on `SEED` (`--mode=interpreter`, `timeout 180`):**
  - `test/01_unit/compiler/backend/interpreter_option_equality_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/backend/interpreter_session_ownership_abi_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/backend/interpreter_imported_static_unresolved_spec.spl`: **6/6 PASS**
- **Gate specs on `SEED` (`--mode=interpreter`, `timeout 180`):**
  - `test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl`: **4/4 PASS**
  - `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl`: **10/10 PASS**
  - `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`: **60/61 PASS, 1 FAILED** (`keeps last-wins for an aliased field place, like the seed: expected int:78 to equal int:18`)
- **`STAGE2-8056804` bounded `timeout 180` check:**
  - `STAGE2 run test/01_unit/compiler/backend/interpreter_option_equality_spec.spl` timed out (`RC=124`, parsing reached `343/450` compiler files at `65.2s`).
- **Remaining:** Stage-2 backend-interpreter pass of all 3 gate specs with RSS < 6 GB, the `interpreter_mut_param_copyout_spec` aliased field-place regression, and BG4 `spec.spl:1904`.

## Update 2026-12-18 Wave 4 L2 (`thor` `linux_aarch64`, Commit 1 `19e576a02c3`)

- **Status:** `verification_pending`
- Fixed the `interpreter_mut_param_copyout_spec.spl` aliased field-place copyout regression (`two(h.d, h.d)` last-wins `int:18`) via `interp_alias_merge_eligible_key_v1` in `interpreter_place_args.spl` + `interpreter_calls.spl` and non-owned array copy guard in `interpreter_places.spl` (keeping `self.*` field-place aliasing intact: `interpreter_mut_field_place_arg_repro_spec` 2/2, `interpreter_mut_field_place_arg_prevention_spec` 3/3, `stage2_interp_mut_field_place_arg` 5/5 PASS).
- **Gate specs on `SEED` (`--mode=interpreter`, `timeout 120`):**
  - `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`: **61/61 PASS**
  - `test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl`: **4/4 PASS**
  - `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl`: **10/10 PASS**
- **Direct gap specs on `SEED` (`--mode=interpreter`, `timeout 120`):**
  - `test/01_unit/compiler/backend/interpreter_option_equality_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/backend/interpreter_session_ownership_abi_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/backend/interpreter_imported_static_unresolved_spec.spl`: **6/6 PASS**
- **Remaining:** Stage-2 backend-interpreter execution of all 3 gate specs with peak RSS < 6 GB and BG4 `spec.spl:1904`.
