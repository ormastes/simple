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
