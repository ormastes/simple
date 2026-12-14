# Self-hosted backend interpreter has no runtime binding for `rt_allocation_owner_identity_v1`

- **Severity:** P2
- **Found:** 2026-12-13, lane sub4-s2-me-receiver (verification of
  `backend_interp_me_struct_receiver_no_copy_back_2026-12-13`)
- **Component:** pure-Simple backend interpreter extern ABI binding
  (`src/compiler/70.backend/backend/interpreter_calls.spl`, `try_owned_run_abi_typed`)
- **Status:** closed (2026-12-14, Stage 2 direct probe + spec case)

## Reproduction

```sh
cd <checkout at work/sub4-s2-me-receiver-20261213, 259429723dc>
systemd-run --user --scope -p MemoryMax=10G \
  <stage2> run test/01_unit/compiler/backend/interpreter_backend_index_store_owned_spec.spl
```

| Binary | rc | Output |
|---|---|---|
| Stage 2 `stage2_2594297` (sha256 `a445e0af488ac1f01e8df1c5b1de2be168d2162279f403d8c1c7e64157002a93`) | 1 | `Interpret error in test.01_unit.compiler.backend.interpreter_backend_index_store_owned_spec: unbound extern function: rt_allocation_owner_identity_v1 (no runtime binding) at :13:8` (325.6 s, peak 5,807,156 KiB) |
| Stage 2 `stage2_6db3fc7` (sha256 `74879bd2079f1d05...`) | 1 | stops earlier at the `me` receiver refusal (`struct field assignment through self is not written back to the caller`), which hid this gap |

Log: `~/.claude/handover/sub4-20261213/me_lane/s2_after_2594297/interpreter_backend_index_store_owned_spec.log`.

## Mechanism

The spec drives `parse_full_frontend` inside the backend interpreter. The frontend
calls `allocation_owner_key_v1()` (`src/lib/nogc_sync_mut/sffi/allocation_owner.spl:24`),
which calls the body-less `extern fn rt_allocation_owner_identity_v1() -> i64`
(`allocation_owner.spl:13`). The interpreter's owned-run ABI table has no entry for it,
so `call_hir_function` raises `unbound extern function` (owner decision 2026-12-04:
an unbound extern raises, never returns nil — confirmed: it raises, rc 1).
A pure-Simple definition exists at `src/runtime/simple_core/core_memory.spl:329`
and a C one in `src/runtime/runtime_native.c`; neither is reachable from the
interpreter's binding table.

## Closing gate

`interpreter_backend_index_store_owned_spec` runs past this call on a Stage 2 binary
(the extern is bound to the allocator's real owner identity; no zero backfill).

## Progress (2026-12-13, lane sub4-s2-me-receiver)

The binding was added in `interpreter_run_abi.spl` on branch
`work/sub4-s2-me-receiver-20261213` (`5fc67046a9b`). It forwards to the host
`allocation_owner_key_v1()`, never a zero.

Stage 2 `stage2_5fc6704` (sha256 `5283886b1a3527394376e614eb28b653854af8ae833e8537b6b8d590fdea0ce9`)
gets past that call. `interpreter_mut_param_copyout_spec` then stops at the next unbound
extern: `unbound extern function: rt_array_free (no runtime binding) at :38:8`
(372 s, 5,961,248 KiB).

`rt_array_free<T>` is declared in `20.hir/hir_lowering/module_surface_registry_index.spl:18`
and `10.frontend/core/_ParserDecls/enum_module_body.spl:1565`. This is a class problem:
the interpreted frontend and HIR declare explicit-free and ownership externs that the
interpreter ABI table does not bind. Bind them as a set, with a census of the externs in
the spec's module closure against the `interpreter_run_abi` table, rather than one per
Stage 2 rebuild. Stays open.

## Stage 2 verification (2026-12-14, lane sub4-s2-me-topup)

The binding is in `42e84544b46` (`interpreter_run_abi.spl`). It forwards to the host
`allocation_owner_key_v1()` and never returns zero. A direct probe and a direct-spec case
call `allocation_owner_key_v1()`:

| Stage 2 | Result |
|---|---|
| `stage2_6db3fc7` (sha256 `74879bd2079f1d05`, no binding) | rc 1, `unbound extern function: rt_allocation_owner_identity_v1` (raises, never nil) |
| `stage2_9fc1eef` (sha256 `21842ff93135c90c`, built from `9fc1eef0872`) | rc 0, `AOK valid=true`; `interpreter_me_receiver_copyback_direct_spec` 4/4 (33.7 s, 0.85 GB) |

The next unbound externs in the frontend-in-interpreter chain are tracked under
[`interp_frontend_gap_chain_2026-12-14`](interp_frontend_gap_chain_2026-12-14.md).
