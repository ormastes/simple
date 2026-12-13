# Self-hosted backend interpreter has no runtime binding for `rt_allocation_owner_identity_v1`

- **Severity:** P2
- **Found:** 2026-12-13, lane sub4-s2-me-receiver (verification of
  `backend_interp_me_struct_receiver_no_copy_back_2026-12-13`)
- **Component:** pure-Simple backend interpreter extern ABI binding
  (`src/compiler/70.backend/backend/interpreter_calls.spl`, `try_owned_run_abi_typed`)
- **Status:** open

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
