# Self-hosted backend interpreter refuses `self.field` writes in `me` methods on struct receivers

- **Severity:** P2
- **Found:** 2026-12-13, lane sub4-1214-close (split out of
  `stage2_interp_copyout_spec_segv_over_8g_2026-12-13`)
- **Component:** pure-Simple backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** open

## Reproduction

`me_self.spl`:

```simple
struct P:
    x: i64

impl P:
    me set(v: i64):
        self.x = v

fn main() -> i64:
    var p = P(x: 1)
    p.set(5)
    print("x {p.x}")
    0
```

| Binary | rc | Output |
|---|---|---|
| seed `bin/local/simple run me_self.spl` | 0 | `x 5` |
| Stage 2 `stage2_d96a160` (sha256 `23f794da428d19c2...`) `run me_self.spl` | 1 | `Interpret error ...: struct field assignment through self is not written back to the caller` |

Each run was wrapped in `systemd-run --user --scope -p MemoryMax=10G`. Logs:
`~/.claude/handover/sub4-20261213/me_self_{seed,s2}.log`.

## Mechanism

The refusal is at `src/compiler/70.backend/backend/interpreter_places.spl:582`. It
was added by `3eb13bd1031` and is pinned by `interpreter_backend_walker_slice4_spec.spl:61`.
The interpreter has no receiver copy-back for a `me` method on a struct, so a write
through `self` would be lost. It refuses the write rather than drop it silently.
The missing piece is the receiver analogue of the `mut` parameter copy-out in
`call_hir_function` (`backend_interp_mut_array_param_index_store_lost_2026-12-12`).

## Impact

On Stage 2, `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`
runs 0/50. The spec drives `parse_full_frontend` inside the backend interpreter, and
the frontend's struct `me` methods hit this refusal before parsing returns.
Any program on the self-hosted interpreter that calls a struct `me` method that
writes a field fails the same way.

## Closing gate

1. Implement `me` receiver copy-back. Then `me_self.spl` must print `x 5` on a
   Stage 2 binary.
2. The full `interpreter_mut_param_copyout_spec` must pass on Stage 2. This run is
   still owed from the now-closed
   `backend_interp_mut_array_param_index_store_lost_2026-12-12`, per the Fable
   ruling of 2026-12-13.

## Verification (2026-12-13, lane sub4-s2-me-receiver, in progress)

Fix: branch `work/sub4-s2-me-receiver-20261213`. A `me` method publishes its final
receiver (param 0) through the `mut`-param copy-out (`call_hir_function`,
`interp_copyout_receiver_param`), and `copyout_finish` writes it back to the receiver
place: local, field chain, index, global, or an enclosing `self`. The `store_place`
refusal is removed, and the slice4 pin now expects `int:5`.

On Stage 2 `stage2_2594297` (sha256 `a445e0af488ac1f0...`, built from `259429723dc`):
`run me_self.spl` prints `x 5` (the seed prints the same).
`interpreter_me_receiver_copyback_direct_spec` passes 3/3.
`interpreter_mut_param_copyout_direct_spec` passes 2/2 and
`interpreter_array_index_store_alias_direct_spec` passes 9/9.
The macho specs pass: xray 8/8 (155 s, 5.74 GB, same as before), alias 2/2, item4 11/11.

The specs that run the frontend inside the interpreter now get past the refusal, then
stop at two separate gaps:
- `interpreter_mut_param_copyout_spec` and `interpreter_backend_index_store_owned_spec`:
  [`backend_interp_unbound_extern_allocation_owner_identity_2026-12-13`](backend_interp_unbound_extern_allocation_owner_identity_2026-12-13.md)
  (binding added on the same branch, pending a Stage 2 rebuild).
- `interpreter_backend_walker_slice4_spec`:
  [`specs_import_removed_parser_types_module_2026-12-13`](specs_import_removed_parser_types_module_2026-12-13.md)
  (fails identically before and after; slice4's import fixed on the branch).

Closing gate item 2 (full `interpreter_mut_param_copyout_spec` on Stage 2) is still owed.
