# Self-hosted backend interpreter refuses `self.field` writes in `me` methods on struct receivers

- **Severity:** P2
- **Found:** 2026-12-13, lane sub4-1214-close (split out of
  `stage2_interp_copyout_spec_segv_over_8g_2026-12-13`)
- **Component:** pure-Simple backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** closed (2026-12-14, Stage 2 direct specs; Fable ruling)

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

## Implementation follow-up

The backend now uses the HIR method mutability flag and a frame-local
marker to authorize struct receiver stores. It publishes the resulting
receiver as argument zero through the existing copy-out path. Instance,
trait and unresolved struct calls pin the receiver before argument evaluation.

The walker regression now expects 5 and covers a nested receiver with a
mutable argument, indexed receivers and ordinary method refusal. Direct
Cranelift probes with a reduced Value enum passed the five eligibility
cases. Those probes do not execute the full backend. Both Stage 2 gates
above remain outstanding.

## Stage 2 verification (2026-12-14, lane sub4-s2-me-topup)

Landing tip `9fc1eef0872` on `work/sub4-s2-me-topup-20261213` (receiver prepin,
`rt_allocation_owner_identity_v1` binding, slice4 `ParserModule` import, and the split
self-store rule). Stage 2 `stage2_9fc1eef` (sha256 `21842ff93135c90c`) was built from that
exact tip. Each spec ran alone under `systemd-run --user --scope -p MemoryMax=10G` with
`/usr/bin/time %M`:

| Spec | Result | Wall | Peak |
|---|---|---|---|
| `interpreter_me_receiver_copyback_direct_spec` (including `ps[pick()].set`, g99) | 3/3 | 47.6 s | 0.99 GB |
| `interpreter_mut_param_copyout_direct_spec` | 2/2 | 36.2 s | 0.84 GB |
| `interpreter_array_index_store_alias_direct_spec` | 9/9 | 34.0 s | 1.08 GB |
| `macho_internal_linker_darwin_flags_xray_spec` | 8/8 | 148.8 s | 5.36 GB |
| `coff_macho_alias_subsection_prevention_spec` | 2/2 | 34.4 s | 0.84 GB |
| `item4_linker_macho_dylib_spec` | 11/11 | 37.0 s | 1.17 GB |

Closed on the direct specs. The full frontend-in-interpreter specs (copy-out,
index_store_owned, slice4) are tracked in
[`interp_frontend_gap_chain_2026-12-14`](interp_frontend_gap_chain_2026-12-14.md) and
[`interp_frontend_hir_lowering_rss_over_6gb_2026-12-14`](interp_frontend_hir_lowering_rss_over_6gb_2026-12-14.md).
