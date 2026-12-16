# Self-hosted interpreter skips copy-out when the `mut` argument's index is computed by a call

- **Severity:** P2 (silent wrong value: no error, no warning)
- **Found:** 2026-12-13, lane sub4-1214-close (guard 99 snippet of
  `interpreter_mut_param_copyout_spec`, run directly)
- **Component:** pure-Simple backend interpreter copy-out
  (`src/compiler/70.backend/backend/interpreter_control.spl`, `copyout_place_kind` / `copyout_stable_index`)
- **Status:** closed (2026-12-14, Stage 2 direct specs; Fable ruling)

## Reproduction

`g99.spl`:

```simple
var hits: i64 = 0

fn pick() -> i64:
    hits = hits + 1
    0

fn set0(mut xs: [i64]):
    xs[0] = 9

fn main() -> i64:
    var rows = [[1, 2], [3, 4]]
    set0(rows[pick()])
    print("r={hits} rows00={rows[0][0]}")
    0
```

| Binary | rc | Output |
|---|---|---|
| seed `bin/local/simple run g99.spl` | 0 | `r=1 rows00=9` |
| Stage 2 `stage2_d96a160` (sha256 `23f794da428d19c2...`) `run g99.spl` | 0 | `r=1 rows00=1` |

Each run was wrapped in `systemd-run --user --scope -p MemoryMax=10G`. Logs:
`~/.claude/handover/sub4-20261213/g99_{seed,s2}.log`.

## Mechanism

`copyout_place_kind` (`interpreter_control.spl:1989`) returns 0 ("not a place
copy-out may store into") for an `Index` whose index fails `copyout_stable_index`.
A call such as `pick()` fails that check, because re-evaluating it in `write_back`
would re-run the side effect. A place of kind 0 is never written, so the
write-back is skipped completely. `pick()` runs
once on both binaries (`r=1`), but only the seed stores `9` into `rows[0]`.
The 2026-12-12 notes recorded this as "g99 rows not written back by design". It
is still a silent divergence from the seed, which is the parity target (decision D1).

## Fix direction

Evaluate the index once, keep the resulting integer as the pinned place, and
write back to that element. Do not re-evaluate the index expression and do not
skip the write-back.

## Closing gate

`g99.spl` prints `r=1 rows00=9` on a Stage 2 binary. Guard 99 in
`interpreter_mut_param_copyout_spec` is updated to expect the write-back.

## Implementation follow-up

For an argument of the form `rows[pick()]`, argument evaluation now captures
the integer or text key and constructs a literal index for the existing
write-back path. Unresolved methods pin arguments as they are evaluated.
Guard 99 checks the hit count and both rows. The spec also checks independent
selectors and a later argument changing an earlier module index.

A direct Cranelift probe used the production capture methods with reduced
HIR and value types and a test evaluator. It observed one selector invocation
and the expected literal index. The Stage 2 gate above remains outstanding.
This change targets arguments with a computed outer index. Computed indices
inside a further field or index chain and method receivers remain separate.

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
