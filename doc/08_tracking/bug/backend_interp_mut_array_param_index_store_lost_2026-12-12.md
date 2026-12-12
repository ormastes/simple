# Self-hosted backend interpreter drops indexed stores into a `mut [T]` parameter

- **Severity:** P2 (silent wrong answer: no error, no warning)
- **Found:** 2026-12-12, lane sub4-srcdigest-order, root cause of
  `library_unit_source_digest_order_dependent_on_stage2_2026-12-11`
- **Component:** pure-Simple backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** open

## Reproduction

Binary: the stage2-admitted self-hosted
`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
(sha256 prefix `b7e200439cbbe154`), `systemd-run --user --scope -p MemoryMax=6G <bin> run probe.spl`:

```simple
fn set_mut(mut items: [text]):
    items[0] = "z"
fn push_mut(mut items: [text]):
    items.push("p")
fn set_i64(mut xs: [i64]):
    xs[0] = 9

fn main() -> i64:
    var a = ["x", "y"]
    set_mut(a)            # stage2: x,y   seed: z,y
    var b = ["x", "y"]
    push_mut(b)           # stage2: x,y,p seed: x,y,p
    var d = [1, 2]
    set_i64(d)            # stage2: 1     seed: 9
    0
```

The Rust seed (`bin/local/simple`, sha256 prefix `c51f041049ac5486`) writes the
indexed store back to the caller; the self-hosted interpreter does not. `push`
through the same parameter does propagate, so the two paths disagree. Indexed
stores into a *local* array work on both binaries.

## Mechanism

- `call_hir_function` (`interpreter_calls.spl`, the parameter-binding loop)
  binds every argument by value with `ctx.env.define(param.name, value)`.
  It never consults the parameter's `mut` mode and does no write-back after
  the call.
- `assign_compound_place` (`interpreter_places.spl`, the `Value.Array` arm of
  `HirExprKind.Index`) builds a new array (`updated[idx] = assigned`,
  `backend_value_array_v1(updated)`) and `store_place`s it into the callee's
  own binding. The caller's array is never touched.
- `push` through the same parameter is observed to reach the caller (not
  traced; presumably it mutates shared backing storage in place).

This is a different lane from
`mut_param_annotation_no_reference_propagation_2026-07-20`, which fixed `mut`
write-back in `50.mir` lowering (native/JIT); the HIR backend interpreter that
`<bin> run` uses was not covered.

## Impact

`src/` has ~327 `mut x: [..]` parameter sites. Any helper that swaps or stores
by index through such a parameter silently does nothing when run on a
self-hosted binary. First observed victim: the heap sort in
`canonical_identity_sort_texts`, which returned its input order and made
`library_unit_source_digest_v1` (and every cache identity using the sort)
depend on entry order. That helper was rewritten to sort a local array
(lane sub4-srcdigest-order), which works around this defect but does not fix it.

## Fix direction

Honour `mut` parameters in `call_hir_function` / `call_closure`: bind the
argument as a `Value.Ref` to the caller's place (or record the place and write
the final parameter value back on return), matching the seed and the `50.mir`
write-back. The fix needs a Stage 2 rebuild to verify on a self-hosted binary.

## Prevention

Add a spec that runs the probe above (indexed store, `push`, and an `i64`
element store through a `mut` array parameter) and require it to pass on a
self-hosted binary, not only on the seed.

Candidate existing specs to run on a self-hosted binary first (written for the
seed-interpreter variants of this class):
`test/01_unit/compiler/interpreter/aliased_param_writeback_spec.spl`,
`test/01_unit/compiler/interpreter/module_var_mut_array_param_write_spec.spl`.
No existing record covers the `70.backend` lane (checked rc71/p4/hir-provider
interpreter records on 2026-12-12).

## Swept cache/seal heap sorts (lane sub4-mut-sift-sweep, 2026-12-12)

Same workaround as `canonical_identity_sort_texts`: the sift-down is inlined
over the sort's own local array (identical comparator and swap sequence, so
output order is byte-identical on the seed). Each had returned `d,c,b,a,e` for
input `e,d,c,b,a` on stage2 `b7e200439cbbe154`:

| file | removed helper |
|------|----------------|
| `src/compiler/80.driver/cache/action_key.spl` | `action_dep_sift_down` |
| `src/compiler/80.driver/driver_build/unit_action_key_v1.spl` | `_unit_dep_sift_down_v1` |
| `src/compiler/80.driver/driver_build/incremental.spl` | `incremental_sift_down` (now delegates to `canonical_identity_sort_texts`, same comparator) |
| `src/compiler/80.driver/scv/snapshot_v2.spl` | `scv_snapshot_sift_text_v2`, `scv_snapshot_sift_file_v2` |
| `src/compiler/80.driver/scv/build_capture_v1.spl` | `build_sift_entries_v1` |
| `src/compiler/80.driver/scv/compile_snapshot_values_v1.spl` | `scv_compile_snapshot_sift_down_v1` |
| `src/compiler/99.loader/completeness_seal/seal.spl` | `_seal_sort_sift_down` |
| `src/compiler/99.loader/completeness_seal/manifest.spl` | `_manifest_key_sift_down` |
| `src/compiler/35.semantics/forbidden_io_validation.spl` | `forbidden_io_sift_down` |
| `src/lib/common/source_change/reconcile_v1.spl` | `source_reconcile_sift_down_v1` |

Spec: `test/01_unit/compiler/cache/mut_param_sift_sweep_spec.spl` (seed `test`: 11/11).
On stage2 the whole spec (714 modules) is OOM-killed under a 6G cap, so red/green
there was taken from per-family `<bin> run` probes importing the same functions:
red `d,c,b,a,e` for all 12 sorts before, `a,b,c,d,e` after; control
`canonical_identity_sort_texts` sorted in both runs.

Not swept (still exposed on a self-hosted binary until the interpreter is
fixed): a static scan of `src/compiler` + `src/lib` for functions that
index-store into a `mut [T]` parameter found ~108 more, mostly
`src/lib/gc_async_mut/gpu/**` (46), `src/lib/common/encoding/**` (32, sfnt
hinting incl. `sfnt_af_latin.spl` `_sort`), UI sorts (`widget_draw_ir.spl`
`_sort_nodes_by_z`, `widget_hit.spl` `_hit_sort_floating_asc`), and in the
compiler `70.backend/linker/macho/export_trie.spl` `_macho_trie_insert` and
`macho/hosted_image.spl` `_macho_hosted_mark_reloc_target` — the Mach-O ones
are probable wrong-output bugs on a self-hosted linker run. The interpreter
fix (honour `mut` params in `call_hir_function`) remains the real remedy.
