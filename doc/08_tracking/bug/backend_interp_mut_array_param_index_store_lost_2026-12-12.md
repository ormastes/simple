# Self-hosted backend interpreter drops indexed stores into a `mut [T]` parameter

- **Severity:** P2 (silent wrong answer: no error, no warning)
- **Found:** 2026-12-12, lane sub4-srcdigest-order, root cause of
  `library_unit_source_digest_order_dependent_on_stage2_2026-12-11`
- **Component:** pure-Simple backend interpreter (`src/compiler/70.backend/backend/`)
- **Status:** closed / fixed 2026-12-13 (Fable ruling; direct spec green on seed and Stage 2 `23f794da...`, see "Closed" below)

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

## Fix (2026-12-12, lane sub4-interp-mut-copyout) — verification pending

Seed-style copy-out in `src/compiler/70.backend/backend/`:
`call_hir_function` publishes the final value of each `mut name: T` parameter
holding an Array/Dict/Struct/Tuple, tagged with the callee frame depth;
`copyout_begin`/`copyout_finish` wrap the Call arm (name fast path, import
alias, `call_function` fallback), StaticMethod, InstanceMethod, UFCS,
StaticCall, trait-method and unresolved user-method sites and store each value
back with `write_back`, best-effort like the seed (a place that cannot take
the store never changes the call result). Only variable-rooted places whose
indices are literals or caller-local variables are written; call-rooted
places and side-effecting or module-level indices are skipped. Non-`mut`
params never write back. Excluded: `x: mut T` (`Ref`), `self`/`me` params and
closures (HIR lambda params are never `mut`). The JIT never runs a container
argument natively (`try_jit_execute` falls back), so it is covered.

Evidence on the seed (`bin/local/simple`, sha256 `c51f041049ac5486`):
`test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` red
5/24 before the fix (the 5 are guard cases), then green; with the review
probes folded in, 32/32. Known gaps as first measured (on the seed `run` lane, which is not
the interpreter oracle; superseded by "Residual gaps re-measured" below):

- two `mut` params bound to the same caller variable are last-wins
  (`two(z, z)` keeps only `b`'s fork; the seed merges the forks);
- a module-level index variable the callee changes (`set0(rows[g])`) is not
  written back at all (the seed snapshots the place before the call);
- a tuple-field place (`set0(t.0)`) is not written back;
- a `mut` call inside a closure body writes the closure's captured copy, not
  the outer variable (closures capture by value here);
- `__add__` dispatch from `+=` does not copy out `mut` params.

Matches the seed: a `val` caller binding passed to a `mut` param is written
back (seed `bin/local/simple run` prints 9 for `val a = [1, 2]; set0(a)`). A self-hosted binary needs a Stage 2 rebuild to
confirm. Interim inline for `70.backend/linker/macho/export_trie.spl`
(`_macho_trie_insert` returns its node array) and `hosted_image.spl`
(dead-strip marks `live` in the caller).

## Residual gaps re-measured and partly closed (2026-12-12, lane sub4-copyout-residual)

**Oracle correction.** The gap list above was measured with the seed's `run`
lane, which never reaches `write_back_mutable_arguments`
(`SIMPLE_DEBUG_WBMA=1 bin/local/simple run` prints no `[wbma-enter]`). The
seed INTERPRETER was measured through `simple test` with every probe in a
top-level fn (an `it` body is itself a lambda, which skews captures), with
`[wbma-enter] func=two|set0|setg|twop|twod|run1|fw|nm` lines confirmed for the probe functions themselves. Where the two seed lanes disagree, the interpreter
is the parity target. Results (seed `c51f041049ac5486`):

| gap | seed `run` | seed interpreter | backend interp now |
|---|---|---|---|
| `two(z, z)` index stores on both `mut [T]` | 78 | 78 (merged) | 78 (was 18) |
| push through both aliases | [1,7,8] | [1,7,8] | [1,7,8] (was index error) |
| same index on both aliases | 82 | 82 (later wins) | 82 |
| struct `mut P` aliases | 78 | 18 (last-wins) | 18 |
| field place `two(h.d, h.d)` | 78 | 18 (last-wins) | 18 |
| dict aliases | 2 keys | 1 key (last-wins) | 1 key |
| `set0(rows[g])`, callee sets module `g = 1` | rows[0] | rows[0] (93) | rows[0] (was skipped, 13) |
| tuple field `set0(t.0)` | 9 | 1 (not written) | 1 |
| closure `\: set0(a)` capture | 9 | 1 (not written) | 1 |
| closure in `mut` fn `\: set0(xs)` | 9 | 1 | 1 |
| `__add__(mut o)` via `+` / `+=` | SEGV (even with no `mut`) | 21 (no copy-out) | 21 (`+=` was `invalid operands for +`) |

Fixes in `src/compiler/70.backend/backend/`:
- `copyout_merge_aliases` (interpreter_calls): a bare caller variable bound
  to >= 2 published `mut` params, and to no other argument, with an Array
  caller value, is merged like the seed's `merge_aliased_mut_array_group`
  (tail append / per-index diff, later param wins / replace) and stored once.
  Other alias groups keep per-param last-wins, as in the seed.
- `copyout_pin_arg_at` / `copyout_pin_place` / `copyout_pin_index`
  (interpreter_control), called INSIDE each arg-eval loop right after that
  argument is evaluated (Call arm, StaticMethod, InstanceMethod, UFCS incl. its
  receiver, StaticCall, trait method): a module-level index variable on the
  argument's Field/Index chain is rewritten to a literal of its current
  Int/Text value, so the store lands where the argument pointed when it was
  evaluated, even when a LATER argument changes the index
  (`set0(rows[g], bump())`, bump sets g = 1: seed 93; the first cut of this
  lane pinned after all arguments and gave 19, overwriting rows[1] with a
  mutated copy of rows[0]; red 19 -> green 93). Only Field/Index arguments
  reach the pin walk; a non-place argument costs one match. On the Call arm
  the first Field/Index argument consults `copyout_pin_gate` once: a
  same-module user fn with no eligible `mut` param skips pinning. A pin costs a
  binding lookup per index variable on the chain plus, for a module-level
  index, a copied HirExpr per pinned chain node and a copied argument list. The
  unresolved user-method site (arguments evaluated elsewhere) pins only when
  every argument is a literal/variable/Field-Index chain over such indices
  (`copyout_pin_args_if_pure`), else fails closed (module-indexed place left
  unwritten). Receiver pins at InstanceMethod / trait / user-method sites were
  dropped: their param 0 is `self`, never published.
- `apply_assign_op` now takes `ctx` and dispatches a struct/class user dunder
  (`eval_binop_dunder`), so `v += a` works like `v + a`; dunders never copy out.

Remaining, stated rather than closed:

- **Open gaps vs the seed `run` lane** (decision D1: the seed interpreter is
  the parity target): tuple-field places (run writes back, 9; backend 1),
  closure captures (run writes the outer variable, 9; backend 1), and struct /
  dict / field-place aliases (run merges, 78 / 2 keys; backend last-wins, 18 /
  1 key).
- **gap 4, lambda forwarding** (`val f = \ys: set0(ys); f(a)`): BOTH seed
  lanes give 9; the backend interpreter gives 1 and the spec pins 1, because
  lambda params are never `mut` and only `mut` params write back (next item).
- **non-`mut` write-back, by policy:** the seed interpreter ALSO
writes back non-`mut` container params (`nm(xs)` with `xs[0] = 9` -> caller
sees 9; a lambda `\ys: set0(ys)` forwards the write, 9). The backend
interpreter keeps "only `mut` params write back" (spec case "does not write a
non-mut param back to the caller", 19; lambda forwarding, 1). Changing that is
an owner/Fable decision, not part of this fix. Decision D2: keep mut-only write-back. The seed `run` SEGV on any user
`__add__` is a separate seed defect.
- **Seed static-method index places:** `K.put(rows[0], 5)` with a `mut`
  first param leaves the caller unchanged on the seed interpreter (13, with or
  without a later index-changing argument); the backend interpreter writes it
  back (93). Pre-existing since #16276, not introduced here; recorded only.

Evidence (first cut): `interpreter_mut_param_copyout_spec.spl` red 7/47 (3 module-index,
3 alias-merge, 1 `+=` dunder; the other 8 new cases were green guards from the
start) -> green 49/49 (a `+=` dunder guard and a two-iteration loop re-pin
guard, 99, added after the red run). The old 33-case spec on the new code is
32/1, the one failure being the intentionally flipped 13 -> 93 expectation. Wall/RSS on seed
`c51f041049ac5486`, 8G scope: the original 33-case spec 18.22 s / 880 MB
before, 18.70 s and 18.57 s / 880 MB on the new code (noise); the full 49-case
spec 24.78 s / 880 MB. The 33-case timing does not exercise the pin walk on
ordinary indexed-argument calls, so its cost there is unmeasured (one match
per argument plus a binding lookup per module-level index name). `mut_param_sift_sweep_spec.spl` 11/11 before and after
(5.64 s -> 5.99 s, 886 MB).

Review round (Fable F1-F6): per-argument pinning red 19 -> green 93 (new
case); spec green 50/50 after the rebase (see the commit). 20k-call loop
`rd(rows[j])` (local index, non-mut `rd`) / `rd(rows[g])` (module index)
through `InterpreterBackendImpl` on the seed, one run each, host load average
30-55 (so dominated by noise): before (6cd00097c8d) 105.7 s / 69.4 s, after
105.7 -> 91.0 s and 69.4 -> 72.9 s, max RSS 877 MB both (one after-run
reported 279 MB, the same runner-path artefact seen once before). No
measurable change at this noise level.

**Stage 2 guard:** re-run the "re-pins a module-level index on every
execution of the same call site" case (99) and the later-argument case (93)
on the Stage 2 binary; they catch a copy-and-assign pin that aliases the HIR
node. Still verification_pending a Stage 2 rebuild.

## Stage 2 verification attempt (2026-12-13, lane sub4-stage2-1214) — blocked, still verification_pending

Stage 2 built from release/1.0.0 `a9cc701fc80` (`--full-bootstrap
--stop-after-stage2 --defer-stage2-compiler-tests --jobs=1`, matrix not run):
`stage2/aarch64-unknown-linux-gnu/simple` sha256 `a37438b3f953e2a4…`, wall
2973 s, Stage 2 compile peak RSS 1.22 GB. It has no `test` command, so the
specs ran through `run` under `MemoryMax=8G`:

- Unmodified tip: both specs fail HIR lowering —
  `src/compiler/10.frontend/core/parser_decls_types.spl: function
  'decl_struct_def' requires argument(s) span_id, but 5 were provided` (the
  seed checks arity only when a call executes, and this function never runs on the seed path; see call_site_arity_never_checked_2026-08-04). Fixed in the same branch (passes the
  per-field bit widths, matching `_ParserDecls/bitfield_aop_arch_decls.spl`).
- `mut_param_sift_sweep_spec`: 11/11 `ok` (542 s).
- `interpreter_mut_param_copyout_spec`: SIGSEGV (rc 139) after all 801
  modules lowered and the enum-contract pass, before any example ran — twice,
  the second with `ulimit -s` 1 GiB (rules out only a main-thread stack overflow). Max RSS
  sat at the 8 GiB cap (8.36-8.41 GB) every run, so true demand is unknown and
  already exceeds the 6 GB build budget. No core captured (apport). The named
  guards (99, 93) therefore did NOT run on Stage 2.
- Seed control (`bin/local/simple` 54d7f96f…, same tree): 50/50.

Todo 1214 stays open until the copy-out spec runs on a Stage 2 binary.

## Stage 2 verification attempt (2026-12-13, lane sub4-s2-segv)

The fixed Stage 2 (`d96a160e0ff`, sha256 `23f794da428d19c2...`) no longer
segfaults on `interpreter_mut_param_copyout_spec`; see
`stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`. The spec still runs
0/50 examples. The first example aborts the run on the interpreter's deliberate
refusal `struct field assignment through self is not written back to the caller`
(`interpreter_places.spl:582`): the compiler frontend the spec drives writes
`self.field` in `me` methods on structs. The status stays verification-pending,
and todo 1214 stays open until `me` receiver copy-back exists. The prepared 1214
patch is in `~/.claude/handover/sub4-20261213/todo1214_prepared.patch` (seed: xray
8/8, alias 2/2, item4 11/11).

The repro from the Reproduction section was run directly on that Stage 2
(`copyout_direct.spl`, extended with the todo 1214 shapes). It prints
`a=z,y b=3 d=9 live10=true m=1,0 g0=6 glen=4`, identical to the seed. The
indexed stores now reach the caller on the self-hosted binary. The named
closing gate is `interpreter_mut_param_copyout_spec` passing on Stage 2, and that
gate is still unmet.

## Closed (2026-12-13, lane sub4-1214-close) — Fable ruling

**Fable ruling:** the direct probe, committed as a standalone spec and passing on
the seed and on Stage 2, closes this bug. The full
`interpreter_mut_param_copyout_spec` cannot run on Stage 2 for a separate reason:
it drives `parse_full_frontend` inside the backend interpreter, which refuses
`self.field` writes in `me` methods on structs. That spec run on Stage 2 is still
owed. Its gate moves to
`backend_interp_me_struct_receiver_no_copy_back_2026-12-13`.

Gate spec: `test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl`.
It has two examples:

1. The probe line `a=z,y b=3 d=9 live10=true m=1,0 g0=6 glen=4`. It covers indexed
   stores, push, a nested `mut [[bool]]` store, and a recursive helper.
2. A struct-element read-modify-write through `mut [CoTrieNode]` in a recursive
   helper (the `_macho_trie_insert` shape). Expected:
   `len=6 hits=3,2,1,1,1,1 k0=2`.

| Binary | Command (each wrapped in `systemd-run --user --scope -p MemoryMax=10G`) | rc | Result |
|---|---|---|---|
| seed `bin/local/simple` (57,025,416 B, 2026-12-12 16:14) | `simple test <spec>` | 0 | `Results: 2 total, 2 passed, 0 failed` |
| Stage 2 `stage2_d96a160` (sha256 `23f794da428d19c2...`) | `stage2_d96a160 run <spec>` (this slim-core binary has no `test` command: `CORE-E-OPTIONAL-TOOL`) | 0 | both examples `... ok` |
| Stage 2, negative control (`k0=2` changed to `k0=7`) | `stage2_d96a160 run <copy>` | 0 | example 2 `FAILED: Expected ... k0=7, got ... k0=2` |

The negative control shows that the Stage 2 `run` lane really compares values. It
also shows that the `run` lane's rc is 0 even when an example fails, so read the
per-example lines, not the rc (tracked as `stage2_run_spec_failed_examples_exit_zero_2026-12-13`). Logs: `~/.claude/handover/sub4-20261213/direct_spec_{seed,s2,s2_negative}.log`.

Todo 1214 (remove the macho local-array workarounds) is still open. The prepared
patch passes on the seed (xray 8/8, alias 2/2, item4 11/11). On Stage 2, `run`
with MemoryMax=10G gives alias 2/2 and item4 11/11, but the xray run is SIGKILLed
(rc 137) after 3 of 8 examples. The unpatched tree is killed at the same point, so
the blocker is Stage 2 RSS (`stage2_interp_copyout_spec_segv_over_8g_2026-12-13`),
not the patch. The patch is not committed. Summary:
`~/.claude/handover/sub4-20261213/macho_patched_summary.txt`.

One residual divergence was found and filed separately as
`backend_interp_copyout_skips_call_computed_index_2026-12-13` (P2). In
`set0(rows[pick()])`, Stage 2 leaves `rows[0][0] = 1` and the seed gives `9`.
