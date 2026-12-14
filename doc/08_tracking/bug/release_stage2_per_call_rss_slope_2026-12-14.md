# Release Stage 2 interpreter: per-call allocations (the "55 vs 28 KB/call" slope)

**Filed:** 2026-12-14 (lane sub4-s2-push-own)
**Re-investigated:** 2026-12-14 (lane sub4-call-rss, branch `work/sub4-call-rss-20261214`)
**Status:** open. The release regression in the call path is fixed in source and waiting on a Stage 2 build. The baseline (target ≤ 2 KB/call) is not reached.

## Original report (kept for reference)

The Stage 2 native runtime does not free, so every allocation an interpreted
call makes stays resident. A two-point peak-RSS slope (20k → 60k calls)
measured about 28 KB/call on `stage2_648069e` and about 55 KB/call on
`stage2_1ae6978_ctl`. The probes are
`~/.claude/handover/sub4-20261213/cut/{A,B,C,D}_{20000,60000}.spl`:

| probe | 648069e | 1ae6978_ctl | 21961fd | lane cd60310 |
|---|---|---|---|---|
| B non-mut call | 31.6 KB | 54.8 KB | 57.7 KB | 54.8 KB |
| C `mut n: i64` | 28.9 KB | 55.3 KB | 58.8 KB | 55.0 KB |
| D `mut xs: [i64]`, no push | 27.8 KB | - | - | 56.4 KB |
| A `mut xs: [i64]` + push | 28.0 KB | 56.8 KB | - | 55.5 KB |

Two parts of that report are corrected below:

- the slope did **not** double;
- `1ae6978_ctl` is **not** a release-only control.

## Corrections

### 1. `stage2_1ae6978_ctl` is not release-only

Its embedded paths name `pinned-1ae69785490b`. `1ae6978` is release
`0b92157ebcf` plus two push-lane commits (`f857c5ce58c`, `1ae6978`). The
binary contains code that release lacks:

- `xfer_plan`;
- `interp_callsite_publish`;
- `callsite_take_names`;
- a call from `call_hir_function` to `interp_fn_has_copyout_param`.

So the old claim "present on a release-only control, so the lane does not
cause it" has no support. None of the measured binaries is pure release.

### 2. The "doubling" comes from where the measurement window sits

All allocations go through a pointer registry hash table. The table grows by
doubling: to 512 MB at about 15.46M allocations, and to 1 GB at about 29.24M.
This was traced with an `LD_PRELOAD` malloc shim (clang; scratch only, not
committed) that records the allocation index of every block of 64 KB or more.

- **`1ae6978_ctl`** makes about 549 allocations per call. Both growth steps
  land between 20k and 60k calls, so its two-point slope includes 1.5 GB of
  table.
- **`648069e`** makes about 440 allocations per call. Only the 512 MB step
  falls inside that window.

Probe B, peak RSS in KiB (`/usr/bin/time %M`, `MemoryMax=10G`):

| calls | 648069e | 1ae6978_ctl |
|---|---|---|
| 10k | 601,336 | 3,240,372 |
| 20k | 1,000,720 | 3,687,624 |
| 30k | 1,232,580 | 4,351,972 |
| 40k | 1,782,152 | 4,543,348 |
| 60k | 2,261,060 | 5,880,868 |
| 80k | 3,367,832 | 6,293,176 |

Averaged from 10k to 80k, the slope is **39.5 KB/call** on 648069e and
**43.6 KB/call** on the control. That is about 10% apart, not double. The
curve is a staircase. Within one table size both binaries grow about 20 KB
per call, and 648069e itself shows 55 KB/call between 60k and 80k.

**There is no second retained env or frame copy per call.** The
`free` count is about 6 per call against 440 allocations: the runtime keeps
everything, and the slope is simply allocations per call × (block size +
malloc header + registry entry).

### 3. A separate fixed cost of +2.6 GB, already fixed on release

The control is 2.7 GB above 648069e at only 10k calls. That cost is fixed at
startup, not per call. It comes from 4,120 calls to
`tldr_pack_open_bytes_v1`, each copying a 643 KB array. The seed's
stored-array planner copied `bytes` at every inlined `_tldrp_slice_bytes`
call (`rt_array_copy`: 8 call sites in the control, 0 in 648069e).

This is `release_stage2_parse_rss_jump_7gb_2026-12-14`, fixed in the seed by
`f94e71de4ae` and `d88e3d0f273`, both after `0b92157ebcf`. This bug
does not track it.

## Per-call regression in release source (fixed here)

I counted allocations with the shim, every 97th allocation sampled, from
20k to 60k calls of probe B, and attributed each to its calling function.
648069e makes about 465 allocations per call; the control about 563.

The release part of the difference has one mechanism. The Rust seed
deep-copies a non-`mut` value-struct parameter on entry (site J,
`copy_param_if_value_type`) unless the body is a read-only leaf
(`struct_param_is_read_only_leaf` / `leaf_expr_ok`, `lowering_core.rs`).
That predicate does not admit `rt_enum_payload`.

- **`interp_copyout_param_eligible`.** Release changed
  `case HirTypeKind.Ref(_, _): false` to `case HirTypeKind.Ref(_, mutable): mutable`.
  - The function grew from 244 bytes with 0 `rt_alloc` sites to 1,408 bytes
    with 9 sites: a deep copy of `HirParam`, then `type_`, `kind`, `default`, and so on.
  - It also lost the `param.is_mutable` short-circuit in the
    `call_hir_function` bind loop, so it now runs for every parameter of every call.
  - About 72 allocations per call on the control.
- **`copyout_computed_index`** (`d3bd24d21cb`). It runs for every call argument,
  binds the `Index` payload, and so deep-copies the `HirExpr` argument on
  entry. About 10 allocations per call.
- **Lane only, not release:** the `interp_fn_has_copyout_param` call in
  `call_hir_function` (about 13 per call) and `xfer_plan`, publish and
  `_fast_hir_var_name` (about 17 per call). These belong to the push-ownership lane.

The fix, on `work/sub4-call-rss-20261214`:

- the bind loop reads the copy-out answer inline, so there is no call and no
  entry copy;
- each `copyout_computed_index(x)` call site is gated by
  `interp_copyout_is_index(x)`, which checks the variant only and so is a leaf
  with no copy.

Semantics are unchanged: the inline form computes exactly what
`interp_copyout_param_eligible` computes.

### Stage 2 verification of the fix (build 1, `c2f204db13d`, base release `91d371ef06f`)

`~/.claude/handover/sub4-20261213/stage2_callrss_c2f204db13d9`, measured in
`callrss_measure_c2f204db13d9/`:

- **Allocations per call:** (28,781,178 − 10,781,102) / 40k = **450**, against
  440 on 648069e and 549 on the control. Malloc'd bytes are 34 KB/call
  (648069e: 33.7).
- **Attribution:** `interp_copyout_param_eligible` and `copyout_computed_index`
  no longer appear among the sampled allocation sites.
- **Peak KiB at 10k/20k/30k/40k/60k/80k calls:**
  794,508 / 1,003,636 / 1,244,240 / 1,774,744 / 2,283,592 / 3,351,448.
  - That is **37.4 KB/call** averaged over 10k to 80k (648069e: 39.5;
    control: 43.6).
  - 80k calls peak at 3.35 GB (control: 6.29 GB).
- **Intercept:** the 643 KB pack copies are gone. The 20k peak is 1.0 GB, as
  on 648069e (control: 3.69 GB).
- **Specs on this Stage 2 binary:**
  - `interpreter_mut_param_copyout_direct_spec` passes 2/2.
  - `interpreter_mut_param_copyout_spec` and
    `..._alias_structured_spec` cannot run on any Stage 2 binary built from
    base `91d371ef06f`. It fails to parse its own
    `interpreter_control.spl:1906` (`if val (method, owner) = ...`, from
    `76708040e78`); that is gone from the release tip.
- **Specs on the seed:** with the fix they pass 61/61 and 3/3, and
  `interpreter_me_receiver_copyback_direct_spec` passes 5/5.

### Same class, second pass (`interp_copyout_prepin_needed`)

Build 1 still showed two more release-only entry-copy sites:

- `interp_copyout_prepin_needed`, about 8 allocations per call;
- `copyout_prepin_expr`, about 5 per call. It is called for every method
  receiver (`xs.len()`).

`interp_copyout_prepin_needed` returns false for anything but a Field/Index
chain. So each of the five `copyout_prepin_expr` call sites is now gated by
the leaf `interp_copyout_pin_candidate`, with the same result and no entry
copy.

Stage 2 build 2 (`47b4bc59c47`, rebased on release `5ed626912be`):
`stage2_callrss_47b4bc59c473`, measured in `callrss_measure_47b4bc59c473/`.

- **Allocations per call:** **440**, the same as 648069e (build 1: 450;
  control: 549).
- **Peak KiB at 10k/20k/30k/40k/60k/80k calls:**
  798,076 / 998,900 / 1,236,892 / 1,776,972 / 2,267,216 / 3,354,980.
  That is **36.5 KB/call** averaged over 10k to 80k.
- **Specs on this Stage 2 binary:**
  - the ratchet spec passes 2/2;
  - `interpreter_mut_param_copyout_direct_spec` passes 2/2;
  - `interpreter_me_receiver_copyback_direct_spec` passes 5/5.
- **Specs that cannot run on this Stage 2 binary:**
  - `interpreter_mut_param_copyout_spec` stops with
    `unbound extern function: rt_enum_discriminant`. That is the long-standing
    `extern fn` in `interpreter.spl:35`, which the Stage 2 `run` lane does not
    bind; `interpreter.spl` is unchanged here.
  - `..._alias_structured_spec` stops with `dict key not found` in
    `src/compiler/20.hir`.
  - Both fail inside the lane's own interpretation of compiler modules, before
    any copy-out case runs. Both pass on the seed with this change (61/61 and 3/3).

Ratchet: `test/05_perf/compiler/interp_call_rss/interp_call_rss_slope_spec.spl`.
It checks the peak-RSS slope from 10k to 80k calls against 41,000 B/call.
That budget is a ratchet at the measured value, not the 2 KB target.

## Baseline, still open

About **52%** of 648069e's per-call allocations are entry copies in function
prologues. This counts sampled allocation return addresses that fall before
the first non-`rt_alloc` call in their function. Every hot interpreter entry
point deep-copies its HIR argument on each call, among them `eval_expr`,
`eval_binop_expr`, `exec_stmt`, `exec_assign_stmt` and
`interp_lookup_checked` (first allocations 8, 64 and 16 bytes for a `HirExpr`).

A value-struct parameter that is never written and does not escape does not
need a copy. Getting to about 0 means one of:

- making the site-J entry copy escape-aware in the seed: copy at the store or
  escape point, as `stored_array_copy.rs` does for arrays, per the owner
  decision of 2026-12-05 ("copy only real dup places");
- freeing at frame exit.

That is a seed-wide codegen change. It is not done here, and the ≤ 2 KB/call
target remains open.

## Evidence files (scratch, not committed)

- Shim: `/tmp/claude-1000/s/195037147335/scratchpad/shim/ashim.c`.
- Samples:
  - `old.smp` and `ctl.smp`: every 97th allocation;
  - `big_*_{20000,60000}.smp`: every allocation of 64 KB or more, with its index;
  - `Bc_{10000..80000}.spl`: curve probes.
