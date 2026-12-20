# ADR-008: Canonical owners for the four WP-00 tier-duplicate capabilities

**Date:** 2026-12-08
**Status:** Accepted
**Context docs:**
`doc/03_plan/app/universal_platform/simple_universal_software_infrastructure_plan_2026-12-08.md`
(§2.3 canonical ownership map, §2.4 no-duplication policy, WP-00),
`doc/04_architecture/lib/runtime_family_tier_defaults.md` (tier rule),
registry `config/api/capability_owners.sdn`,
spec `test/01_unit/app/universal_platform/capability_owner_registry_spec.spl`.

## Context

The WP-00 capability-owner registry listed four capabilities as
`duplicate_candidates`: the same capability appears under several stdlib
tiers and no owner was decided. The plan requires one canonical owner per
capability, chosen on behaviour rather than on name similarity.

Tier rule (`runtime_family_tier_defaults.md`): pure algorithms live in
`common/`; `nogc_async_mut/` is the default tier; any other tier holds only a
deliberate variant (sync fast path, GC arena, noalloc) or a wrapper; a feature
that exists only outside the default tier is closed "wrapper first, port
second".

Import resolution precedence (`src/compiler/99.loader/module_resolver/resolution.spl`,
`TIER_PRECEDENCE`): `nogc_async_mut`, `nogc_sync_mut`, `nogc_async_immut`,
`common`, `gc_async_mut`, `nogc_async_mut_noalloc`. So a bare
`use std.<mod>` binds the `nogc_async_mut` copy when one exists.

**Owner criterion used for all four rows:** the owner is the path that holds
the authoritative *implementation* today (where a fix must be made). A
wrapper is never the owner. Where that path is not the default tier, the
migration note names the port that would move ownership, per the tier rule.

Evidence method: line counts of `*.spl`; reading each non-owner file;
importer counts are files under `src test examples tools` whose line matches
`^\s*(export )?use <prefix>` (`/usr/bin/grep -rlE`, 2026-12-08, base
`origin/work/wp00-capability-registry-20261208` = `db20fcf2ba2`).

## Decisions

### linalg — owner `src/lib/nogc_async_mut/linalg`

| path | size | what it is | importers |
|---|---|---|---|
| `src/lib/nogc_async_mut/linalg` | 7 files, 2,882 lines | the NDArray linear-algebra implementation (`linalg_core`, `simd_ops`, `backend_ops`, `torch_ndarray`; `dot`/`gemv`/`gemm`/`solve`/`inv`/`det`) | `std.linalg` 44 (resolves here), `std.nogc_async_mut.linalg` 1 |
| `src/lib/common/linalg` | 2 files, 215 lines | `blas_provider.spl`: the pure BLAS provider *trait* and error enum; plus `blas_level1_spec.spl` | `std.common.linalg` 4 |
| `src/lib/nogc_sync_mut/linalg` | 8 files, 1,436 lines | `mod.spl` is a one-line `use std.nogc_async_mut.linalg.*`; the rest are BLAS/LAPACK provider backends implementing the common trait (`blas_cpu`, `blas_openblas`, `lapack_cpu`, `lapack_lapacke`, `cuda_blas`, `fortran_wrapper`) | `std.nogc_sync_mut.linalg` 1; backends imported only by each other |
| `src/lib/gc_async_mut/linalg` | 1 file, 2 lines | `export use nogc_async_mut.linalg.*` facade | `std.gc_async_mut.linalg` 1 |

Not a fork: the default tier holds the only NDArray implementation; the
other tiers are a wrapper, a facade, and a provider-backend set that does not
duplicate the NDArray API. Owner = default tier, consistent with the tier rule.

Migration notes (no code moved by this ADR):
- `gc_async_mut/linalg`: stays a facade; nothing to do.
- `nogc_sync_mut/linalg/mod.spl`: a wrapper; keep or delete freely.
  The provider backends are a separate sub-capability ("BLAS provider
  backends") whose contract is `common/linalg/blas_provider.spl`; if they are
  wanted on the default surface, add a `nogc_async_mut` wrapper (wrapper
  first) rather than a second implementation.
- `common/linalg/blas_provider.spl` stays in `common/` (pure trait).
  `blas_level1_spec.spl` is a spec living under `src/lib/`; it belongs under
  `test/` when next touched.
- `common/science_math/linalg.spl` (found after this ADR was drafted) is a
  second dense-matrix kernel set over `[[f64]]` (`mat_mul`; PR #15500 adds
  `mat_det`/`mat_inverse` for Calc CALC-MAT). It is a non-owner: migrate its
  callers to the `nogc_async_mut/linalg` owner (or make it a thin `[[f64]]`
  adapter over the owner) rather than growing it further.
  **Outcome (2026-12-08, caller-migration route):** the adapter route is not
  available — `common/` is tier-neutral (`runtime_family_tier_defaults.md`)
  and no `common/` module imports `nogc_async_mut`; the owner also pulls in
  dynamic-loader/torch backends. So the only caller, Calc
  (`src/app/office/sheets/formula.spl` MMULT/MDETERM/MINVERSE), now imports
  `std.linalg.{gemm, det, inv}` over a row-major F64 `NDArray` directly; the
  owner already had pivoted-LU `det` and solve-based `inv`, so nothing moved
  into it. `gemm`/`try_gemm`/`det`/`inv`/`solve` in
  `nogc_async_mut/linalg/mod.spl` were marked `pub` (they were in the
  package's export list but the module-privacy check rejected them from app
  code). `mat_det`/`mat_inverse` were deleted from `science_math/linalg.spl`
  (zero callers left); its `mat_mul` is marked deprecated for new code and
  stays only for `typed_alloc_linalg_spec`. Sabotaging the owner's gemm
  accumulation turns `calc_matrix_ops_spec` MMULT red (proves delegation).
  Remaining gap: `ndarray_generators` (`zeros`/`full`/`eye`) is module-private,
  so the owner's own `blas_gemm`/`lapack_*` feature specs fail on their
  fixture builders — not fixed here.

### text_layout — owner `src/lib/nogc_sync_mut/text_layout`

| path | size | what it is | importers |
|---|---|---|---|
| `src/lib/nogc_sync_mut/text_layout` | 6 files, 8,996 lines | the only implementation: `font_renderer` (6,345), `font_provider`, `font_rasterizer`, `font_types`, `font_advance_layout`, `font_vector_data` | `std.nogc_sync_mut.text_layout` 114 |
| `src/lib/nogc_async_mut/text_layout` | 4 files, 4 lines | one `export use std.nogc_sync_mut.text_layout.<m>.{...}` per file; does not cover `font_types` or `font_advance_layout` | `std.nogc_async_mut.text_layout` 5 |
| `src/lib/gc_async_mut/text_layout` | 4 files, 4 lines | `export use std.nogc_async_mut.text_layout.<m>.{...}` (wrapper of the wrapper) | `std.gc_async_mut.text_layout` 53 |

Not a fork: one implementation and two re-export layers. The tier rule's
"wrapper first" step is in place, "port second" is not, so the implementation
owner is still the sync tier.

Migration notes:
- Port-second: move the implementation into `nogc_async_mut/text_layout`,
  turn `nogc_sync_mut/text_layout` into the deliberate sync variant or a
  wrapper, and flip this registry row's owner in the same change.
- Until then new code imports `std.nogc_async_mut.text_layout.*` (the
  default-tier surface); the wrapper gap for `font_types` and
  `font_advance_layout` is closed by adding wrapper files, never copies.
- `gc_async_mut/text_layout` (53 importers) stays a facade.

### render_2d — owner `src/lib/gc_async_mut/gpu/engine2d`

| path | size | what it is | importers |
|---|---|---|---|
| `src/lib/gc_async_mut/gpu/engine2d` | 152 files, 89,079 lines | the Engine2D implementation: draw IR, compositor, CPU/SIMD backend, Vulkan/Metal/CUDA/ROCm/DirectX/WebGPU/OpenCL backends, sessions | `std.gc_async_mut.gpu.engine2d` 601 |
| `src/lib/nogc_async_mut/gpu/engine2d` | 18 files, 2,484 lines | migration facade: its `mod.spl` says hosted renderers "remain under `std.gc_async_mut.gpu.engine2d.*` until their own migration slices land"; holds backend traits, lanes, event/draw-IR queues; `backend.spl` must stay field-identical to the gc copy | `std.nogc_async_mut.gpu.engine2d` 39; `std.gpu.engine2d` 262 (resolves here first) |
| `src/lib/common/gpu/engine2d` | 5 files, 1,188 lines | pure kernels: `scalar_oracle` (authoritative 8-bit pixel formula, documented as matching gc `color.spl` `blend()`), `kernel_registry`, `gpu_epoch`, conformance and receipt records | `std.common.gpu.engine2d` 14 |
| `src/lib/nogc_sync_mut/tiny/engine2d` | 2 files, 275 lines | a separate software rasteriser for the tiny ABI (`TinyDrawStreamV1` → `TinyRenderedSurfaceV1`, `Tiny2DBackendV1` port) | `std.tiny.engine2d` 12 |

Not one fork but a staged migration plus two legitimate specialisations. The
renderer implementation, by size and by importers, is the gc tier.

Migration notes:
- `nogc_async_mut/gpu/engine2d` is the default-tier destination; each
  migration slice moves code out of the gc owner (not a copy), and the owner
  row flips to `nogc_async_mut` when the concrete renderers no longer depend on
  GC state. Shared types (e.g. `Engine2DReadback`) must have one definition,
  not two field-identical ones, once a slice lands.
- `common/gpu/engine2d` stays in `common/` as the pure kernel/oracle layer of
  this capability (tier rule: pure algorithms in `common/`); it is a part of
  the owner, not a competitor.
- `nogc_sync_mut/tiny/engine2d` is a deliberate tiny-profile variant with its
  own ABI; it must not grow general Engine2D features. If it ever needs one,
  reuse the common kernels.

### animation_timeline — owner `src/lib/nogc_async_mut/engine/animation/timeline.spl`

| path | size | what it is | importers |
|---|---|---|---|
| `src/lib/nogc_async_mut/engine/animation/timeline.spl` | 162 lines | the implementation (`TimelineKey`, `TimelineTrack`, `Timeline`, `apply_easing`) | `std.nogc_async_mut.engine.animation` 16 |
| `src/lib/nogc_sync_mut/engine/animation/timeline.spl` | 1 line | `export use std.nogc_async_mut.engine.animation.timeline.{...}` | `std.nogc_sync_mut.engine.animation` 3 |
| `src/lib/gc_async_mut/engine/animation/timeline.spl` | 1 line | same re-export | `std.gc_async_mut.engine.animation` 0 |

The whole `engine/animation` package follows the same shape: the sync and gc
copies are re-exports (every file 1 line except the sync `__init__.spl`, 6), the
implementation is the default tier. The registry's two original candidates
were both wrappers; the real implementation was missing from the row.

Migration notes: none required; the wrappers may stay or be deleted.

## Addendum (2026-12-08): the three registry gaps were existing engines

WP-00 must search before declaring a gap. `collaboration_sync`,
`audio_dsp_graph` and `business_journal` were listed `gap`; a search
(`/usr/bin/grep -rli` over `src/` for crdt, operational_transform, lww,
vector_clock, merge3, coauthor, conflict; mixer, audio_graph, AudioNode,
bus, biquad, process_block; journal_entry, ledger, double_entry, debit,
Money, Decimal) found a real, spec-covered implementation for each.
Owner criterion as above, plus: a general lib engine owns over a
domain-specific app adapter.

### collaboration_sync — owner `src/lib/scv/db_reducer.spl`

| path | size | what it is |
|---|---|---|
| `src/lib/scv/db_reducer.spl` (+ `db_patch.spl` 266, `db_remove_wins.spl` 83, `db_conflict_model.spl` 38) | 415 lines | typed ops (`DbOperation`: Create/UpdateFields/Tombstone/set add-remove), versioned `DbPatch` (`base_revision`, `causal_dependencies`, actor counter), CRDT field rules (`FieldMergeRule`: ObservedRemoveSet, AddWinsSet, RemoveWinsSet, AuthorityWins, ScalarConflict), `MergePlan` with `DbConflict`/`DbConflictRecord` (base/local/incoming revisions). Specs `test/01_unit/lib/scv/db_{patch,reducer,remove_wins,conflict_resolution}_spec.spl` |
| `src/app/office/sheets/sync.spl` | 217 | sheet-only op model (`SheetOp` set/clear/hide/unhide), diff/apply |
| `src/app/office/sheets/merge.spl` | 228 | sheet-only cell three-way merge, mine-wins `MergeConflict` |
| `src/app/office/sheets/coauthor.spl` | 60 | revision counter + last-writer-wins over `sync.spl` |

The sheets files are a domain adapter for one document type, not a second
general engine; they stay as recorded non-owners. New collaboration work
(other document types, OT/CRDT text) reuses the scv db patch/reducer model.
Not covered by either: character-level text OT/CRDT
(`src/lib/editor/document/transaction.spl` states it has no OT).

### audio_dsp_graph — owner `src/lib/nogc_async_mut/engine/audio/bus.spl`

| path | size | what it is |
|---|---|---|
| `src/lib/nogc_async_mut/engine/audio/bus.spl` | 215 lines | `BusGraph` of `AudioBusNode` (dB volume, mute, `send_target` routing that must stay a DAG to master, `effect_ids`), `route`, `effective_gain`. Spec `test/01_unit/lib/engine/audio_bus_spec.spl` |
| `src/lib/nogc_sync_mut/engine/audio/bus.spl` | 1 | re-export of the owner (gc tier re-exports via `__init__.spl`) |
| `src/lib/common/media/dsp.spl` | 355 | pure sample-block kernels the graph reuses: `BiquadFilter`, `matrix_mix_frame`, `soft_peak_limiter`, FIR/resampler, FFT/MDCT |

Default tier owns per the tier rule; `dsp.spl` is the `common/` kernel layer,
not a competing graph. Per-period mix (2026-12-08): `BusGraph.render_period`
on the owner takes one fixed-length mono `[f64]` block per `AudioSourceBlock`,
sums sources into their bus, applies `_db_to_linear(volume_db)` (muted bus =
silence), routes child buses into parents deepest-first and returns the master
block; block-length mismatch, unknown bus or no root bus is an `Err`. Spec
`test/01_unit/lib/engine/audio_bus_render_spec.spl` (absolute sample oracles).
Still open, stated: effects are not rendered — `effect_ids` are opaque with no
mapping to a `dsp.spl` kernel, so a bus naming effects is rejected (`Err`),
not passed through; the mix allocates per call (not yet a preallocated,
allocation-free RT callback); mono only (`matrix_mix_frame` is the multichannel
kernel to reuse when channels are added).

### business_journal — owner `src/lib/nogc_sync_mut/enterprise_gl/gl.spl`

| path | size | what it is |
|---|---|---|
| `src/lib/nogc_sync_mut/enterprise_gl/gl.spl` | 218 lines | N-line balanced double-entry journal: `GlLine`, `gl_entry_balanced` (debits == credits, integer cents), insert-only `gl_lines`, `gl_post` guarded command, `gl_account_balance`, `gl_trial_balance`. Spec `test/01_unit/lib/nogc_sync_mut/enterprise_gl_spec.spl` |
| `src/lib/nogc_sync_mut/enterprise_store/records.spl` | 178 | `journal_post_pair` (two-line debit/credit pair into the `journal` table, period-lock guarded) used by goods_sale/restaurant, plus the event log: transactional `outbox_append` and sha256-chained `audit_append` |

Typed money is `Money` (integer minor units + currency) in the frozen
`src/lib/nogc_sync_mut/enterprise_sale/foundation.spl`. The enterprise
verticals are sync-tier only (SQLite SFFI is synchronous); the async
`enterprise_store` is a wrapper, so the tier rule does not move the owner.
The pair-posting `journal` table is a recorded non-owner: new posting code
uses `gl_post`; unifying the two journal tables is follow-up, not done here.

**Outcome (WP-16, 2026-12-08): unified — one journal, one owner.** The
`gl_lines` table is gone; `gl.spl` now owns the single `journal` table
(`gl_setup` applies the same DDL as goods_sale's `sale_004_journal`, and folds
an existing `gl_lines` table into it once, keeping `posted_by` in
`gl_entry_meta`, before dropping it). The pair
writer moved from `records.journal_post_pair` to `gl.gl_post_pair` (period
seam kept: it consumes the read-only `records.period_latest_close`), and
goods_sale, restaurant, procurement and finance settlement call it; `records`
no longer writes journal rows. The owner enforces: `gl_entry_check` returns a
typed `GlEntryCheck` (`Balanced`/`Empty`/`MalformedLine`/`Unbalanced`) and
anything unbalanced is denied `invalid-record` before the unit of work opens
(nothing written; a negative pair is refused, a zero pair is a no-op
success); posting is append-only (an entry id posts once; `gl_reverse` is the
only correction, at most once per original, and leaves the original); amounts
are `i64` minor units, never floats (0.1 + 0.2 posts as exactly 30). Spec
`test/01_unit/lib/nogc_sync_mut/enterprise_gl_journal_owner_spec.spl`
(8/8; balance-check sabotage turns 2 red). Still open: the readers in
finance/payment/procurement/goods_sale fold the owner's table directly
rather than through a GL read API, and `gl_post` itself is not period-checked.

## Addendum (2026-12-08): kernel work packages WP-01, WP-03, WP-04

Each kernel contract landed on an existing owner rather than a new tree. The
registry rows record the owner and the siblings that must not grow a parallel
implementation.

- **app_session** (WP-01, #15515) — `src/lib/common/ui/access_session.spl`,
  re-exported from `common.ui.access`; describe reuses `UiAccessSnapshot`.
  `embedded_runtime.spl` (`AppSession`, frame/config only) and
  `scoped_view_service.spl` (editor view attachment) stay non-owners.
- **async_job_scheduler** (WP-03, #15514) — `PriorityJobScheduler` in
  `src/lib/nogc_async_mut/async/scheduler.spl`, a pure model the executor
  drives. Host/actor/baremetal schedulers are runtime-specific, not
  alternative priority models. Open: deadlines, budgets, DAG, tenant caps.
- **document_transactions** (WP-04, #15513) — compare-and-commit, undo/redo
  and all-or-nothing edits in `src/lib/editor/document/transaction.spl`.
  `registry.spl` (no expected-revision check) and `buffer/undo_manager.spl`
  migrate onto it; svim/office undo stacks are later consumers.

WP-02 (`common/ui/access_semantic.spl`) belongs to the `app_session` family
in `common.ui.access` and gets no separate row.

## Consequences

- The four rows in `config/api/capability_owners.sdn` become `owned` with the
  owners above; every non-owner path in the tables above stays in the
  `candidates` column as a recorded non-owner (the owner itself is removed
  from that list; `nogc_async_mut/gpu/engine2d` is added to render_2d), and
  the spec checks that each still exists and is not the owner.
- A new module implementing one of these capabilities reuses the owner; a
  non-owner path gains code only as a wrapper or as the deliberate variant
  described above.
- Two owners (text_layout, render_2d) are outside the default tier; each has
  a named port that flips its row. Those ports are not scheduled by this ADR.
