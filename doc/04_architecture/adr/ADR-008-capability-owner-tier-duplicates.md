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
