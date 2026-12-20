# nogc Engine2D `backend_lane` lacks shared `helpers_availability` — font-offload backend priority diverges from gc mirror

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status
Resolved — verified fixed 2026-11-25 (see dated note below).

## Severity
Low — routing correctness only for font-offload backend *selection*. Operation-lane
tier routing (which operations run on the drawing vs processing lane) is fully
reconciled between the mirrors; the residual divergence is limited to *which GPU
backend* is chosen for a font-offload candidate set that includes `qualcomm` or
`intel`.

## Summary
The gc mirror `src/lib/gc_async_mut/gpu/engine2d/backend_lane.spl` scores backend
candidates through the shared `std.gpu.engine2d.helpers_availability` module
(`backend_canonical_name` / `backend_canonical_priority` /
`backend_full_preference_order` / …). Its
`engine2d_backend_lane_preferred_font_offload_candidate` uses
`backend_canonical_priority`, which tiers `qualcomm` and `intel`.

The nogc copy `src/lib/nogc_async_mut/gpu/engine2d/backend_lane.spl` has **no**
`helpers_availability` module in its tree. It reuses a local hardcoded
`engine2d_backend_lane_full_preference_order()`
(`["metal","cuda","rocm","vulkan","directx","opencl","opengl","webgpu","cpu_simd","software","cpu"]`)
which omits `qualcomm` and `intel`. Its
`engine2d_backend_lane_preferred_font_offload_candidate` delegates to the general
`engine2d_backend_lane_preferred_candidate(...)`, so a `qualcomm`/`intel` candidate
scores priority `99` and is dropped from font-offload selection.

Note `engine2d_font_offload_backend_order()` (which *does* list qualcomm/intel) is
identical in both copies but is not consulted by the nogc candidate picker.

## Reproduce
Call `engine2d_backend_lane_preferred_font_offload_candidate(["qualcomm"])`:
- gc: returns `"qualcomm"`.
- nogc: returns `""` (dropped).

## Fix options
1. Introduce a `helpers_availability` module under `nogc_async_mut/gpu/engine2d/`
   (or share the existing one across tiers) and route the nogc candidate picker
   through `backend_canonical_priority`, matching gc exactly. Preferred — removes
   the divergence and the hardcoded order.
2. Minimal: have the nogc font-offload candidate picker score via the local
   `engine2d_font_offload_backend_order()` (already qualcomm/intel-aware) instead
   of `full_preference_order`. Contained, but the priority *basis* still differs
   from gc's general canonical order, so it is not a true match.

## Context
Recorded during the nogc↔gc engine2d mirror reconciliation pass (2026-07-06).
Operation-lane tier routing (`vector_font`/`vector_glyph`/`glyph_raster`/
`glyph_blit`/`bitmap_*` → processing lane) was ported to nogc in the same pass;
this backend-priority coupling was left as an explicit divergence rather than
half-ported. Marked at the call site in
`src/lib/nogc_async_mut/gpu/engine2d/backend_lane.spl`.


## 2026-11-25 verification — already fixed (P3 ledger sweep)

The divergence this record describes no longer exists at `origin/release/1.0.0`.
`src/lib/nogc_async_mut/gpu/engine2d/backend_lane.spl` now scores the font-offload
candidate picker through the local `engine2d_font_offload_backend_order()`
(qualcomm/intel-aware) — fix option 2 from this record — and additionally carries
local `_engine2d_backend_canonical_name`/`_engine2d_backend_priority` helpers with
`qualcomm` and `intel` present in both preference-order lists.

Verified by execution on Windows with the tracked `bin/simple.exe`
(`SIMPLE_LIB=src`, run path): the record's exact repro
`engine2d_backend_lane_preferred_font_offload_candidate(["qualcomm"])` returns
`"qualcomm"`; also checked `["intel"]` → `"intel"`, `["qualcomm","cuda"]` →
`"cuda"` (priority order preserved), `["vulkan","qualcomm"]` → `"qualcomm"`,
unknown candidate → `""`. Probe printed `NOGC FONT OFFLOAD PROBE: ALL PASS`.
(The `simple test` entrypoint is currently blocked on this host by the pinned
binary predating seed commit `14a34acbe1e` (`@representation_boundary`), so
verification used the run path.)
