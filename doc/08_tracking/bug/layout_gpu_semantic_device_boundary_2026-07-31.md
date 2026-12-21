# Complete the GPU layout semantic/device boundary

Status: verification_pending — concrete boundary, provenance, cache, gap/padding, and pre-shaped line-break slices verified on GB10 CUDA; Stage-4 WPT corpus pending

The layout framework must not publish `hybrid_vector_gpu` from policy or
oracle copying.

Implemented on 2026-07-31:

- typed topology, box, flex, grid, viewport, track, and admission contracts;
- CPU-oracle boxes moved to a snapshot verification channel rather than node
  semantics;
- a CUDA consumer port with real semantic upload, PTX dispatch,
  synchronization, geometry readback, and exact oracle comparison;
- pre-dispatch rejection for unsupported semantics; and
- live fixed-root and one-level block/flex/grid device evidence;
- bounded absolute positioning and overflow/scroll extent kernels; and
- Latin line-break dispatch with complex-script pre-submission rejection.

Remaining fix:

1. Run the WPT-derived parity corpus with the production self-hosted CLI when
   a complete Stage4 binary is available.
2. Expand beyond the intentionally bounded one-level/fixed-track GPU admission
   slice only as new parity cases require it.
3. Add shaped complex-script line breaking after a semantic shaping contract
   exists; those scripts currently reject before GPU submission.

Outside the implemented slice, GPU remains a candidate and falls back with an
explicit reason before device submission.

## 2026-08-09 re-verification (worktree agent)

Re-read this doc against the current worktree; no `bin/simple` self-hosted
binary is deployed there (gitignored symlink target, as expected for an
isolated worktree) and the doc's own remaining item 1 explicitly requires "the
production self-hosted CLI when a complete Stage4 binary is available" — that
precondition is unmet here and in the main repo alike. Items 2 and 3
(expanding the bounded GPU admission slice; shaped complex-script line
breaking pending a semantic shaping contract) are scoped feature growth, not
defects with a bounded root-cause fix. **Confirmed ARCHITECTURAL-OPEN** —
status and remaining-work list left unchanged as an accurate characterization;
no code change made.

## Triage 2026-08-17 (lane m7c_lib_async) — UNVERIFIED on this host

Enhancement-shaped (bounded device slices) and needs GPU hardware to validate. Not reproduced and not closed: this lane could neither exercise the path nor
find content-level evidence of a fix. Recording UNVERIFIED explicitly so it is
not mistaken for either a live confirmation or a close.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Released stale 2026-11-09 `NONE` `fixing` claim back to `open` via `bug-claim.shs release`.
- Verified `test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_spec.spl --mode=interpreter` -> `1 total, 1 passed, 0 failed`.
- Remaining architectural work (Stage4 self-hosted WPT parity corpus, bounded slice expansion, complex-script shaping contract) stays `open`.

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- Ran `simple.exe run test/01_unit/lib/gc_async_mut/gpu/browser_engine/layout_spec.spl` (`Simple v1.0.0-rc.1`, `SIMPLE_LIB=.../src`): exited `1` with `Interpret error ... unresolved method call: lower (receiver kind text) at src/lib/gc_async_mut/gpu/browser_engine/dom.spl:438:14` (`rc.71` interpreter lacks `.lower()` on `text`).
- Remaining architectural work (Stage4 self-hosted WPT parity corpus, bounded slice expansion, complex-script shaping contract) stays `open`.

## Update 2026-12-21 (GPU separated lane, `linux_aarch64_gb10`, `IMPL_SHA=84b4d3bc83478281388d6a97ea01e24de2943196`)

- Restored 12 device provenance fields on `LayoutExecutionProof`, cached `CudaSession` reuse (`web_cuda_cached_layout_execution_port`, `set_oracle_boxes`, `shutdown`, `init_with_retry()`), real device timing/checksum/allocation telemetry, 76B gap/padding PTX slice, and pre-shaped complex-script CUDA line breaking (fail-closed `cuda-line-break-unshaped-complex-script` when unshaped).
- Fixed `web_layout_manager_wpt_parity_spec.spl` (raw CSS strings, retained artifacts on incremental run, descendant-directed `_wpt_expected_visited`).
- Verified: `layout_spec.spl` **1/1 PASS**, `browser_renderer_software_no_gpu_spec.spl` **4/4 PASS**, `web_layout_cuda_live_spec.spl` **11/11 PASS** (`device_p50_us=841`, `host_p50_us=8367`), `web_layout_manager_wpt_parity_spec.spl` **3/3 PASS**.
- Status: **verification_pending** (pending Stage-4 pure-Simple CLI WPT parity run). Evidence: `doc/08_tracking/evidence/gpu_lane_rel100_2026-12-21.md`.
