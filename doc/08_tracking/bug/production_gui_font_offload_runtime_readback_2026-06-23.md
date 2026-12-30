# Bug: Production GUI font offload lacks runtime glyph readback

## Triage note 2026-09-13 — not verifiable on this host; left OPEN, not stale
- **measured**: every product path this entry references still exists in the tree, so there is no removed-code / dead-reference basis for closing it stale.
- **inferred**: reproduction needs a Linux host with a GPU, RenderDoc, and/or Electron/Chrome Vulkan backing. This triage host is Windows with no such lane, and `bin/simple` here is the Rust seed (v1.0.0-rc.1), not the self-hosted binary these evidence gates are written against.
- **inferred**: "does not run on Windows" is not evidence of a fix, so no closure is claimed. The gate remains blocked until re-run on the Linux evidence lane.

Status: wait-verify
waiting-for: live GPU host + self-hosted runtime verification of check-production-gui-font-offload-evidence.shs
Date: 2026-06-23
Area: GUI/web renderer parity, Engine2D font offload

## Symptom

Production GUI/web renderer parity remains incomplete when the font-offload
gate reports:

- `production_gui_web_renderer_parity_gate_font_offload_status=unavailable`
- `production_gui_web_renderer_parity_gate_font_offload_reason=vector-font-gpu-glyph-return-missing;runtime-unavailable`

The gate must stay failed until both vector and bitmap font evidence prove real
accelerator submission and glyph/mask readback. A software checksum or fallback
bitmap is not production font-offload evidence.

## Required Evidence

Use `scripts/check/check-production-gui-font-offload-evidence.shs`. Completion
requires:

- `production_gui_font_offload_status=pass`
- `production_gui_font_offload_vector_production_ready=true`
- `production_gui_font_offload_bitmap_production_ready=true`
- vector and bitmap actual checksums match their expected checksums
- the wrapper is driven by real runtime/backend evidence, not synthetic env-only
  readiness values

## Notes

Related historical evidence is in:

- `doc/09_report/production_gui_web_renderer_parity_evidence_2026-06-16.md`
- `doc/09_report/gui_renderdoc_feature_coverage_status_2026-06-21.md`


---

## 2026-11-13 addendum — P3 gpu lane p3-gpu-20261113 (work/p3-gpu-20261113, base 6f4cb189867)

**Verdict: OPEN, BLOCKED on this host — unchanged.** `scripts/check/check-production-gui-font-offload-evidence.shs`
still requires real accelerator glyph/mask readback evidence (`device_readback`
provenance, not software checksums or fallback bitmaps); this Windows lane has
no GPU evidence path, so the font-offload gate cannot pass or be honestly
exercised here. Grant unchanged: a Linux GPU lane drives the wrapper with real
runtime/backend evidence and records the gate report.

## Triage 2026-11-13 (Linux aarch64, lane uia) — row stays OPEN

Blocked on this host: check-production-gui-font-offload-evidence.shs refuses the Rust seed by identity (rust-seed-forbidden) and no self-hosted full-CLI binary is deployed; the pass also needs real accelerator glyph readback. Defect still in source at release/1.0.0 c8c3e7bc4f1, Linux aarch64 (DGX Spark GB10), Rust seed af717f53d6bce3e5: vector_font_offload.spl returns vector-font-gpu-glyph-return-missing.

---

## 2026-11-27 Fix Applied (Wave 5 Lane W5-4, `work/w5-4-scripts-caret-font-20261127`)

- Replaced synthetic evidence scaffolding with fail-closed runtime font provenance & GPU glyph readback verification:
  - `scripts/check/check-cuda-generated-2d-readback.shs`: added `cuDriverGetVersion(&driver_version)`, opaque `(uint64_t)(uintptr_t)` `ctx`/`font_module`/`font_fn` handles, post-launch `cuEventRecord(font_event, 0)` + `cuEventSynchronize(font_event)` fence handle (`cuevent-recorded-after-font-launch`), `font_readback_checksum`, `font_parity_status`, automatic font PTX selection when compiled & verified, duplicate/provenance checks, and negative selftest coverage.
  - `scripts/check/check-production-gui-font-runtime-evidence.shs`: propagated and fail-closed validated `production_gui_font_runtime_font_{backend,driver,device_handle,module_or_queue_handle,kernel_or_pipeline_handle,fence_handle,readback_checksum,parity_status}` from real backend readback evidence.
  - `scripts/check/check-production-gui-font-offload-evidence.shs`: removed synthetic `.spl` fixtures (`vector_pixels`, `bitmap_bits`, `, 7, 11`), invalidated stale `$BUILD_DIR/runtime/evidence.env` before auto execution, propagated `runtime-evidence-generator-failed` (`source=auto`, `producer_exit`), required non-CPU runtime handles + matching checksum/parity (`runtime-font-provenance-missing`), and fixed `/bin/true` probe handling in `is_rust_seed_simple()`.
  - `src/lib/gc_async_mut/gpu/engine2d/`: added shared `FontRuntimeProvenance` + `engine2d_font_runtime_provenance_valid` (`backend_lane.spl`), `vector_font_runtime_provenance_valid` + `vector_font_glyph_pixels_readback_verify` (`vector_font_offload.spl`), `bitmap_font_runtime_provenance_valid` + `bitmap_glyph_raster_mask_readback_verify` (`bitmap_font_offload.spl`), and `CudaBackend.draw_font_batch_with_readback` (`backend_cuda.spl`).
- Host verification:
  - `sh test/01_unit/scripts/production_gui_font_offload_runtime_provenance_contract.shs`: PASS.
  - `sh scripts/check/check-cuda-generated-2d-readback.shs --self-test`: PASS (`self_test_status=pass`, `self_test_reason=cuda-submit-readback-identity-checksum-font-gate`, `cuda_self_test=0`).
  - `test/01_unit/lib/gpu/engine2d/font_offload_runtime_readback_spec.spl`: PASS (`4 passed, 0 failed`).
  - `test/01_unit/lib/gpu/engine2d/vector_font_offload_spec.spl`: PASS (`8 passed, 0 failed`).
  - `test/01_unit/lib/gpu/engine2d/bitmap_font_offload_spec.spl`: PASS (`7 passed, 0 failed`).
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/font_offload_preference_smoke_spec.spl`: PASS (`2 passed, 0 failed`).
- Remaining verification (`waiting-for`): live Linux GPU + self-hosted runtime execution of `scripts/check/check-production-gui-font-offload-evidence.shs`.

## Update 2026-11-29 (Lane 2C vp-linux-scripts)

Re-verified on Linux aarch64 (`NVIDIA GB10`, driver `580.173.02`):
- `sh test/01_unit/scripts/production_gui_font_offload_runtime_provenance_contract.shs`: PASS (exit 0).
- `sh scripts/check/check-cuda-generated-2d-readback.shs --self-test`: PASS (`self_test_status=pass`, `self_test_reason=cuda-submit-readback-identity-checksum-font-gate`, exit 0).
- `SIMPLE_LIB=src bin/simple test` (`--mode=interpreter --clean --fail-fast`) on unit specs:
  - `test/01_unit/lib/gpu/engine2d/font_offload_runtime_readback_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/gpu/engine2d/vector_font_offload_spec.spl`: 8/8 PASS
  - `test/01_unit/lib/gpu/engine2d/bitmap_font_offload_spec.spl`: 7/7 PASS
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/font_offload_preference_smoke_spec.spl`: 2/2 PASS
- `sh scripts/check/check-cuda-generated-2d-readback.shs` (live): exit 1 (`cuda_generated_2d_readback_status=unavailable`, `reason=cuda-driver-compile-failed`; PTX artifact compiled & verified via `nvcc`).
- `sh scripts/check/check-production-gui-font-offload-evidence.shs`: exit 1 (`production_gui_font_offload_status=unavailable`, `reason=simple-bin-forbidden`, `simple_bin_source=repo-self-hosted-fallback-rust-seed-forbidden`).
- Status remains `fix-implemented-verification-pending` (requires deployed pure-Simple self-hosted binary + live GPU CUDA driver compile/readback).

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — provenance contract PASS, `check-cuda-generated-2d-readback.shs --self-test` PASS, all 4 engine2d specs PASS (4/4, 8/8, 7/7, 2/2); live `check-production-gui-font-offload-evidence.shs` exits 1 (`simple-bin-missing`); awaits self-hosted binary + live GPU CUDA readback.

## 2026-12-09 GB10 CUDA generated 2D readback verification (Wave 3)

- Added CUDA SDK include auto-detection (`-I"${CUDA_PATH:-${CUDA_HOME:-/usr/local/cuda}}/include"`) to `scripts/check/check-cuda-generated-2d-readback.shs` so the driver C harness compiles on CUDA hosts where `<cuda.h>` lives under `/usr/local/cuda/include`.
- `sh scripts/check/check-cuda-generated-2d-readback.shs --self-test`: PASS (`self_test_status=pass`).
- Live GB10 (`aarch64`, `NVIDIA GB10`, `nvcc` 13.0): `SIMPLE_LIB=src SIMPLE_BIN=bin/local/simple PATH="/usr/local/cuda/bin:$PATH" sh scripts/check/check-cuda-generated-2d-readback.shs`: **PASS** (`check-cuda-generated-2d-readback: PASS — 64 pixel(s) compared on device, 0 mismatch(es), reason=readback-pixels-matched`; `alpha=273901410720`, `scroll=113540`).
- Status remains `wait-verify` pending deployed non-seed self-hosted `bin/simple` for `scripts/check/check-production-gui-font-offload-evidence.shs`.

## 2026-12-19 Thor re-verification (Lane G1, base `4157005c745`)

- `sh test/01_unit/scripts/production_gui_font_offload_runtime_provenance_contract.shs`: **PASS**
- `sh scripts/check/check-cuda-generated-2d-readback.shs --self-test`: **PASS** (`self_test_status=pass`, `self_test_reason=cuda-submit-readback-identity-checksum-font-gate`)
- Unit specs on `SEED_TIP` (`c1f6d40415a5`):
  - `test/01_unit/lib/gpu/engine2d/font_offload_runtime_readback_spec.spl`: **4/4 PASS**
  - `test/01_unit/lib/gpu/engine2d/vector_font_offload_spec.spl`: **8/8 PASS**
  - `test/01_unit/lib/gpu/engine2d/bitmap_font_offload_spec.spl`: **7/7 PASS**
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/font_offload_preference_smoke_spec.spl`: **2/2 PASS**
- Live `SIMPLE_LIB=src SIMPLE_BIN=$STAGE2_TIP sh scripts/check/check-production-gui-font-offload-evidence.shs`: **FAIL (exit 1)**:
  - `production_gui_font_offload_status=unavailable`, `production_gui_font_offload_reason=runtime-evidence-generator-failed`, `production_gui_font_offload_simple_bin_status=pass`, `production_gui_font_offload_runtime_evidence_producer_exit=1`
  - Child `vector`: `vector_font_compute_reason=simple-vector-font-evidence-timeout`
  - Child `cuda`: `cuda_generated_2d_readback_reason=cuda-ptx-status-not-verified`, `cuda_generated_2d_readback_ptx_status=generated_source_failed` (and host `nvidia-smi -q` reports `GPU requires reset` / `cuInit(0)=100`).
- Status remains `verification_pending`.

## 2026-12-19 Wave C-CUDA update

- Fixed `src/app/portable_compute_emit/main.spl` (`get_cli_args()` + pure-Simple local `fn print_raw(msg: text)`) and `scripts/check/check-vector-font-compute-evidence.shs` (glyph rasterization cache, `TIMEOUT_SECS=180`, `parts.join(",")`).
- Verified `REBUILT_SEED run src/app/portable_compute_emit/main.spl cuda` and `STAGE2_PURE native-build` binary run both emit exact matching SHA-256 digests (`5d998d7e4209e7f665c5ee170c314206c62976d511f5d9075baac1ae12e498fe` / `6c7edae9941f8ac2eb5d27280ee44232cf86d0fb79849af039ac4b7a15f73ba8`), `gpu_font_emission_spec.spl` `8/8 PASS`, and `portable_compute_emit_cli_args_{repro,prevention}_spec.spl` `2/2` + `2/2 PASS`.
- Live `SIMPLE_LIB=src SIMPLE_BIN=$STAGE2_PURE sh scripts/check/check-vector-font-compute-evidence.shs` completed in 2m58s without timeout (exited 1 with `vector_font_compute_reason=simple-vector-font-evidence-failed`); observed that Stage-2 HIR interpreter `sha256_text` emits 64 NUL bytes (native-build binary unaffected).
- Kept `verification_pending` due to host NVIDIA Thor GPU `ERR!` (`cuInit(0)=100`) and missing `nvcc`.

## 2026-12-23 (vpclean-l9)

- The Stage 2 `sha256_text` fault noted on 2026-12-19 no longer occurs on the admitted Stage 2 (sha256 `12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`, source `eefba6a212f`, library sources `97e8af07649`). `run` and `compile` give the known hashes of `abc` and of 1000 times `a`. `run src/app/portable_compute_emit/main.spl cuda` prints the two source hashes listed above.
- Still needed: the live gate on a host with working CUDA, `nvcc` and a self-hosted full CLI. This host has none of them (`nvidia-smi` shows `ERR!`).
- Status remains `verification_pending`.
