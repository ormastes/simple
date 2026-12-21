# TODO 652 — Admit Metal MSL ProcessingIR and Drawing Readback on macOS

- Status: VERIFICATION_PENDING (2026-12-20 mac-vp-sync: portable Metal contracts 19/19 PASS; awaiting macOS aarch64 Stage-3 `--build/--verify metal` + readback receipt in Wave 2; previously: open / native row blocked on the current Linux host.)
- Target host/hardware: physical Apple Silicon or Intel Mac running macOS with
  a Metal compute-capable GPU. Virtual, CPU-mirror, emulator, and Linux evidence
  cannot satisfy this row.
- Libraries/runtime: Apple `Metal.framework`, `Foundation.framework`, and
  `CoreGraphics.framework`, reached through the repository-owned `objc2-metal`
  runtime provider and the Simple Metal SFFI facade.
- Toolchain: Xcode Command Line Tools exposing `xcrun metal` and
  `xcrun metallib`; admitted source-matched pure-Simple `bin/simple`;
  `SIMPLE_LIB=src`; writable evidence root.
- Exact prerequisite probes: `xcrun --find metal` and
  `xcrun --find metallib`.
- Exact native resume command:
  `SIMPLE_LIB=src bin/simple test test/03_system/app/simple_2d/feature/processing_metal_msl_backend_spec.spl --mode=interpreter`
- Exact host-independent / Metal performance commands:
  `SIMPLE_LIB=src bin/simple test test/05_perf/graphics_2d/metal_readback_proof_spec.spl --mode=interpreter` and
  `SIMPLE_LIB=src bin/simple run test/05_perf/graphics_2d/bench_2d_metal_simple.spl`.
- Retained paths:
  - generated `.metal`, `.air`, `.metallib`, hashes, semantic keys, raw
    readback, CPU oracle, mismatch counts, latency, and RSS under
    `build/gpu_renderer_processing_backends/metal_msl/artifacts/`;
  - structured native lifecycle events at
    `build/gpu_renderer_processing_backends/metal_msl/events/native-events.ndjson`;
  - FillRect raw image evidence at
    `build/gpu_renderer_processing_backends/metal_msl/images/fill-rect-readback.rgba`;
  - compiler and system stdout/stderr at
    `build/gpu_renderer_processing_backends/metal_msl/logs/system.log`.
- Required result: FillU32 and Metal-to-Metal drawing source compile; native
  submission succeeds; raw device-origin readback exactly equals the CPU oracle;
  invalid/unsupported translation remains fail-closed.
- Linux unavailable-host result: the host-independent generator row passes,
  both native rows validate this metadata and then call `fail_test`; exit zero
  is forbidden while physical Metal evidence is unavailable.
- Owner: prepared-macOS evidence operator.
- Merge owner and final reviewer: root Codex agent (normal/highest-capability).

## 2026-12-09 Apple M4 Native Verification (TODO 325)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`, load `6.68 7.85 9.03`).
- **Artifacts:** `build/sffi/libspl_metal.dylib` (SHA-256 `07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), `tmp/w3_metal_native_verify` (SHA-256 `4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **Measured results (`./tmp/w3_metal_native_verify`):**
  - `[2a] processing_ir fill_parity=true fill_dev=true fill_reason=ok rect_parity=true rect_dev=true rect_reason=ok` (`ProcessingIR` -> `ProcessingBackendTarget.MetalMsl` device probe + CPU oracle parity)
  - `[2b] metallib_exec ok=true v0=10 v15=55` (`xcrun` `.metallib` loaded via `metal_sffi_load_library_file` and executed on Apple M4 GPU compute pipeline)
  - `[3b] clip_and_readback sub=true src=device_readback len=1024 mismatches=0 out=4278190080 in=4280470596 circle=4291568196` (Engine2D `MetalBackend` `use_gpu_only()` drawing + `device_readback`)
- **Disposition:** Resolved on Apple M4 native (`FAILURES=0` across 3 runs). Note `scripts/check/build-macos-gpu-2d-live-native.shs` Stage-3 trusted compiler manifest (`build/macos_gpu_2d_live_native/metal/trusted-build.env`) is not present in this worktree, so `check-metal-generated-2d-readback.shs` remains pending Stage-3 manifest admission.

## Re-Check (2026-12-18, Wave T2 at `2eb09ba36368`)

- **Stage-3 manifest blocker re-confirmed:** `build/macos_gpu_2d_live_native/metal/trusted-build.env` is absent; `scripts/check/lib/macos-gpu-trusted-build-admission.shs` fails closed on `check-metal-generated-2d-readback.shs` (`metal_generated_2d_readback_status=unavailable`, `metal_generated_2d_readback_reason=trusted-artifact-admission-failed`) until `build-macos-gpu-2d-live-native.shs --verify metal` is admitted.
- **Interpreter timeout on live Metal specs (`--no-db --mode=interpreter`, `SIMPLE_FILE_WORKERS=1`, 180s):** `processing_metal_backend_pipeline_spec.spl`, `processing_metal_branch_coverage_spec.spl`, and `processing_metal_msl_backend_spec.spl` all hit `exit 124` (`182.01s`; transitive closure pulls `329` modules including `lib.skia`/`engine2d`, `142023ms` in HIR alone).

## Re-Check (2026-12-18, Wave M1)

- **`build-macos-gpu-2d-live-native.shs --build metal`:** confirmed fail-closed `FAIL (canonical-stage3-compiler-missing)` (`build/wm-to-i64-bootstrap/stage3/aarch64-apple-darwin/simple` and `provenance.env` absent).
- **`check-metal-generated-2d-readback.shs`:** confirmed `metal_generated_2d_readback_status=unavailable`, `reason=trusted-artifact-admission-failed`.
- **Live Metal toolchain & Apple M4 GPU compute probe:** `xcrun --find metal` (`MetalToolchain-v17.3.7003.10`) -> `.air` -> `xcrun metallib` -> `MTLCreateSystemDefaultDevice()` compute pipeline executed cleanly (`METAL_DEVICE=Apple M4`, `v0=7 v3=16 v15=232`, `rc=0`). Blocker remains Stage-3 compiler manifest admission.
