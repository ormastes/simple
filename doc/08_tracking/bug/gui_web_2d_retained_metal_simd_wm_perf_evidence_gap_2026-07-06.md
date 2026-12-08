# GUI Web 2D retained Metal/SIMD WM perf evidence gap

- **Date:** 2026-07-06
- **Status:** wait-verify
- **Severity:** high
- **Area:** GUI Web 2D, Engine2D Metal/SIMD, hosted WM, SimpleOS/QEMU WM

## Summary

The current WM showcase path now has filesystem-launched child evidence for
button/toggle/slider events and tick-driven redraw, and the SimpleOS/QEMU WM
fullscreen check proves framebuffer enter/exit rendering. That does not yet
prove the retained GUI Web 2D Metal/SIMD performance target across hosted WM
and SimpleOS WM.

For the optimization gate, a valid claim still needs a retained evidence row
with viewport, backend, source revision, readback mode, p50/p95 timing, memory
or RSS budget, fallback state, and checksum/readback proof. Existing bugs cover
several underlying causes, including interpreted Engine2D mirror cost and CSS
WM scene render cost, but there is no single retained host/SimpleOS WM evidence
gate that shows the Metal/SIMD path is fast enough and not falling back.

## Expected

- Hosted WM launches the GUI showcase from the filesystem, not embedded in the
  WM, and records retained-frame render timing for `software`, `cpu_simd`, and
  `metal` where available.
- SimpleOS/QEMU WM records the equivalent fullscreen retained render evidence
  through the shared app/WM protocol, with SimpleOS-specific adapter/config
  differences only.
- Evidence includes source revision, viewport, backend, readback source,
  fallback status, p50/p95 timing, memory/RSS budget where available, and a
  checksum or framebuffer delta proof.

## Actual

- Filesystem WM-client interaction evidence passes for event propagation and
  redraw:
  - button/toggle/slider probe: `event_seq=6`, `button_count=1`,
    `switch_on=false`, `slider_value=93`, `frame_seq=2`
  - tick probe: `event_seq=1`, `progress_value=64`, `frame_seq=2`
- SimpleOS/QEMU fullscreen evidence passes:
  - command:
    `BUILD_DIR=build/simpleos_wm_fullscreen_goal_2026_07_06 REPORT_PATH=doc/09_report/simpleos_wm_fullscreen_goal_2026-07-06.md sh scripts/check/check-simpleos-wm-fullscreen-evidence.shs`
  - result: `simpleos_wm_fullscreen_status=pass`,
    `size=1024x768`, `changed_bytes=2273500`
- There is still no retained Metal/SIMD WM perf row proving p50/p95 and
  fallback state across host and SimpleOS.

## Related Existing Bugs

- `doc/08_tracking/bug/engine2d_interpreted_mirror_dominates_render_2026-07-03.md`
- `doc/08_tracking/bug/web_presenter_interp_perf_2026-07-05.md`
- `doc/08_tracking/bug/wm_scene_css_render_perf.md`
- `doc/08_tracking/bug/engine2d_fast_metal_clip_poisons_gpu_readback_2026-07-03.md`

## Recommended Fix

1. Add a retained WM Web 2D perf evidence script under `scripts/check/` that
   launches the showcase app from the filesystem through the shared WM protocol.
2. Record per-backend retained render timing and readback provenance for hosted
   WM, including `cpu_simd` and `metal` on macOS/aarch64.
3. Record the SimpleOS/QEMU equivalent through the fullscreen WM demo path,
   using platform adapter/config differences only.
4. Fail honestly when Metal resolves to software or when the evidence is
   headless/cache-only instead of retained live-frame rendering.

## 2026-09-22 schema admission progress

`scripts/check/check-wm-production-fullscreen-evidence.shs
--validate-retained-perf-receipt RECEIPT.env` now checks a candidate row's
platform/backend, actual backend and fallback, filesystem WM client workload,
presented-buffer readback for CPU lanes or device readback for Metal, source
and executable identity, viewport, warmup and
sample count, p50/p95 and absolute frame budget, RSS and absolute memory budget.
It requires before/after captures, an executable, and a launch log whose
SHA-256 digests match the receipt, and a backend/viewport/sample marker in that
log. The baseline must use the same platform, backend, and viewport; p95 may
grow at most 10% and RSS at most 5%. The command reports
`wm_retained_web2d_perf_schema_status=pass` only for schema admission. The
`--self-test-retained-perf-receipt` option checks fallback, cache readback,
artifact digest, incomparable baseline, latency regression, and memory
regression rejection with synthetic fixtures.

No fresh live hosted Metal/CPU SIMD or SimpleOS WM performance receipt was
captured here. The bug remains **open**. A schema-admitted row alone does not
establish that its timing samples came from live retained frames; the producing
WM and guest run still need review and the live campaign still needs to run.

TODO: after the Linux bootstrap publishes an admitted self-hosted compiler,
run the SimpleOS QEMU WM producer and validate its retained receipt with
`sh scripts/check/check-wm-production-fullscreen-evidence.shs --validate-retained-perf-receipt RECEIPT.env`.
Retain the guest executable, launch log, captures, hashes, p50/p95, and maximum
RSS; this schema-only change does not claim live performance verification.

## Sidecar Status

Multiple `gpt-5.3-codex-spark` sidecar launches were attempted for Metal,
SIMD/aarch, hosted WM, and SimpleOS/QEMU lanes. Each Spark worker failed with
the usage-limit error, so this blocker was filed from the main rollout rather
than from a completed Spark sidecar.

## Fix verification

2026-11-12: added the missing retained Web 2D WM perf receipt producer
`scripts/check/check-wm-retained-web2d-perf-evidence.shs` (recommended fix
items 1 and 4). It assembles a receipt from a live WM run directory
(`launch.log` with `[hosted-wm] frame-presented` markers, presented-buffer
before/after PPM captures, executable, frame timing samples, RSS measurement)
and admits it through the existing `--validate-retained-perf-receipt` schema
gate. It fails honestly when: `metal` is requested on a non-Darwin host
(`backend-unavailable:metal-on-<os>`), any frame marker reports
`fallback=true` or a fallback/provenance-rejected marker appears
(`backend-fallback` / `content-provenance-rejected`), the readback source is
cache-only (`non-live-readback`), fewer than 20 retained samples remain after
warmup (`insufficient-samples`), or the frame/RSS budget is exceeded. Verified
by `sh scripts/check/check-wm-retained-web2d-perf-evidence.shs --self-test`
(pass) and the new regression spec
`test/03_system/check/wm_retained_web2d_perf_receipt_spec.spl` (5/5 PASS on
the hosted seed, interpreter mode). The live Metal/CPU SIMD hosted-WM and
SimpleOS/QEMU campaigns still need a GPU-capable host with an admitted
self-hosted binary; this change does not claim live performance verification.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/03_system/check/wm_retained_web2d_perf_receipt_spec.spl`: `5/5 PASS` (interpreter mode, ARM64).
- `sh scripts/check/check-wm-retained-web2d-perf-evidence.shs --self-test`: `PASS` (`wm_retained_web2d_perf_capture_self_test_status=pass`).
- Disposition: `wait-verify` (still gated on live macOS Metal and SimpleOS QEMU WM perf capture campaigns).
