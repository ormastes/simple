# GUI 8K dynamic-render evidence is blocked by native renderer artifact build time
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **Id:** gui_8k_native_renderer_artifact_build_timeout_2026-08-13
- Status: FIX-IMPLEMENTED, VERIFICATION PENDING (P1) - see "Fix 2026-11-03"
- Status re-verified 2026-08-17 by source inspection (triage shard 01).
- **Severity:** P1 — blocks a valid pure-Simple 8K/80 dynamic-render claim on an
  available GPU host
- **Found:** 2026-08-13
- **Component:** self-hosted native-build startup / GUI performance harness

## Symptom

The canonical GUI benchmark now builds the smallest supported native renderer
artifact once, then invokes that artifact directly for CPU-SIMD and software
rows.  This avoids measuring the raw-source interpreter startup in each frame
sample.  On the available Linux host with an NVIDIA RTX A6000, the artifact
build does not complete within the explicit 30-second evidence bound:

```text
gui_perf_benchmark_artifact_build_status=failed
gui_perf_benchmark_artifact_build_us=30006343
```

The runner marks the CPU rows `native_artifact_build_failed`; it does not emit a
frame timing, checksum, or a misleading 8K/80 pass.  The deployed `bin/simple`
also identifies itself as a Rust bootstrap seed, so it cannot supply the
required pure-Simple evidence in its place.

On 2026-08-13 the bundled `bin/simple_native --version` was also tried as a
possible direct native launcher. It immediately terminated with
`timeout: the monitored command dumped core`, before emitting provenance or a
version. It is therefore unavailable for benchmark evidence and must not be
substituted for the required self-hosted artifact.

## Related bounded observations

- GTK at 7680x4320 completed its one-frame draw-only row in **81.460 ms**
  (about 12.3 fps), not the 12.5 ms 80-fps target.
- The CUDA raw-source row exceeded its 30-second per-backend bound and was
  recorded as `wall_timeout_30s`.
- The previous raw-source CPU-SIMD route exceeded a 180-second bound before it
  produced a frame receipt.  That is a tooling/startup measurement, not renderer
  throughput evidence.

These observations do not establish a CPU or GPU throughput regression: no
current, non-seed native renderer artifact completed to provide a valid frame
row.

## Reproduction

From a clean benchmark output directory, use the bounded harness:

```bash
BENCH_TIMEOUT_SECS=30 bash tools/gui_perf_bench/run_all_benchmarks.shs \
  --width 7680 --height 4320 --frames 1 --dpi 300
```

The artifact entry is
`src/app/wm_compare/backend_measurement_software_export.spl`; the harness builds
it with only `src/app` and `src/lib` source roots and `--entry-closure`.

## Required fix

Make a non-seed self-hosted native-build path available for the supported
renderer entry within the bounded build budget, or provide a cached, provenance-
identified artifact produced by that path.  The resulting benchmark evidence
must include viewport, revision, backend, p50/p95, RSS, fallback state, and
checksum/readback proof before 8K/80 can be claimed.

## Mitigation landed

- `d9860ac755c` builds and reuses the direct renderer artifact instead of
  repeatedly launching the raw source wrapper.
- `c4546cd6c9f` and `7891e92170a` bound per-backend execution and artifact
  build time, leaving unavailable rows explicit and preventing orphaned work.

## Related

- `doc/08_tracking/bug/bootstrap_stage3_selfhost_seed_wrapper_fallback_2026-06-17.md`
- `doc/08_tracking/bug/check_costs_two_seconds_per_function_decl_2026-08-10.md`
- `doc/09_report/gui_perf_benchmark_2026-08-13.md` (generated local evidence;
  do not treat it as an 8K/80 pass)

## 2026-08-17 triage — BLOCKED, not re-measured in this lane

Read and left OPEN with its blocker intact. Deliberately **not** re-measured
here rather than reported on weakly: closing it requires either a working
self-hosted `native-build` or a QEMU/board evidence run, and both are outside
this lane's budget and permissions (one test process at a time, no main-compiler
build).

One relevant fact measured today that bears directly on the native-artifact half
of these blockers: `bin/simple native-build` currently fails outright on a
twelve-line struct probe with `error: semantic: undefined field 'kind': cannot
access field on value of type 'nil'` (gate:
`scripts/check/check-aot-smoke.shs` → `FAIL — AOT lane broken`). So the AOT lane
is broken ahead of any performance question — a native-renderer or DrawIR
artifact build cannot succeed while that holds, and re-attempting these
benchmarks before it is fixed would only re-derive the same blocker. Detail:
`doc/08_tracking/bug/aot_llvm_void_type_struct_probe_2026-08-10.md`.

**Revalidated 2026-11-02: still plausible because OPEN (P1); no merged fix commit with a passing regression is cited in this doc.**

## Fix 2026-11-03 (work/gui-8k-build-budget)

- The 30 s bound is NOT a product limit: it came from the repro command's own
  `BENCH_TIMEOUT_SECS=30` (the harness default is 180, `run_all_benchmarks.shs:17`).
  The entry file `backend_measurement_software_export.spl` was the right entry; the
  hot spot is in its `--entry-closure`, not the entry itself.
- Hot spot (same class as PR #5796, `stage2_codegen_large_array_literal_2026-11-02`):
  huge module-level `[text]` array literals pulled in through the HTML tokenizer /
  cookie-policy imports of the renderer closure:
  `html_named_character_references.spl:11,2245` (2231 elements each) and
  `src/lib/common/web/public_suffix_data.spl` (10409 + 281 + 8 elements).
  They are now comma-separated text constants decoded once into memoized tables
  (`html_named_reference_names()/values()`, `public_suffix_exact_rules()/...`).
- Guard/spec: `test/01_unit/lib/gc_async_mut/gpu/browser_engine/large_literal_build_budget_spec.spl`
  (<= 64 quoted entry lines per module; before 4462 / 10700, after 0; decode <= 5 s;
  parity of lookups). Generator `scripts/generate/generate-html-named-character-references.shs`
  emits the new form.
- Sibling sites left (see stage2 bug doc): `query_error_pattern_matcher.spl` [u16]
  ~1.16k x5, `webp_vp8_decode.spl` [i64] ~1k x3.
- Verification pending (needs Linux + stage3/native-build): run
  `BENCH_TIMEOUT_SECS=30 bash tools/gui_perf_bench/run_all_benchmarks.shs --width 7680 --height 4320 --frames 1 --dpi 300`
  and confirm `gui_perf_benchmark_artifact_build_status=completed`. The interpreter
  spec run cannot show the native-codegen gain (11 s wall, 193 MB RSS before and after).

## WA-S8 Verification (2026-11-26)

- **Classification:** `KEPT-WITH-REASON`
- **Disposition:** Kept compact text-encoded tables and `@workaround` markers in `src/lib/common/web/public_suffix_data.spl` and `src/lib/gc_async_mut/gpu/browser_engine/html_named_character_references.spl`. `src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` (`case Array(_):`) still emits `rt_array_new` plus per-element `rt_array_push` calls, so restoring multi-thousand-element array literals would reintroduce the native-build LLVM blowup and violate `large_literal_build_budget_spec.spl`.
- **Verification (`SIMPLE_BINARY=wa_shared_bin/simple.exe`, build-commit `03a407dabae`, `--mode=interpreter`):**
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/large_literal_build_budget_spec.spl` (4/4 passed)
  - `test/01_unit/app/devhub/wa_src_lane8_retirement_spec.spl` (5/5 passed — verifies `html_named_reference_names`/`values` and `is_public_suffix`)
  - `test/01_unit/compiler/mir/wa_src_lane8_lowering_spec.spl` (4/4 passed — guards that `MirToLlvm` still uses `rt_array_push` for `Array` aggregates)
  - Note: Linux 8K native renderer benchmark was not executed on this Windows host.

## 2026-12-17 ARM64 Verification Update (`carbon-p1f`, `CODE_SHA=5fccdb4258a12e5ee443726c4e3aa376f9683984`)

- **Status:** Held honestly at `verification_pending` on `linux_aarch64`.
- **Code & test fix (`CODE_SHA`):**
  - Unwrapped `clock: FrameClock?` via `match clock: Some(c): c / None: default_frame_clock()` across 10 files (15 sites, including `src/app/wm_compare/backend_measurement_software_export.spl:254,328,401`, `backend_measurement_capture.spl:156`, `strict_semantic_vulkan_producer.spl:178`, `strict_semantic_vulkan_window_producer.spl:144`, `backend_measurement_export.spl:148`, `backend_measurement_cuda.spl:124`, `backend_measurement_opencl.spl:124`, `production_gui_window_taskbar_widget_shells.spl:159`, `production_gui_web_renderer_parity.spl:296,381`, and `src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl:123,154,186`), resolving the Stage-2 MIR lowering failure `missing native trait implementation: lib.common.ui.ui_frame_clock::FrameClock for `.
  - Added nil-clock regression test in `test/01_unit/app/wm_compare/backend_measurement_retained_switch_spec.spl` (`2/2 PASS`).
- **Native Stage-2 (`9320c88e`) ARM64 LLVM 8K evidence:**
  - Built `/tmp/carbon-nb-p1f-bug3/export` (`418` modules, `358` objects, `--opt-level=aggressive --strip`, `54m14.08s`, max RSS `15,401,788 KiB`, `exit 0`).
  - Executed native ARM64 8K (`7680x4320`, `300 dpi`, `warmup=0`, `sample=1`) cleanly:
    - `software`: `p50_frame_us=2698301` (`2.70 s`/frame), `pixel_proof="nonzero_pixels:33177600"`, `fallback_used=false`, wall `6.06 s`, max RSS `794,164 KiB`, `exit 0`.
    - `cpu_simd`: `p50_frame_us=2785789` (`2.79 s`/frame), `simd_provider_hits=5489`, `native_simd_hits=7034`, `native_simd_executed=true`, `pixel_proof="nonzero_pixels:33177600"`, `fallback_used=false`, wall `6.14 s`, max RSS `794,828 KiB`, `exit 0`.
- **Seed specs & contract check (`simple-seed-tip` 706bbc9d):**
  - `test/01_unit/app/wm_compare/backend_measurement_retained_switch_spec.spl`: `2/2 PASS`
  - `test/03_system/gui/wm_compare/backend_measurement_capture_spec.spl`: `25/25 PASS`
  - `test/03_system/gui/wm_compare/backend_measurement_report_spec.spl`: `16/16 PASS`
  - `test/01_unit/check/gui_8k_cache_budget_contract_spec.spl`: `3/3 PASS`
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/large_literal_build_budget_spec.spl`: `4/4 PASS`
  - `scripts/check/check-cpu-simd-render-dpi-contract.shs` (`SIMPLE_BIN=simple-seed-tip`): `PASS` (`cpu_simd_render_dpi_contract_status=pass`).
- **Open blocker preventing closure:** Warm Stage-2 `--cache-dir` rebuild of `backend_measurement_software_export.spl` still ran `>540 s` across 7 `file-worker` shards (far above Bug 3's `BENCH_TIMEOUT_SECS=30` / `30 s` native artifact build bound), and `test/03_system/check/cpu_simd_render_scale_contract_spec.spl` failed `6/13` due to absent `bin/simple` in worktree + source-contract drifts.
