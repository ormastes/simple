# Draw IR producer allocation counter is unavailable in the self-hosted runtime
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** OPEN (2026-12-23: right in a native binary, still missing in the self-hosted interpreter)

**Severity:** P2 — blocks complete AC-6 allocation evidence for retained Draw
IR producers

## Reproduction

Run the AC-6 producer receipt with the admitted self-hosted binary:

```sh
SIMPLE_BIN=bin/simple SIMPLE_LIB=src \
  bin/simple test \
  test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl \
  --mode=interpreter --assert-ran --no-session-daemon --sequential --no-db --no-cache
```

The receipt can retain actual frame-time and child-process RSS rows, but it
cannot obtain an authoritative allocation or array-capacity-growth delta for
the widget producer.

## Evidence

`src/compiler_rust/runtime/src/value/heap.rs` implements
`rt_heap_alloc_count` and `rt_heap_array_capacity_bytes`; the latter is the
needed live backing-buffer-capacity metric. They are not exposed by
`release/x86_64-unknown-linux-gnu/simple` (symbol inspection found neither).
The self-hosted core-C array grow operation is the private
`rt_core_array_reserve` in `src/runtime/runtime_native.c`, with no public
Pure-Simple facade. Existing `rt_mem_profile_features` only advertises header
bytes and hosted allocation metadata, not collection allocation counts or
array-capacity bytes.

## Required fix

Expose a stable, pure-Simple runtime facade for process-local collection
allocation/capacity evidence, at minimum a monotonic allocation count and live
array backing-buffer capacity bytes. It must be implemented by the admitted
self-hosted runtime as well as the bootstrap runtime, so a producer receipt can
take before/after deltas without a synthetic command-count estimate.

## Scope

Do not treat RSS, command counts, or modeled mimalloc counters as a substitute:
they do not identify actual language collection allocations in this workload.


## Re-check 2026-11-08 — fix-implemented-verification-pending
The required fix already exists at origin/release/1.0.0. It landed in `0f2712519c8` (2026-11-02,
"fix(runtime): real rt_heap_aux_live_bytes, core-C list completeness, link-completeness gate"):
- `src/runtime/runtime_native.c`: public `rt_heap_alloc_count()` (monotonic
  `rt_core_heap_total_allocs`) and `rt_heap_array_capacity_bytes()` (`g_core_array_cap_bytes`, maintained
  by the array reserve/free paths). Both are declared in `src/runtime/runtime.h:491,494` and mirror
  `src/compiler_rust/runtime/src/value/heap.rs:778,1043`.
- Pure-Simple facade: `heap_alloc_count()` / `heap_array_capacity_bytes()` in
  `src/lib/nogc_sync_mut/sffi/host.spl:396-410`, consumed by
  `test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl:63-67`.
- Specs: `test/01_unit/runtime/heap_collection_counters_core_test.c` (core-C) and
  `test/01_unit/runtime/heap_collection_counters_facade_spec.spl` (facade).

Evidence (Windows, 2026-11-08):
- clang compiles `runtime_native.c` together with the core-C test, with no undefined-symbol errors for the
  two counters. A full link needs the canonical runtime source set. Adding `runtime.c` by hand gives
  duplicate symbols, and the C test has no runner script in the tree.
- Under the seed interpreter, `heap_collection_counters_facade_spec.spl` FAILS 0/1 (`expected 0 to be
  greater than 0`). That is expected: seed-interpreted values do not go through the core-C heap
  registry. The facade only reports real deltas in a native/self-hosted binary.

Remaining to close: redeploy the self-hosted binary, then run the facade spec and the AC-6 receipt
natively and record non-zero allocation and capacity deltas.

## Update 2026-12-19 — Lane G2 (`thor`, `4157005c745`)

- Status on that day: `verification_pending` (kept open; formal blocker `blk_draw_ir_receipt_hir_lowering` recorded)
- `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`) `native-build` of minimal `heap_probe.spl` succeeded and produced non-zero live counters:
  `HEAP_PROBE a0=0 a1=1 delta_a=1 c0=0 c1=512 delta_c=512 len=50`, proving `heap_alloc_count()` and `heap_array_capacity_bytes()` work in native `STAGE2_TIP` binaries.
- `STAGE2_TIP` `native-build` of `test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl` (completed in `task-564`, 37m15s) failed in HIR lowering (`rc=1`, `failed_modules=6`) with `unresolved type: WidgetDrawIrStorage (undeclared import from lib.common.ui.widget_draw_ir.WidgetDrawIrStorage)` at lines 48 and 62 (the spec is also `# @tag:in-development` importing `app.test.bench.*`).

## 2026-12-22 Wave S4 Verification (`linux_aarch64`, `source_sha=f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`)

- **Disposition:** Held `verification_pending` (P2); `tracking close --dry-run` refused (`rc=1`, `refused_contradictory_failure`).
- Source check confirms `WidgetDrawIrStorage` is absent from `src/` and referenced only in `test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl` lines `14, 36, 48, 62`.
- `test/01_unit/runtime/heap_collection_counters_facade_spec.spl` on seed `<tip-seed>` interp: `FAIL` (`0/1`, `rc=1`, `expected 257 to be greater than 257` / `expected 0 to be greater than 0`; expected on seed because seed values do not use the core-C heap registry).
- Added non-vacuous `bug_scope_selectors` matching `stage2_native_build` (`execution=native_build`, `backend=self_hosted_stage2`, `stage=stage2`, `host_os=linux`, `host_arch=aarch64`) while preserving prior Stage-2 receipts and `blk_draw_ir_receipt_hir_lowering`. The `WidgetDrawIrStorage` grep check and seed-interpreter `heap_collection_counters_facade_spec.spl` observation are kept in `bug_investigation_logs` only (not as required closure criteria or cross-route receipts).

## 2026-12-23 — right in a native binary

- Compiler: rc.78 self-hosted, `sha256:737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`; specs at `be2f6d95fbf`, run by the seed `21c05364c248`.
- `test/01_unit/runtime/native_heap_counters_growth_native_spec.spl` 1/1 and `test/01_unit/runtime/native_heap_counters_scale_native_spec.spl` 1/1.
  They are skipped when no compiler is named and fail when the binary does not report the growth.
- The same two programs print `alloc=false capacity=false` in the seed interpreter.
- AC-6 needs the type `WidgetDrawIrStorage`, which does not exist. It is feature `FR-UI-RETAINED-WIDGET-DRAW-IR-0001` now,
  with its failed receipt; the spec keeps its in-development tag and names the item.

## 2026-12-23 — reopened

The reproduction above runs `--mode=interpreter`. There the counters are still missing on rc.78:
`run test/fixtures/native_heap_counters/array_growth.spl` ends with
`unbound extern function: rt_heap_alloc_count (no runtime binding)`, rc 1.

## 2026-12-30 — closed (Wave 5F-26)

Verified on genuine Stage-2 `simple` (`sha256=a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`, `source_sha=22f83b6c195eea7b55869a98cc67b3d157056a66`, provenance `087179d9` `pure-simple`, sanity `e24c4693` `pass`), which includes the `interpreter_run_abi.spl` binding fix:
- `S2 run test/fixtures/native_heap_counters/array_growth.spl`: `alloc=true capacity=true len=64` (`rc=0`).
- `test/01_unit/runtime/native_heap_counters_growth_native_spec.spl` (`SIMPLE_NATIVE_COMPILER=S2`): `1/1 PASS`.
- `test/01_unit/runtime/native_heap_counters_scale_native_spec.spl` (`SIMPLE_NATIVE_COMPILER=S2`): `1/1 PASS`.
- `test/01_unit/compiler/backend/interpreter_heap_counter_abi_spec.spl`: `2/2 PASS`.
- `WidgetDrawIrStorage` / AC-6 storage receipt remains tracked in feature `FR-UI-RETAINED-WIDGET-DRAW-IR-0001`.
- Evidence: `doc/08_tracking/evidence/wave5f26_cli_imports_and_stale_p2s_2026-12-30.md`.
