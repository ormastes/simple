# HIR codec hot-shard compile attribution and experiment

Status: measured shard, not file-level timing or an accepted optimization. Inventory revision `bdd56a332de`; do not rebuild the full compiler for this experiment.

## Retained evidence

Phase 2 run `46301005723-r2`, `cache/phase2/default/hir/mir-queue-8312-0`, records the same `mir_done_ms=6963162`, `obj_done_ms=7021202`, `status=PASS` on these four members. HIR and dependency timestamps are absent (`-1`). The interval is 58.040 s for the shared MIR-to-object stage; neither its elapsed time nor CPU attribution can be assigned individually. The object files are present under `cache/phase2/s5d37f630cccd27a2aceb17658a595912`.

| Module | Object receipt hash prefix | Object bytes |
|---|---|---:|
| compiler.hir.generated.hir_codec | 4fcca40e | 1,039,624 |
| compiler.hir.hir_codec | 0bb43b23 | 164,670 |
| compiler.hir.hir_codec_support | e2348aa4 | 46,432 |
| compiler.hir.target_hir.hir_snapshot | 99488312 | 3,824 |

The generated member accounts for 82.9% of the retained object bytes. This is a size proxy only, not a compile-time percentage. Current generated source blob `026c783fe2c886e00bd5b7cc681f88a787f08006` is 432,303 working-copy bytes (11,478 lines, 340 declared functions). The canonical generator is `src/app/compiler_schema/codec_gen.spl` (blob `c7249e07a4faac0823926d4d65c61889b5216be5`). The 100 pairs of registered and wellformed heap-reference checks are semantic guards, not dead code. Schema coverage, nil/refusal behavior, field order and type boundaries must survive.

## Targeted replay and decision

1. Admit the actual compiler executable and preserve its SHA, source tree, backend, CPU ABI, cache manifest, and exact worker request. The retained run is a Phase 1 producer building Phase 2, not the newest self-hosted release.
2. Reuse the worker admission and queue owners in `src/compiler/80.driver/driver_build/native_file_worker_v1.spl`. Use the existing `SIMPLE_FILE_WORKERS=1` and `SIMPLE_FILE_WORKER_BATCH=1` diagnostic controls. Supply the original dependency closure; retain all prerequisite objects and isolate the target unit's output cache so it is a real miss. Do not fabricate a worker queue or remove required HIR dependencies. Select only the four named units for replay via the existing orchestrator when available. If that selector is unavailable, record a blocked replay, not a full compiler build.
3. Check that each receipt is an objectively singleton worker claim. Capture MIR and object completion timestamps, actual backend stage traces, compile elapsed/CPU/RSS, per-unit IR bytes/functions/blocks, object bytes and digests. Keep dependency waits and final link out of the attributed MIR-to-object stage. A shared receipt is still a shard result, regardless of batch flag. Use repeated interleaved cold-unit and exact warm-cache runs; profiling is opt-in.
4. Localize generated structural duplication by the actual backend phase cost. First candidate is generator-side factoring of repeated validation and refusal paths into compatible typed helpers, if the backend evidence proves fewer blocks or less type instantiation without changing runtime call behavior. Guard order, rejected-value diagnostics, heap-reference checks, decode depth/allocation/work policies and cache version remain invariant. Do not split files merely to lower source-size ranking. Do not hand-edit generated codec; change the canonical generator and regenerate with the admitted `bin/simple run src/app/compiler_schema/main.spl codec`. Compare generated output, object and runtime costs against the same source/toolchain.
5. Admit optimization only after real round-trip/cache tests and paired compile/runtime measurements. A larger runtime p95 or memory regression requires the existing joint performance acceptance; no source-size reduction alone counts as compile improvement.

## Existing modern SSpec and integration gates to reuse

- `test/01_unit/compiler/hir/hir_codec_roundtrip_spec.spl`: actual parsed/lowered module, byte-identical encode/decode/re-encode, shape preservation, foreign header/truncation refusal, interned text sharing. Add a candidate-specific regression only after the changed generator contract is known.
- `test/01_unit/compiler/hir/hir_codec_reader_budget_v1_spec.spl`: exact limits, malformed values and failure accounting. Preserve malformed cache miss, never `PASS` for partial decode.
- `test/01_unit/compiler/hir/hir_codec_module_node_guard_spec.spl` and `hir_codec_required_functions_spec.spl`: guard and required-value coverage.
- `test/01_unit/app/compiler_schema/hir_required_function_codec_generation_spec.spl`: generator output equality with the checked-in codec, refusal and guarded insertion. Preserve canonical generation; `scripts/check/check-hir-codec-complete.shs` covers closure and freshness.
- `scripts/check/check-hir-codec-roundtrip.shs`: default small real native fixture (do not substitute empty source), `HIRROUNDTRIP` receipts with positive module count, byte-identical compiled output with and without decoded HIR. It supports `SIMPLE_BIN`, `BUILD_SOURCE` and `BUILD_ENTRY`; keep the fixture small and admitted, not the entire compiler.

This report records evidence and a bounded experiment. No new compile time, runtime correctness pass, generated source change, or release qualification is claimed. The missing proof is an admitted singleton replay and phase-level data sufficient to justify a specific semantic-preserving optimization.
