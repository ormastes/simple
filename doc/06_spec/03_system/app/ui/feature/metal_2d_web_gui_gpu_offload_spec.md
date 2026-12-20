# Unified Apple Metal 2D, Web & GUI GPU Offload

> System specification manual for unified Apple Metal 2D, Web & GUI GPU offload.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | `doc/02_requirements/feature/metal_2d_web_gui_gpu_offload.md` |
| Architecture | `doc/04_architecture/ui/metal_2d_web_gui_gpu_offload_architecture.md` |
| Design | `doc/05_design/ui/metal_2d_web_gui_gpu_offload_design.md` |
| Source | `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` |
| Updated | 2026-12-01 |

Verifies Engine2D resident-2D zero-rebuild / zero-framebuffer-readback arena,
Web Metal layout / Latin line-break admission & manager routing, GUI Column
Arena V2 zero-copy dirty-span extraction (`commit_copy_bytes == 0`), and live
Apple Metal hardware execution when `SIMPLE_GPU_TEST=1` and Metal is ready.

## Scenarios

### Unified Apple Metal 2D, Web & GUI GPU Offload

#### runs Engine2D Metal resident-2D arena with zero semantic rebuilds on unchanged frames

- **Step 1:** `Validate SOSIX binding, MetalMsl artifact, and PX-07 profile admission`
  - Verifies little-endian scene payload packing (`[0x0102030405060708u64]` -> 8 bytes) and 4-byte FNV-1a MSL checksum (`[0xE5, 0x46, 0x5D, 0x87]`).
- **Step 2:** `Run Engine2D resident Metal arena with zero rebuild and zero framebuffer readback`
  - Submits 4 identical frames under `MetalOffloadProfile.MetalStrict` through `DrawIrPackedGenerationStoreV3`, asserting `admitted == true`, `slot_acquired == true`, `framebuffer_readback_bytes == 0`, `upload_bytes == 0`, `frames_submitted == 4`, and `semantic_rebuilds == 0`.
- **Step 3:** `Verify negative controls for stale generations, invalid artifacts, and quarantine`
  - Confirms strict pre-slot rejection when `session_available == false`, `ENGINE2D_GPU_PHASE_REJECTED` on stale `arena_generation`, `METAL_OFFLOAD_TICKET_MISMATCH_REASON` (`"processing-ticket-mismatch"`) on stale `provider_generation`, and exact row comparison defending against FNV/rotate-xor identity hash collisions.

<details>
<summary>Executable SSpec</summary>

Source file: `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` (lines 192–277)

- Requirement tag: `@req REQ-MTL-2D-001`
- Helper functions: `engine2d_metal_resident_scene_payload`, `engine2d_metal_resident_scene_proof_checksum`, `engine2d_metal_resident_arena`, `engine2d_metal_resident_request`, `engine2d_metal_resident_scene_identity`

</details>

#### extracts GUI Column Arena V2 dirty spans with zero commit copy and zero clean-frame upload

- **Step 1:** `Run GUI Column Arena V2 dirty-span and clean-frame Metal offload`
  - Leases partition `p`, writes `[10u32, 20u32, 30u32, 40u32]` to row `0`, verifies `gui_metal_collect_dirty_spans(a)` returns 1 span / 4 dirty words at offset `0`, commits via `ui_scene_v2_commit(a)` (`commit_copy_bytes == 0u32`, `dirty_len == 0`), verifies `gui_metal_scene_offload_create(a)` initializes `shadow_words` from `arena.words_front`, and executes a clean `MetalHybrid` offload with `upload_bytes == 0`, `commit_copy_bytes == 0`, `framebuffer_readback_bytes == 0`, and `"msl"` default artifact format.

<details>
<summary>Executable SSpec</summary>

Source file: `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` (lines 278–312)

- Requirement tag: `@req REQ-MTL-GUI-001`
- Helper functions: `gui_metal_collect_dirty_spans`, `gui_metal_scene_offload_create`, `gui_metal_scene_default_artifact`

</details>

#### enforces Web Metal layout and line-break admission gates

- **Step 1:** `Run Web Metal layout and Latin line break with oracle verification`
  - Confirms Arabic text fails closed with `"metal-line-break-complex-script"` (`attempted == true`, `admitted == false`), stale DOM generation returns `stale == true` / `"stale-dom-generation"`, `web_layout_manager_should_use_metal` selects Metal on `"metal"` mode, strict Arabic manager step fails with `"metal-line-break-complex-script"`, invalid `semantic_key` rejects before compile (`"artifact-semantic-key-mismatch"`, `executed_backend == "serial_cpu"`, `origin == MetalPlacementOrigin.NoDevice`), and stale `provider_generation` fails `PX-07` (`"processing-ticket-mismatch"`, `executed_backend == "serial_cpu"`, `origin == MetalPlacementOrigin.NoDevice`, `receipt.binding == active_binding`) on both layout and line-break paths.

<details>
<summary>Executable SSpec</summary>

Source file: `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` (lines 313–437)

- Requirement tag: `@req REQ-MTL-WEB-001`
- Helper functions: `web_metal_line_break`, `web_layout_run_full_metal`, `web_layout_manager_should_use_metal`, `web_metal_layout_execute_with_receipt`, `web_metal_layout_execute_with_provider`, `web_metal_line_break_for_provider`

</details>

#### executes Engine2D resident-2D, Web layout/line-break, and GUI Column Arena V2 on live Apple M4 Metal _(gated by `SIMPLE_GPU_TEST=1`)_

- **Step 1:** `Run Engine2D resident Metal slice on live Apple M4 Metal`
  - Runs 8 resident frames via `engine2d_metal_resident_slice_run`, verifying `frames_submitted == 8`, `semantic_rebuilds == 0`, `device_scene_uploads == 1`, `device_scene_upload_bytes == 32`, `device_scene_reuses == 7`, `device_scene_dispatches == 8`, `device_scene_proof_readbacks == 1`, `device_scene_proof_readback_bytes == 4`, `device_scene_shader_consumed == true`, artifact/negative/PX-07/quarantine gates passing, and `ENGINE2D_GPU_PHASE_GPU_FINISHED`.
- **Step 2:** `Run Web Metal structural box layout and Latin line break on live Apple M4 Metal`
  - Runs `web_layout_run_full_metal` and `web_metal_layout_execute_with_receipt` on Apple Metal, asserting `oracle_verified == true`, `device_readback == true`, `executed_backend == "hybrid_vector_gpu"`, `proof.executed == true`, 2 boxes + 2 overflows, and `metal_offload_receipt_strict_ok(direct_out.receipt) == true`.
- **Step 3:** `Run GUI Column Arena V2 dirty-span + clean-frame offload on live Apple M4 Metal`
  - Runs a dirty frame (`upload_bytes > 0`, `commit_copy_bytes == 0`, `oracle_match == true`) followed by a clean frame (`upload_bytes == 0`, `commit_copy_bytes == 0`, `framebuffer_readback_bytes == 0`) and clean resource release.

<details>
<summary>Executable SSpec</summary>

Source file: `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` (lines 438–566)

- Requirement tag: `@req REQ-MTL-2D-001`, `@req REQ-MTL-GUI-001`, `@req REQ-MTL-WEB-001`
- Gate: `skip_if(fn(): metal_device_absent(), ENGINE2D_METAL_RESIDENT_GATE_REASON)`

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 (runtime-gated scenario 4 skips unless `SIMPLE_GPU_TEST=1` with Metal device ready) |
| Pending scenarios | 0 |

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual (`doc/02_requirements/feature/metal_2d_web_gui_gpu_offload.md`):

- `REQ-MTL-OFFLOAD-001`..`REQ-MTL-OFFLOAD-005` (unit spec: `test/01_unit/lib/common/gpu/metal_2d_web_gui_offload_contract_spec.spl`)
- `REQ-MTL-2D-001`
- `REQ-MTL-GUI-001`
- `REQ-MTL-WEB-001` (unit packing spec: `test/01_unit/lib/gpu_web/layout/metal_execution_port_packing_spec.spl`)
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Synchronized SPipe manual for source `46c801c833c9a9ad85f58cf61c0324b47a851edb0960e6be9ad8ff20541323b0` (canonical SPipe docgen binary blocked locally by Nov 15 `bin/simple` `unit ByteSize: i64` parser mismatch).

Source SHA-256: `46c801c833c9a9ad85f58cf61c0324b47a851edb0960e6be9ad8ff20541323b0`
<!-- sspec-maintain:provenance:end -->
