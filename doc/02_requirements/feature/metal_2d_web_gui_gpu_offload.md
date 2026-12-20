<!-- codex-requirements -->
# Unified Apple Metal 2D, Web & GUI GPU Offload

**Status:** Selected / Active  
**Evidence date:** 2026-12-01  
**Roadmap:** `doc/03_plan/ui/metal_2d_web_gui_gpu_offload_roadmap.md`  
**Architecture:** `doc/04_architecture/ui/metal_2d_web_gui_gpu_offload_architecture.md`  
**Design:** `doc/05_design/ui/metal_2d_web_gui_gpu_offload_design.md`  
**System Manual:** `doc/06_spec/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.md`

Unified Apple Metal GPU offload across **Engine2D**, **GPU WebScene**, and
**GUI Column Arena V2**, sharing SOSIX execution binding (`ProcessingBinding` /
`ProcessingTicket` / `PX-07`), fail-closed `ProcessingBackendArtifact`
validation, quarantine-safe retirement, L0–L5 fallback hierarchy, and zero
per-frame framebuffer readback.

## Functional requirements

- **REQ-MTL-OFFLOAD-001 — Profile admission & zero readback:** `CpuReference`
  and `MetalHybrid` host-fallback admissions must execute with `device_readback_bytes == 0`,
  explicit `Host` / `NoDevice` placement origin, and bounded L1–L4 fallback
  levels (`L1..L3` when device is present, `L4` when absent).
- **REQ-MTL-OFFLOAD-002 — Strict pre-slot rejection:** `MetalStrict` must
  reject absent-device, host-fallback-requested, or unsupported work at prepare
  time (`admitted == false`, `slot_acquired == false`) before acquiring any
  arena or operation slot, and must never emit `MetalPlacementOrigin.Device`
  or `"hybrid_vector_gpu"` on unsubmitted or failed paths.
- **REQ-MTL-OFFLOAD-003 — Fail-closed MetalMsl artifact gate:** Every
  submission must validate `ProcessingBackendArtifact` (`target == MetalMsl`,
  `format == "msl"`, `valid == true`, `reason == "ok"`, non-empty `entry_point`
  and `source`, exact `semantic_key`) BEFORE `metal_sublane_compile_shader` /
  `metal_sffi_compile_shader`; mismatches must fail closed with zero shader
  substitution.
- **REQ-MTL-OFFLOAD-004 — PX-07 provider generation & quarantine release:**
  Profile switches must advance `provider_generation`; stale tickets must be
  rejected with `"processing-ticket-mismatch"`. Device buffers/pipelines must
  not be retired until `metal_sffi_quarantine_release_proven` /
  `metal_sffi_reap_submission_quarantine` confirms command completion or
  registry removal.
- **REQ-MTL-OFFLOAD-005 — Sealed WebScene receipts:** All emitted
  `MetalOffloadReceipt` records must carry `ports_schema == "simple-gpu-web-ports-v1"`,
  `receipt_schema == "simple-gpu-web-receipt-v1"`, `backend_target == "metal-msl"`,
  `framebuffer_readback_bytes == 0`, and honest L0–L5 routing/provenance.
- **REQ-MTL-2D-001 — Engine2D Resident-2D zero-rebuild slice:**
  `Engine2dMetalResidentArena` drives `DrawIrPackedGenerationStoreV3` with
  unchanged scene snapshots yielding `semantic_rebuilds == 0` and
  `upload_bytes == 0` on steady frames, zero per-frame framebuffer readback,
  hash-collision-safe exact row verification, and a 4-byte FNV-1a MSL checksum
  proof word from `resident_scene_checksum`.
- **REQ-MTL-GUI-001 — GUI Column Arena V2 dirty-span offload:**
  `GuiMetalSceneOffload` consumes `UiSceneColumnArenaV2` unmodified
  (`commit_copy_bytes == 0`), initializes attach state from `arena.words_front`,
  uploads only canonical dirty spans (`dirty_table`, `dirty_start`,
  `dirty_count`) into a staging scratch buffer, updates `device_scene_buffer`
  only after checksum verification + `seal_back()` + `try_swap()` +
  `shadow_words` succeed, and performs `upload_bytes == 0` on clean frames.
- **REQ-MTL-WEB-001 — WebScene Metal layout & Latin line break:**
  `MetalLayoutExecutionPort` validates and packs selected `island.node_ids` in
  canonical sibling order into the 52-byte input / 20-byte box / 28-byte overflow
  ABI (`block`, `flex`, `grid`, `absolute-sticky`, `scroll`), `web_metal_line_break`
  processes Latin fixed-width runs while rejecting complex scripts, and
  `WebLayoutManager` selects Metal cleanly without modifying frozen contracts.

## Traceability

| Requirement | Architecture / Design | Executable Verification |
|---|---|---|
| `REQ-MTL-OFFLOAD-001..005` | `metal_2d_web_gui_gpu_offload_architecture.md` §2 | `test/01_unit/lib/common/gpu/metal_2d_web_gui_offload_contract_spec.spl` |
| `REQ-MTL-2D-001` | `metal_2d_web_gui_gpu_offload_design.md` §2 | `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` |
| `REQ-MTL-GUI-001` | `metal_2d_web_gui_gpu_offload_design.md` §4 | `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` |
| `REQ-MTL-WEB-001` | `metal_2d_web_gui_gpu_offload_design.md` §3 | `test/01_unit/lib/gpu_web/layout/metal_execution_port_packing_spec.spl`, `test/03_system/app/ui/feature/metal_2d_web_gui_gpu_offload_spec.spl` |
