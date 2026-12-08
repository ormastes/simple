# Agent Task Breakdown — Carbon Compiler & Runner Memory Design (Phases 1–6)

- **Feature:** `carbon_compiler_runner_memory`
- **Design:** [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)
- **Plan:** [carbon_compiler_runner_memory_plan_2026-12-07.md](../compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md)
- **Sidecar Lanes:** 4 parallel implementation lanes (`Linker Handoff`, `TestRunner & Mmap`, `LTO Bitcode`, `Carbon Qualification`) + standing `Memory Improvement Verifier` (`carbon-improvement-checker`)
- **Merge Owner:** Active coordinator session (`release/1.0.0`)
- **Final Reviewer:** Same coordinator session (`gh pr diff` + `gh pr review --comment` before `--admin --merge`)

## Task Ownership

| Task | Artifact | Owner | Acceptance Criteria |
|---|---|---|---|
| Design & Plan Docs | `doc/05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md`, `doc/03_plan/compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md` | Coordinator | Full design + Carbon integration (`FiberSchedV1`, `BuildSession`, `peer-qualification-v2`) + plan links |
| Cut 1: Batch Counters & Reclamation | `src/compiler/80.driver/driver_build/batch_memory_reclaim_v1.spl`, wiring in `native_staged_codegen.spl`, `driver_pipeline_lowering.spl`, `driver_aot_pipeline.spl` | Coordinator | SDN metrics, post-consumer MIR reclaim under opt-in flag, fail-closed release |
| Cut 2: Frozen Provider Table | `src/compiler/20.hir/frozen_provider_table_v1.spl` | Coordinator | `FPT1` seal/validate/publish/pin/overlay/retire, bounds checks, zero ordinary body loads |
| Cut 3: Object Handoff & Carbon Backpressure | `src/compiler/80.driver/driver_build/object_handoff_descriptor_v1.spl` | Coordinator | Zero-copy hits, `SmfObjectSpoolV1` adapter, `FiberSchedV1` watermarks, `ObjectWindowSessionV1`, disk-full recovery |
| Phases 3–4: Parse-Session Owner, Driver HIR Bridge & RO `MAP_SHARED` | `src/compiler/10.frontend/{parse_session_owner_v1,parse_session_live_port_v1}.spl`, `src/compiler/80.driver/driver_frozen_provider_bridge_v1.spl`, `src/runtime/runtime_file_view.c`, `src/compiler_rust/runtime/src/file_view.rs`, `src/lib/nogc_sync_mut/io/read_only_file_view.spl` | Coordinator | Task pool isolation (`blob_bytes == 0` resume), `HirModule` → `FPT1` dedup, C `fork()` `MAP_SHARED` PASS, `I7` parity (PR #15344) |
| Phase 5A: Linker Transport Bridge | `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl` | Linker Handoff Lane | Embedded-buffer cap + external path spill, duplicate archives preserved, `payload_writes_on_hit == 0`, `live_window_bytes == 0` |
| Phases 4→2 & 5B: TestRunner Inventory & `FPT1` Mmap Bridge | `src/lib/nogc_sync_mut/test_runner/shared_memory_inventory_v1.spl`, `src/compiler/20.hir/{frozen_provider_mmap_v1,frozen_provider_mmap_live_port_v1}.spl` | TestRunner & Mmap Lane | Generation-pinned worker overlays, pin-protected eviction, fail-closed `FPT1` magic/bounds check |
| Phase 6A: LTO Bitcode Handoff | `src/compiler/80.driver/driver_build/lto_bitcode_handoff_v1.spl` | LTO Bitcode Lane | Fail-closed MIR retirement gate, bounded ThinLTO/Full LTO concurrency, deterministic `OBJ_INPUT_BITCODE` order |
| Phases 2 & 6B: Activation & `peer-qualification-v2` Gate | `src/compiler/80.driver/driver_build/memory_qualification_receipt_v1.spl`, `test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs` | Carbon Qualification Lane | Stage-3 default gating, 4-axis Carbon thresholds, explicit `null` + `unavailable_reason` on missing metrics |
| Memory Improvement Verifier | `test/05_perf/compiler/memory/check_carbon_memory_improvement.shs` (`carbon-improvement-checker`) | `carbon-improvement-checker` | Runs whenever a checkable milestone completes: Wave 1 cache-free multi-worker `smaps_rollup` PSS benchmark + 5 budget `--selftest`s during active builds; Wave 2 native binary Max RSS + live Stage 2 paired A/B check (`--run --stage2 <bin>`) once active builds release the cache |
| Unit & System SPipe Specs | `test/01_unit/**`, `test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl`, `doc/06_spec/.../carbon_shared_memory_efficiency_spec.md` | Coordinator | Built-in matchers only; `REQ-MEM-001`..`REQ-MEM-015` covered and verified natively |
