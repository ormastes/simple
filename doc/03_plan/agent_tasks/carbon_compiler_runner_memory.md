# Agent Task Breakdown — Carbon Compiler & Runner Memory Design (First Cut)

- **Feature:** `carbon_compiler_runner_memory`
- **Design:** [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)
- **Plan:** [carbon_compiler_runner_memory_plan_2026-12-07.md](../compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md)
- **Sidecar Lanes:** `N/A` (single focused implementation cut in pure Simple; no C/Rust runtime edits)
- **Merge Owner:** Active coordinator session (`work/carbon-mem-opt-20261207`)
- **Final Reviewer:** Same coordinator session (`gh pr diff` + `gh pr review --comment` before `--admin --merge`)

## Task Ownership

| Task | Artifact | Owner | Acceptance Criteria |
|---|---|---|---|
| Design & Plan Docs | `doc/05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md`, `doc/03_plan/compiler/memory/carbon_compiler_runner_memory_plan_2026-12-07.md` | Coordinator | Full design + Carbon integration (`FiberSchedV1`, `BuildSession`, `peer-qualification-v2`) + plan links |
| Cut 1: Batch Counters & Reclamation | `src/compiler/80.driver/driver_build/batch_memory_reclaim_v1.spl`, wiring in `native_staged_codegen.spl`, `driver_pipeline_lowering.spl`, `driver_aot_pipeline.spl` | Coordinator | SDN metrics, post-consumer MIR reclaim under opt-in flag, fail-closed release |
| Cut 2: Frozen Provider Table | `src/compiler/20.hir/frozen_provider_table_v1.spl` | Coordinator | `FPT1` seal/validate/publish/pin/overlay/retire, bounds checks, zero ordinary body loads |
| Cut 3: Object Handoff & Carbon Backpressure | `src/compiler/80.driver/driver_build/object_handoff_descriptor_v1.spl` | Coordinator | Zero-copy hits, `SmfObjectSpoolV1` adapter, `FiberSchedV1` watermarks, `ObjectWindowSessionV1`, disk-full recovery |
| Unit & Acceptance Specs | `test/01_unit/compiler/memory/{batch_memory_reclaim,frozen_provider_table,object_handoff_descriptor,carbon_memory_acceptance}_spec.spl` | Coordinator | Built-in matchers only; all 6 Section 6 scenarios exercised and verified natively |
