# System Test Plan — Carbon Compiler & BuildRunner Shared Memory

**Feature:** `carbon_compiler_buildrunner_shared_memory`  
**Requirements:** [carbon_compiler_buildrunner_shared_memory.md](../../02_requirements/feature/carbon_compiler_buildrunner_shared_memory.md)  
**Design:** [carbon_compiler_runner_memory_design_v1.md](../../05_design/compiler/memory/carbon_compiler_runner_memory_design_v1.md)

## Traceability Matrix

| Requirement | Unit / Acceptance Spec | System SPipe Spec | Verification Evidence |
|---|---|---|---|
| `REQ-MEM-001` | [batch_memory_reclaim_spec.spl](../../../test/01_unit/compiler/memory/batch_memory_reclaim_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Real native `rt_rc_share`/`rt_rc_release`/`rt_heap_graph_bytes` + batch counters SDN |
| `REQ-MEM-002` | [frozen_provider_table_spec.spl](../../../test/01_unit/compiler/memory/frozen_provider_table_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Validated `FPT1` seal/decode + corrupt/truncated/magic/checksum failure rejections |
| `REQ-MEM-003` | [frozen_provider_table_spec.spl](../../../test/01_unit/compiler/memory/frozen_provider_table_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Multi-worker & 16-importer shared provider overlay test (1 resident artifact row set) |
| `REQ-MEM-004` | [carbon_memory_acceptance_spec.spl](../../../test/01_unit/compiler/memory/carbon_memory_acceptance_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Paused reader gen 17->18 + ordinary vs inline invalidation |
| `REQ-MEM-005` | [carbon_memory_acceptance_spec.spl](../../../test/01_unit/compiler/memory/carbon_memory_acceptance_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | `PointcutMatchCacheV1` negative match miss & updated join point match |
| `REQ-MEM-006` | [object_handoff_descriptor_spec.spl](../../../test/01_unit/compiler/memory/object_handoff_descriptor_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Zero-write cached/SMF spool handoff, deterministic order, `FiberSchedV1` watermarks |
| `REQ-MEM-007` | [carbon_memory_acceptance_spec.spl](../../../test/01_unit/compiler/memory/carbon_memory_acceptance_spec.spl) | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | Window `live_window_bytes == 0`, byte-exact slice reread, disk-reserve & cancel safety |
| `REQ-MEM-008` | — | [carbon_shared_memory_efficiency_spec.spl](../../../test/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.spl) | `BuildRunnerSharedMemorySessionV1` pipelined build, cancel cleanup, sustained generations, SDN receipt |

## Generated Manual Destination

- [carbon_shared_memory_efficiency_spec.md](../../06_spec/03_system/app/buildrunner/feature/carbon_shared_memory_efficiency_spec.md)
