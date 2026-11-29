# DataFrame and Tile DSL delivery and qualification

**Date:** 2026-11-29  
**Release baseline:** `release/1.0.0` at `f9adb8aa36d`  
**Status:** Implementation plan. Each qualification case below is pending executable evidence.

This plan joins the [typed DataFrame design](../01_research/compiler/collection_planner/simple_typed_dataframe_collections_query_optimizer_2026-09-16.md), [Tile DSL design](../05_design/compiler/simple_tile_dsl_2026-11-29.md) and [Processing Execution V1 architecture](../04_architecture/compiler/dataframe_tile_processing_contract.md). The saved reports retain their original research dates and baseline observations.

## Scope and completion

Delivery covers every operator and capability family in the two design ledgers. The portable reference profiles must execute the full specified semantics, including the CPU simulation of admitted kernel-level collective and asynchronous states. Capabilities that depend on actual device execution, physical memory scope, or exact device instructions have a qualified device route or an explicit rejection. Once a named device profile is admitted, it must install, compile, bind, execute a representative workload, switch cleanly, and accurately report its coverage. Future/provider-specific features stay in the ledger with explicit capability status and tests for unsupported requests.

The user selects a backend through existing configuration and runtime admission. The language-level result, effects and numerical guarantees survive switching. A source program can demand a device or a specific semantic capability and receive a pre-submission error if the selected profile cannot provide it. Both languages must run on the same profile infrastructure and must interoperate via validated buffers, schema and visibility transitions.

## Parallel work and convergence

| Wave | DataFrame lane | Tile lane | Shared/runtime lane | Merge gate |
|---|---|---|---|---|
| 0 | Freeze bracket binding, schema, order, Option, key equivalence, aggregate/window and dynamic boundaries. Inventory existing CollectionPlan and std.df. | Freeze tile descriptors, `@simd` meaning, scalar oracle, strict/default numerics, scope and slots. Preserve legacy fill. | Audit SOSIX operation/wait/completion, generation and device/provider admission. Freeze contract versions, ownership and SDN precedence. | Record truth tables, source/version provenance and all requirement IDs. Astra reviews shared boundaries and explicit disagreements. |
| 1 | Typed scalar filter/project and normal loop lowering, schema/diagnostic parity, O0 fallback. | Versioned tile IR, bounded tile views, masks, CPU GEMM + ReLU, zero/odd extent and legacy tests. | Prepared host binding, checked buffers, actual operation/completion route and lease registry integration. | Execute unchanged source under the reference profile and show differential parity for both domains. |
| 2 | Complete reference joins/group/window/reshape/IO and dynamic crossing, including ordered and effectful operations. Add optimized CPU choices, bounded complexity planner and runtime validation. | Complete reference operation families, descriptor/layout ownership, memory and schedule semantics, staged verifier and optimized CPU/SIMD lowering. | Bind reference and optimized host through one SDN profile family. Implement generation switching, rejection before acceptance, drain/retirement and fault injection. | Reference/optimized switch with identical user source; all portable ledger families have real behavior and parity tests. |
| 3 | Native CUDA and Vulkan candidates for typed primitives, joins/grouping/scan by admitted capability; connector and hybrid plans with ordered/residual stages. | CUDA TileLang, recognized CUTLASS, qualified CuTe and Vulkan native routes in independent worktrees after shared ABI freeze. First device submission requires baseline lease, pending and fail-closed validation. | Prepare provider/target adapters incrementally, stage placements and explicit transfers. Produce cache and artifact records and bounded installations. | Each route proves real device-origin parity for its claimed scope. Explicit profiles and hybrid stage maps are distinct. |
| 4 | Complete remaining plan rewrites, optional source pushdown, device residency, profiling and supported external connectors. | Expert pending/collective lanes, more device/precision profiles, qualified tuning, explicit resource reporting. | Optional performance extensions, cached capability snapshots, versioned admission, offline build and device-loss paths. | Disable all optional extensions and rerun the portable parity corpus. Run strict native, policy and interoperability cases on real devices. |
| 5 | Verify plan complexity scaling, stable semantics across optimization levels and dynamic compatibility. | Verify matched kernel performance, source length, tails, numerical policy and unsupported expert requirements. | Full release-profile matrix, clean install, warm dispatch, publication results and protected branch review. | Every deliverable has a passing evidence record or is explicitly outside the advertised device capability. No portable family may lack a working implementation. |

Waves may overlap wherever the previous gate is unnecessary. Each implementation lane owns its entry points and tests. The shared lane owns boundary types, switching, qualification schema and the merge. Any change to shared semantics needs the two domain owners' review. Astra provides independent architecture review and reviews the shared change before landing. The release branch uses a reviewed work-branch PR.

## SPipe acceptance scenarios

Create executable SSpec scenarios under `test/03_system/feature/processing/` and generated manuals under the corresponding `doc/06_spec/03_system/feature/processing/` directory. Each scenario must exercise the normal source, compiler, provider, or configuration entry point and assert results from an independent oracle or observable authority. Device fixtures require an explicit device profile and report unavailable evidence separately. Placeholder assertions and generated source cannot admit runtime support.

| Requirement | Scenario | Falsifiable result |
|---|---|---|
| PX-01, PX-02 | `prepare_both_frontends_through_same_contract` | Compile and prepare a query and a tile kernel through one profile; inspect stable semantic identities, per-stage placement, leases and actual prepared binding. Malformed versions, effects and descriptors reject before dispatch. |
| PX-03 | `admit_checked_buffers_and_reserve_capacity` | Inject overflow, stale/cross-session references, strided output alias, exhausted credits/workspace and invalid readiness. No submission enters the provider for any rejection. |
| PX-04, PX-05 | `reconcile_and_retire_accepted_submission` | Lose an acceptance reply; inject duplicate and delayed completion, timeout, cancellation, device loss and partial writes. Reconcile without duplicate work. Assert that a caller wait timeout can leave the operation pending, that an operation timeout is a terminal status rather than retirement, and that an unknown observation cannot synthesize a completion. Assert publication state and lease/generation counts separately. |
| PX-06 | `share_dataframe_and_tile_buffers_with_visibility` | Filter/project typed numeric values into a tile operand, execute, then consume the result in a typed query. Compare a canonical copy with approved zero-copy; reject incompatible origin, layout, masks or fence. Verify producer release exactly once. |
| PX-07 | `switch_provider_with_inflight_work` | Prepare/run reference, optimized CPU and an available device/hybrid profile with unchanged source. Complete old tickets after switching; stale or mismatched resource references fail. An unsuccessful preparation leaves the current binding valid. |
| PX-08 | `optional_acceleration_can_be_disabled` | Compare output, order, effect count, exception mapping and numeric acceptance under optional features on/off. Assert hard user-level layout, placement and numerical requirements still apply. |
| PX-09 | `show_execution_origin_and_reject_false_native_evidence` | Strict device execution proves real device origin and independent readback. Compile-only, mixed/host fallback, injected wrong device and unknown completion never count as native evidence. |
| PX-10 | `bound_cache_and_invalidate_on_contract_change` | Change semantics, toolchain, materialized layout, selection and generation independently. Inspect affected layers; canceled compile never publishes. Run cold/warm benchmark under planning and reuse caps. |
| DF-01–12 | `typed_dataframe_operator_and_optimizer_matrix` | Execute every ledger family on scalar reference, optimized host and applicable provider routes. Compare values and schema, stable ordering, UDF effects, nil keys, duplicate multiplicity and overflow/exception behavior. |
| TILE-01–09, REQ-TILE-001–020 | `tile_dsl_operations_and_provider_matrix` | Exercise every ledger family, supported precision and hard requirement on reference and applicable native providers. Verify output against independent oracle, tail/red-zone guards, collective failures, slot lifetimes and artifact admission. |

## Qualification records and nonfunctional measures

The prepared library uses the existing `processing.backend` variant. The default selects the CPU reference. The `processing_cuda_hybrid` and `processing_cuda_strict` profiles in `config/var.sdn` select the same configured executor entry point. Hybrid scans perform the predicate on CUDA and preserve row order through host compaction. Strict CUDA executes the predicate and stable row-ID compaction on the device and admits the native GEMM descriptor. Prepared strict scans transfer the compacted row IDs and leave mask transfer to the diagnostic entry point. The isolated Vulkan scan ring and its SOSIX adapter have passed physical native execution. Configured switching to Vulkan requires the shared owner epoch across providers.

The synchronous CPU and CUDA SOSIX owner retains one result until `take_result`. Submissions use distinct owner generations so reopening a session and slot cannot revive an old ticket. Unknown observations remain available for reconciliation and preserve their outstanding state through an unsuccessful consumption attempt.

The configured SOSIX executor selects CPU, CUDA or Vulkan through the existing `processing.backend` variant and returns the same ticket, observation and result types. The Vulkan profile acquires an exclusive ring from the host-selected device. Preparation verifies its physical generation and admits the U32 scan, and shutdown releases the ring after retirement. Result consumption is passive. Callers observe Vulkan work before consuming its terminal receipt.

The Tile library exposes ordinary `gpu.gemm` calls through `std.gc_async_mut.gpu.tile`. Binary16 views, optional ReLU, and named tile extents lower to the prepared GEMM descriptor under the selected executor. Native execution has compared the whole-result call and an explicit `gpu.gemm_region` call on the CPU reference and strict CUDA. The region entry point validates a rectangle, reads the corresponding operand views and produces an owned result of the selected shape. Cooperative `gpu.tiles` and `@simd` region lowering still require frontend implementation and qualification.

Record the command, exact source revision, canonical configuration, operation and feature IDs, scenario manifest, target/toolchain/provider identities, artifact identity, all stage origins, result digest, correctness oracle, observed time/memory and verdict. Keep execution, compile-only, unsupported, unavailable, incomplete and measured claims distinct. Store structured receipts in SDN. Use a declared precision contract and predeclared thresholds before collecting performance evidence.

- DataFrame. Measure planning CPU time and RSS for unused features, plan growth, long operator chains and join graphs. Test warm cache, scaling for avoidable quadratic plans and transfer-inclusive hybrid break-even. Record complexity symbolic inputs, actual selected algorithm and permitted materialization.
- Tile. Measure host launch, device-only duration, cold compile, cache preparation, transfer, memory and authored-code footprint. Match operation, fusion, tuning budget, precision, shape and tails for vendor comparisons. Record active device synchronizations and measured spill/workspace where available.
- Shared. Report warm dispatch latency and max RSS with prepared profiles. Observe zero compiler producer launch or provider discovery on the warm dispatch path. Bound accepted jobs and in-flight leases, test rapid switching under completion backlog, and observe payload provenance and resource reclamation.
- Release. Run core, library, MCP and LSP smoke gates when source ownership changes require them. Real-device evidence is required for every advertised native matrix row. A host with no hardware can still prove CPU behavior and honest rejection, and its receipt cannot qualify the unavailable row.

Completion requires the two domain ledgers, all PX requirements, the legacy compatibility contracts and the per-profile receipts to agree. Design delivery records pending implementation and evidence explicitly. Implementation and backend support are complete only when their executable gates pass.

The [ARM64 configured scan receipt](evidence/configured_sosix_scan_2026-11-29.sdn) records the same prepared operation running through the default CPU owner and the explicit physical Vulkan profile. Both returned source ordinals `0, 2, 3` and a 24-byte terminal receipt. The executable exercises cross-profile rejection and lease retirement. Explicit SDN device profile execution in the full CLI remains a separate acceptance case.

### Typed filter binding to prepared source rows

The prepared U32 column adapter freezes one member of one contiguous source batch. Its publication token carries the column owner, snapshot generation, schema and member identity, and the batch's row interval. Preparing another scan replaces the previous preparation. A submitted operation pins its snapshot until observed terminal completion and one result consumption. The adapter checks that returned offsets are strictly ascending and within the pinned batch before converting them to source ordinals. Unknown completion keeps the result outstanding.

Compiler integration must derive the schema and member identity from the resolved record declaration, extract that member from the captured receiver exactly once, and select the original records using ordinals from that same capture. The prepared U32 entry point validates a bounded batch and an ordered predicate range. An empty batch has a zero-byte completion with NoWork origin. The scalar path still handles unadmitted predicates and any permitted pre-submission fallback. A rejected or unknown submission cannot authorize re-evaluating an effectful receiver or replaying accepted work.

Run the prepared column scenario alongside a source-level test that distinguishes two U32 fields of the same record. The source-level case must assert the full selected records, an unchanged receiver evaluation count, and the actual provider receipt under each tested profile. The prepared column scenario supplies a separately constructed column and exercises the runtime binding and ordinal contract.

The [prepared DataFrame column receipt](evidence/prepared_dataframe_column_2026-11-29.sdn) records native CPU and physical Vulkan execution of the same frozen U32 batch. Both returned source ordinals 901 and 903. Ordinary bracket syntax still requires the compiler-to-column binding described above.

The combined CUDA/Vulkan native archive runs the same prepared DataFrame fixture on CPU, strict CUDA and physical Vulkan in one executable. CUDA compacts stable row IDs on device. Vulkan executes the predicate on device and compacts on the host. The fixture asserts the output ordinals, transferred bytes and physical device evidence for each admitted route.

The [whole-record gather receipt](evidence/configured_source_record_gather_2026-11-29.sdn) uses two different U32 members with discriminating values and gathers the original records, including their payloads, on CPU, strict CUDA and physical Vulkan. The fixture binds members explicitly. The normal bracket path still needs automatic compiler binding to the captured receiver.

The [Vulkan Tile receipt](evidence/vulkan_tile_gemm_provider_2026-11-29.sdn) covers Scan → strided Tile GEMM → empty Tile → Scan through one configured owner and one lease. It checks the native device UUIDs, passive consumption, cross-program rejection while work is live, and teardown. The Vulkan ring can retain two canonical programs. The physical cache fixture observed exactly two creations during repeated alternation and verified the single-program path separately. Closed operation keys select the embedded shader and its ABI within the ring owner.

The [Tile source receipt](evidence/configured_tile_source_2026-11-29.sdn) records one executable running GEMM → scan → clipped GEMM through CPU, strict CUDA and physical Vulkan. The source functions return the canonical SOSIX ticket. The supplied configured executor owns the operation slot, observes completion and hands out the result once. Invalid shapes and rectangles reject before submission.

The [profile admission receipt](evidence/native_processing_profile_admission_2026-11-29.sdn) verifies named Vulkan profile normalization and the existing CUDA environment override in a native helper fixture. Ordered source selectors retain the selected overlay, explicit source order and exterior entry before the worker handoff. Full CLI qualification still has to cover named selection through ordinary source admission and device execution.

The [cross-domain dataflow receipt](evidence/dataframe_tile_dataflow_2026-11-29.sdn) verifies the canonical-copy portion of PX-06. One configured owner scans source records, gathers the selected values into a binary16 operand, runs GEMM and scans the completed scores back to original record 30. The same executable passes on CPU, strict CUDA and physical Vulkan. Compatible zero-copy import and compiler-generated cross-domain edges have separate acceptance cases.

The Tile fixture also qualifies empty output rows and columns as zero-byte NoWork through all three configured profiles. A zero inner dimension still writes a nonempty output with the declared shape, including the expected zero values and the selected execution origin.

The [CUDA hybrid dataflow receipt](evidence/cuda_hybrid_dataflow_2026-11-29.sdn) verifies the same canonical-copy workload on that additional profile. Both scans report CUDA predicate execution with host compaction. GEMM reports native CUDA. The final source record, transferred byte counts and SOSIX generations agree with the other profiles' fixture results.

The [physical Vulkan overlay receipt](evidence/vulkan_source_overlay_processing_2026-11-29.sdn) exercises the configured opener with the actual Vulkan source overlay and no explicit provider argument at the application call site. The retained compiler consumed the ordered source roots from the selection contract. The new named-CLI admission path still has its own full compiler gate.

### Qualified configured operations

| Profile | U32 range scan | Binary16 GEMM with binary32 output | Legacy fill and rectangle |
|---|---|---|---|
| CPU reference | Host | Host | Host |
| CUDA hybrid | CUDA predicate and host compaction | Native CUDA | Host |
| CUDA strict | Native CUDA predicate and stable compaction | Native CUDA | Preparation rejects the unsupported operation |
| Vulkan hybrid | Vulkan predicate and host compaction | Native Vulkan when required FP32 controls are available | Host |

The [legacy placement receipt](evidence/processing_hybrid_legacy_2026-11-29.sdn) verifies both host operations and the following scan through the same executor and slot lifecycle. It also checks extent overflow, strict rejection, and stage origin. The [descriptor ownership receipt](evidence/prepared_processing_descriptor_ownership_2026-11-29.sdn) covers metadata snapshotting while leaving retained inputs readable at submission. Complete language coverage continues to follow the operation ledgers and frontend gates above.

The attached-column variant of the [dataflow receipt](evidence/dataframe_tile_dataflow_2026-11-29.sdn) uses the typed DataFrame adapter for both queries and the same caller-owned executor for GEMM. One native executable passed CPU, CUDA hybrid, strict CUDA, and physical Vulkan. Each attached stage retains its own field identity and ticket through consumption. Detaching leaves the provider available to the next stage. The fixture supplies typed field captures directly, and compiler-generated captures remain a separate acceptance case.
