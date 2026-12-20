# Engine2D Metal, Pure-Simple 2D, and DirectX Architecture & Plan Specification

> Covers `DirectXSubmissionReceipt` (`src/lib/common/gpu/engine2d/directx_submission_receipt.spl`), `MetalPipelineCache` & `ComputeSessionKind` (`src/lib/nogc_sync_mut/gpu/engine2d/{metal_session.spl,backend_session.spl}`), `Prepared2DPlan` (`src/lib/common/ui/ui_scene_prepared2d.spl`), and cross-references across the architecture, detail design, roadmap, and Carbon task breakdown artifacts.

```mermaid
flowchart LR
    SPEC["engine2d_metal_pure_simple_directx_plan_spec"] --> DX["directx_submission_receipt"]
    SPEC --> METAL["metal_pipeline_cache + backend_session"]
    SPEC --> PREP["ui_scene_prepared2d"]
    SPEC --> DOCS["architecture + design + roadmap + carbon_tasks"]
```

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## Artifact Ownership Summary

| Artifact | Purpose |
|----------|---------|
| `doc/04_architecture/ui/engine2d_metal_pure_simple_directx_architecture.md` | Shared `DrawIrRenderTarget` / `Engine2D` / `GuiRenderer` / `BrowserRenderer` layering and Tier-1 dynlib alignment (`P4a` -> `P4b`) |
| `doc/05_design/ui/pure_simple_2d_and_directx_backends.md` | Primitive gap matrix, `spl_directx.dll` + HLSL detail design, Metal `CAMetalLayer`, and Pure-Simple 2D tile/arena/SIMD design |
| `doc/03_plan/ui/pure_simple_2d_directx_metal_roadmap.md` | Priority-ordered Phase 0–3 execution roadmap and Windows/macOS/Linux/SimpleOS verification gates |
| `doc/03_plan/agent_tasks/pure_simple_2d_directx_metal_backends.md` | Wave 0–3 Carbon parallel agent lanes with disjoint file ownership |

<details>
<summary>Full Scenario Manual</summary>

# Engine2D Metal, Pure-Simple 2D, and DirectX Architecture & Plan Specification

## Scenarios

### Engine2D Metal, Pure-Simple 2D, and DirectX Architecture & Plan Contract

#### 1. verifies DirectX submission receipt lifecycle transitions fail closed

1. Call `directx_submission_receipt_submitted(0)` and `directx_submission_receipt_submitted(42)`.
   - Expected: ID `0` returns `DIRECTX_SUBMISSION_PHASE_REJECTED` (`terminal == true`); ID `42` returns `DIRECTX_SUBMISSION_PHASE_SUBMITTED` (`terminal == false`, `gpu_finished_observed == false`).
2. Poll with `event_query_signalled = false`, attempt early `complete`, then poll with `true`, `complete`, and `retire`.
   - Expected: `poll(false)` stays `submitted`; early `complete` stays `submitted`; `poll(true)` -> `gpu_finished` -> `completed` -> `retired` (`terminal == true`).
3. Reconcile stale receipt with native phases `4` and `-1`, and invoke `directx_submission_receipt_native_failure`.
   - Expected: phase `4` converges to `retired`; phase `-1` and native failure transition terminally to `rejected`.

#### 2. verifies MetalPipelineCache 4-slot cap and ComputeSessionKind baselines

1. Populate `MetalPipelineCache.create()` with 4 distinct pipeline names, then insert a 5th (`"overflow"`).
   - Expected: first 4 return `""` and remain discoverable via `find_pipeline`; 5th returns `"pipeline cache full (max 4)"` and `count` stays `4`.
2. Record 5 pipelines on `MetalComputeSession.create("compute")` and inspect `ComputeSessionKind` names (`cpu`, `cpu_simd`, `metal`, `vulkan`, `webgpu`).
   - Expected: `cache_reject_count_get() == 1`, `last_cache_rejection_get() == "pipeline:p4"`, and all five `ComputeSessionKind` names match canonically.

#### 3. verifies Pure-Simple Prepared2D cache keys and offscreen batch flags

1. Build inline (`UI_SCENE_PREPARED2D_FLAG_NONE`) and offscreen (`UI_SCENE_PREPARED2D_FLAG_NEEDS_OFFSCREEN`) `Prepared2DBatch` values and construct `Prepared2DPlan`.
   - Expected: `ui_scene_prepared2d_batch_needs_offscreen` returns `false` and `true` respectively.
2. Derive `Prepared2DCacheKey` for viewport generations `3` and `4`.
   - Expected: identical `(scene_generation, capability_key, viewport_generation)` compares equal; bumped viewport generation compares unequal.

#### 4. verifies architecture, detail design, roadmap, and Carbon task artifacts cross-reference cleanly

1. Verify existence and key contract tokens across all four Markdown artifacts.
   - Expected: architecture, detail design, roadmap, and Carbon task files all exist and reference `DrawIrRenderTarget`, `DirectXSession`, `SoftwareDrawIrRenderTarget`, `CAMetalLayer`, `spl_directx.dll`, `P4a`, and all five Carbon implementation lanes (`Carbon-PS2D-Core`, `Carbon-PS2D-Glass-Text`, `Carbon-DX-SFFI-HLSL`, `Carbon-DX-DrawIR-Swapchain`, `Carbon-GUI-Web-Showcase-Parity`).

</details>
