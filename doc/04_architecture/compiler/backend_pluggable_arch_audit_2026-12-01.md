# Backend Pluggable-Architecture Audit (2026-12-01)

Scope: every codegen backend except STile producers (owned by the tileplug lane).
Criteria: the five properties set by the owner for this audit. P1-P3 are mandatory properties 1-3 of
`doc/03_plan/release/1.0.0/slim_frontend_extensible_backends_plan_2026-11-30.md` §1; P4 is from that plan's §1 executive summary; P5 is owner-stated (not in the plan §0-§2):

- P1: a new backend/attribute/intrinsic needs no frontend rebuild
- P2: a missing or unsupported backend fails early and explicitly
- P3: no plugin load or per-node cost when the backend is unused
- P4: the frontend owns the language, not targets
- P5: static host backend + dynload for all others

Paths are relative to `src/compiler/`.

## Shared selection path

- Name -> `BackendKind`: `70.backend/backend/backend_helpers.spl` `backend_for_name` (~266-296, repeated 486-512);
  enum `70.backend/backend/backend_types.spl:24-50` (21 hard-coded variants).
- Codegen: `codegen_factory.spl` -> `select_static_backend_v1` (`static_backend_registry.spl:261`);
  the static table `active_static_backend_table_v1` (`:242`) holds only Cranelift, Interpreter, Llvm; `validate_k1_static_backend_table_v1` (`:74-98`) also admits an LLVM-only policy (Interpreter + Llvm, `:92-97`). Any other kind ends in
  `panic("{code}: backend=...")` at `codegen_factory.spl:29`.
- Admission: `70.backend/backend_plugin/loader.spl` `admit_backend_plugin`, `dynamic_loader.spl:140`,
  `99.loader/provider_admission/admission.spl`. The plugin registry knows only `llvm` and `cranelift`
  (`backend_plugin/registry.spl:46,55`).
- Bypass: `80.driver/driver_backend_plugin_selection.spl:48-59` returns `false` for
  cuda/ptx/hip/hip-cpp/hsaco/rocm/opencl/vulkan/spirv/vhdl/byl/irtc/mllvm-qemu/wasm/c/lua/llvm-lib/native, so those names never reach admission.

## Table

| Backend | Selected | Static / dynload | Admission | Frontend coupling (00-60) | Violations |
|---|---|---|---|---|---|
| LLVM | helpers:270; registry:16 (default AOT) | static, kernel-linked (static_registry:242) | yes, builtin (registry:46) | `"llvm` 65 hits/16 files; `50.mir/_MirLowering/module_lowering.spl:781`; `60.mir_opt/mir_opt/pattern/rule_engine.spl:109` | P4 |
| Cranelift | helpers:268 | static (static_registry:242; dropped under LLVM-only policy :92-97) | yes (registry:55) | 9 hits/5 files; rule_engine.spl:107 | P4 (minor) |
| Interpreter | helpers:282 | static (static_registry:242) | table only | 8 hits/7 files | minor |
| Vulkan / SPIR-V | helpers:290 | in-tree `vulkan_backend.spl`; runtime dynloaded | bypassed (driver_sel:57) | `50.mir/mir_lowering_stmts.spl`, `function_lowering.spl:628,925` branch on `current_gpu_kernel_target == "vulkan"`; gpu_checker:127,147 | P1 P2 P3 P4 |
| CUDA / PTX | helpers:284; `00.common/cuda_backend_policy.spl` | in-tree `cuda_backend.spl`; runtime dynloaded | bypassed (driver_sel:55) | policy lives in 00.common; `50.mir/_MirLowering/function_lowering.spl:2579-2581`; `00.common/_Attributes/decl_attrs.spl:222,269` `OptimizationBackend.Cuda` | P1 P2 P4 |
| OpenCL | helpers:288 | in-tree, not in table | bypassed | gpu_checker:126,145; function_lowering `case OpenCL` | P1 P2 P4 P5 |
| HIP | helpers:286 | in-tree, not in table | bypassed (driver_sel:55) | gpu_checker:125,143 | P1 P2 P4 P5 |
| Metal | no `BackendKind` variant | none | none | gpu_checker:128,149; function_lowering:2580 | P4 (frontend names a target with no backend) |
| WASM | helpers:276 | `wasm_codegen_adapter.spl`, not in table | bypassed (driver_sel:59) | `"wasm` 14 hits/7 files | P2 P5 |
| C / C++ | helpers:292 | in-tree, not in table | bypassed | none | P2 P5 |
| Lua, IrTc, VHDL, Lean, BYL, LlvmLib, Native | helpers:272-298 | in-tree, not in table | bypassed | low | P2 P5 |

## Cross-cutting findings

- P1: closed enums `BackendKind`, `OptimizationBackend` (`00.common/_Attributes/decl_attrs.spl:222`) and `GpuKernelTarget`
  (gpu_checker). MIR imports `is_gpu_intrinsic` from 70.backend
  (`_MirLoweringExpr/expr_dispatch.spl:57`, `method_calls_literals.spl:47`, `switch_operators_calls.spl:58`).
- P2: non-table backends fail through `panic`, not a structured early diagnostic, and the driver sends them around admission.
- P3: string compares on `current_gpu_kernel_target` in MIR lowering run on every node even when no GPU backend is used.
- P5: only llvm/cranelift/interpreter follow the static-host + dynload model.

## Severity ranking

Vulkan > CUDA > OpenCL ~ HIP > Metal > WASM > C/Lua/others > LLVM > Cranelift > Interpreter.

## Mechanical detection (layers 00-60)

- `^\s*(pub )?use compiler\.backend\.`: 13 lines/11 files
- target string literals: `"cuda"` 20, `"vulkan"` 17, `"opencl"` 13, `"hip"` 9, `"metal"` 9, `"wasm` 14, `"llvm` 65
- `case (Cuda|Vulkan|Hip|OpenCL|Metal|Wasm|Ptx|Spirv|Cranelift|Llvm)\b`: 12
- `BackendKind\.`: 25
- `current_gpu_kernel_target ==`: 10 sites in 3 files of 50.mir

Planned gate: `scripts/check/check-backend-pluggable-arch.shs` (ratchet on these counts, advisory first).
Its `.shs` change needs owner approval before landing.
