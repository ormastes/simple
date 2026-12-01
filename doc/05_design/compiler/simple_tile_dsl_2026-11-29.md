# STile (Simple Tile)

> Formerly "Simple Tile DSL".

## Backend-independent language design, architecture, and implementation plan

**Date:** 2026-11-29  
**Document revision:** 1.2 — design revision, not a deployed language or ABI version. 1.0 = original proposal (2026-11-29); 1.1 = §23 implementation design revision (2026-11-29); 1.2 = Fable reconciliation against `release/1.0.0` (2026-11-30, §24).  
**Repository:** [ormastes/simple](https://github.com/ormastes/simple)  
**Inspected baseline:** `main` at `e4ce64e689f8aae27769f7ee730befa1664bdb0a` (revision 1.0). **Fable revision 1.2 baseline:** `origin/release/1.0.0` at `474cfd38818` (2026-11-30); every "already implemented" statement in §24 and in the companion plan refers to that commit, not to the 1.0 pin.  
**Status:** Consolidated proposal grounded in a read-only source and official-documentation review. No Simple implementation was changed. No proposed example was compiled, and no GPU performance measurement was run.

> **Fable revision 1.2 (2026-11-30).** Sections 1–22 are the owner's text; §23 is revision 1.1. Revision 1.2 changes no central decision. It (a) repairs the 17 code fences that had been landed as `~~` and did not render, (b) adds dated `**Fable revision 1.2**` callouts where the 1.0 pin is stale against `release/1.0.0`, and (c) adds §24 with the done/partial/missing reconciliation. The phased delivery, lane split, and reconciliation table live in the companion plan: [Simple Tile DSL implementation plan](../../03_plan/compiler/tile_dsl/simple_tile_dsl_implementation_plan_2026-11-30.md). Glossary: [`doc/glossary.md` § Simple Tile DSL](../../glossary.md#simple-tile-dsl).

**Central decision:** Keep one concise, typed tile API. Infer ordinary details; permit local, explicit refinements when necessary. Keep backend selection, target ISA, vendor toolchains, and deployment policy outside application/kernel `.spl` source.

This document consolidates the entire discussion: TileLang versus CUTLASS, code length and performance, a higher-level Simple interface, detailed tile programming, backend integration, grammar, configuration, compiler/runtime ownership, safety, tests, and phased delivery. All example code, configuration, API names, and commands introduced here are **proposed** unless a section explicitly identifies existing repository evidence.

---

## Contents

1. [Binding design decisions](#1-binding-design-decisions)
2. [Verified starting point in Simple](#2-verified-starting-point-in-simple)
3. [TileLang, CUTLASS, and CuTe comparison](#3-tilelang-cutlass-and-cute-comparison)
4. [One DSL with progressively explicit detail](#4-one-dsl-with-progressively-explicit-detail)
5. [Canonical examples and their exact meaning](#5-canonical-examples-and-their-exact-meaning)
6. [Small public API and typed object model](#6-small-public-api-and-typed-object-model)
7. [Detailed control without a second language](#7-detailed-control-without-a-second-language)
8. [Numerics, bounds, ownership, and synchronization](#8-numerics-bounds-ownership-and-synchronization)
9. [Grammar and frontend design](#9-grammar-and-frontend-design)
10. [SDN configuration and backend selection](#10-sdn-configuration-and-backend-selection)
11. [Compiler and ProcessingIR architecture](#11-compiler-and-processingir-architecture)
12. [Backend adapter designs](#12-backend-adapter-designs)
13. [Runtime, ABI, deployment, and provider lifetime](#13-runtime-abi-deployment-and-provider-lifetime)
14. [Compiler cost, caching, and bootstrap isolation](#14-compiler-cost-caching-and-bootstrap-isolation)
15. [LSP, diagnostics, and profiling](#15-lsp-diagnostics-and-profiling)
16. [Performance and code-size evaluation](#16-performance-and-code-size-evaluation)
17. [File-by-file implementation and refactoring map](#17-file-by-file-implementation-and-refactoring-map)
18. [Phased implementation plan](#18-phased-implementation-plan)
19. [Requirements, acceptance tests, and traceability](#19-requirements-acceptance-tests-and-traceability)
20. [Risks, limitations, and decision gates](#20-risks-limitations-and-decision-gates)
21. [Completion criteria and recommended first delivery](#21-completion-criteria-and-recommended-first-delivery)
22. [Sources and evidence scope](#22-sources-and-evidence-scope)
23. [Implementation design revision 1.1](#23-implementation-design-revision-11)
24. [Fable revision 1.2 — reconciliation against release/1.0.0](#24-fable-revision-12--reconciliation-against-release100)

---

## 1. Binding design decisions

### 1.1 What the design promises

A developer should be able to start with a matrix operation or a few tile operations, then expose only the details that matter for the kernel.

**Simple syntax does not require simplistic semantics.** The language can hide repetitive address calculation, default layouts, tail handling, and common pipeline construction while retaining explicit controls for expert work.

The realistic promise is:

> Simple by default; explicit where needed; backend selection outside source; unsupported requirements diagnosed precisely.

It is not a promise that every CuTe program becomes portable, that all kernels fit in five lines, or that a new frontend automatically matches hand-tuned performance.

### 1.2 Non-negotiable rules

| Area | Decision |
|---|---|
| Source syntax | Reuse ordinary Simple functions, annotations, calls, named arguments, types, loops, and indentation. Introduce no tile-specific reserved keyword. |
| One API | Easy and advanced forms use the same tensor views, tile operations, fragments, and effect model. |
| Backend selection | Never put backend names, vendor imports, ISA dispatch, or toolchain strings in application/kernel `.spl` code. |
| Configuration owner | Extend existing `config/var.sdn`, variation resolution, environment admission, and build planning. Do not add a parallel resolver. |
| Semantic contract | Shapes, dtypes, bounds behavior, alias restrictions, and numerical permissions remain authoritative across every backend. |
| Explicit detail | A supplied exact source argument is a constraint. It is not silently ignored because another backend prefers something else. |
| Inference | Omitted fields may be inferred or tuned. Preferences must be explicitly identified as preferences. |
| Backend coverage | A provider advertises and validates its supported subset. Unsupported hard requirements fail before submission. |
| Runtime ownership | Reuse SOSIX, existing GPU providers, completion records, buffer leases, and generation retirement. No second GPU scheduler. |
| Compiler ownership | Extend the existing ProcessingIR/portable-compute owners. Do not introduce a competing tile compiler stack. |
| HIR reuse | Keep semantic information target-neutral where valid; store target-specific choices in target-scoped lowering records. |
| Safety | Required validity checks remain mandatory in all builds. Expensive supplementary analysis belongs in lint, diagnostic builds, and CI. |
| Evidence | Parsing, IR generation, compilation, device execution, correctness, and performance are separate milestones. |

Backend-specific implementation code necessarily exists inside compiler plugins and native providers. The prohibition applies to the **authored portable application/kernel DSL and its dispatch logic**, not to the internal implementation of a backend. Generated provider code may contain vendor APIs; users must not need to maintain it.

### 1.3 What stays out of scope initially

Initial support does not include arbitrary dynamic Python, arbitrary C++ template translation, general GPU recursion, device-side host coroutines, automatic multi-GPU distribution, or unrestricted device memory allocation.

VHDL/RTL, unusual accelerator memory spaces, cluster-wide protocols, sparse/block-scaled operations, and instruction-specific expert extensions are later capability lanes. They must not delay a small correct core or be advertised as implemented by sharing a type name.

---

## 2. Verified starting point in Simple

### 2.1 Source evidence, not inferred completeness

The repository branch API resolved `main` to the commit above, whose merge message promotes `release/1.0.0` onto main. The inspection is pinned to that revision rather than to an assumed future branch state. [R01]

| Inspected component | What the source establishes | Consequence for this plan |
|---|---|---|
| `src/lib/common/processing/processing_ir.spl` | A small flat representation for `FillU32` and `FillRectU32`, with validation and a CPU oracle. | A general tile IR requires real extension work; it does not already exist in this file. |
| `backend_contract.spl` | Separate artifact, compile-evidence, and device-readback records. | Preserve and extend this distinction instead of calling code generation “GPU support.” |
| `processing/backend_pipeline.spl` | Existing artifact and device-probe entry points for several target identities. | Integrate adapters here or beneath the same owner; harden unsupported-target handling. |
| Processing Backend Guide | A planned portable-compute layer and a restricted kernel subset; it explicitly warns against a third planner. | Reuse the existing direction, but qualify each implemented operation. |
| SIMD/GPU/SOSIX variation design | Existing environment, variation, binding, and service owners are named. | Extend those owners; do not duplicate target catalogs or resource lifecycles. |
| `config/var.sdn` | Its header explicitly says it uses a bootstrap-safe line reader, not the full SDN parser. | The richer schema below needs parser/schema work and migration tests. |
| `TargetHIR` | A read-only target-bound identity facade exists. | Reuse it; do not claim every target-dependent write has already moved out of shared HIR. |
| MIR symbol-write migration | Comments state that live symbols are still allocated and immutable-base/overlay splitting is incomplete. | Keep tile lowering isolated and gate concurrent target reuse on real invariance tests. |
| Syntax quick reference | Ordinary calls, named arguments using `name: value`, functions, loops, and generic forms are documented. | Reuse this grammar; do not copy Python keyword-argument syntax. |
| Arrow-update design | It documents a seed/self-host parity gap for `x->method(...)`. | Use assignment in baseline examples; add the arrow convenience only through the existing parity work. |

Evidence: [R02]–[R11]. These are source/design observations, not successful compiler or hardware tests.

> **Fable revision 1.2 (2026-11-30).** The table above describes the 1.0 pin. On `release/1.0.0` (`474cfd38818`) three rows are stale: (1) `processing_ir.spl` is still fill/rect-only, but a checked **tile GEMM IR already exists beside it** in `src/lib/common/processing/tile_ir.spl` (`ProcessingTileF16View`, `ProcessingTileGemmIr`, `ProcessingTileOutputRegion`, validation, CPU reference, f16 packing); (2) `backend_pipeline.spl` is no longer the tile route — tile work is prepared and submitted through `src/lib/gc_async_mut/processing/configured_sosix.spl` / `prepared_backend.spl` over the `std.common.contracts.sosix.processing_execution_v1` contract, with device executors `cuda_tile_gemm.spl`, `vulkan_ring_tile_gemm.spl` and `vulkan_tile_shader.spl`; (3) `config/var.sdn` still uses the bootstrap-safe line reader, but it **already carries** a `processing.backend` variant group (`processing_cuda_hybrid|cuda_strict|vulkan_hybrid|vulkan_strict` profiles, default in `backend_selection.spl`, enum `backend_profile.spl`). The remaining rows (TargetHIR facade, MIR symbol-write migration still unsplit, arrow parity gap) were re-verified as current. Full table: §24.

### 2.2 Important compatibility decisions

1. **Do not declare `gpu.tiles`, `gpu.fragment`, `gpu.pipeline`, or universal Simple-to-TileLang translation already implemented.** They are the proposed API in this document. *Fable revision 1.2:* still true on `release/1.0.0`; `src/compiler/70.backend/gpu_intrinsics.spl` has no tile/fragment/MMA identity. What **does** exist is the library-level easy form `std.gc_async_mut.gpu.tile` (`matrix_f16_bits`, `gemm`, `gemm_region`, exercised by `test/03_system/feature/processing/tile_source_gemm_spec.spl`, requirements TILE-01..03/PX-01/PX-07). It takes an explicit `ConfiguredSosixProcessingExecutor` argument; the implicit-executor `gpu.gemm(a, b)` form of §5 is a frontend task, not a library gap.
2. **`@simd` is one intent; the iteration domain decides (owner decision 2026-11-30, "One intent, target decides").** `@simd` means data-parallel kernel intent. Inside a `gpu.tiles` / tile iteration domain it has cooperative GPU (SIMT) semantics; everywhere else it means CPU SIMD vectorization. It is the same annotation, not two; the domain resolves which semantics apply. The MIR tier label `case Simd: "simd"` in `src/compiler/50.mir/_MirLowering/function_lowering.spl` is unchanged (CPU-SIMD tier). The tile-domain classification is delivered with the HIR tile-domain flag (TL1-H); TL0-A is the decision record only.
3. **Keep the existing annotation vocabulary.** The examples retain the requested `@simd` surface. Internally, tile iteration carries cooperative-kernel semantics; a CPU vector lane and a GPU thread are not the same thing.
4. **Do not make arrow syntax a dependency of the tile project.** `acc = acc.mma(x, y)` is the baseline; `acc->mma(x, y)` is equivalent convenience after its general-language contract is implemented.
5. **Preserve old fill/drawing behavior.** Extend the existing IR with explicit versioning and adapters, rather than forcing all existing users into an immediate rewrite.

---

## 3. TileLang, CUTLASS, and CuTe comparison

### 3.1 Compare equivalent abstraction levels

“CUTLASS versus TileLang” is incomplete unless the CUTLASS interface is identified.

| Interface | Typical authoring level | Where it is concise | What the author may still control |
|---|---|---|---|
| CUTLASS C++ device GEMM / compiled-kernel library interface | Configure and launch an existing GEMM/operator family. | Standard supported operations can have a short call site. | Operation types, layout, shapes, schedules, epilogues, and other supported template/builder options. |
| CuTe C++ / CuTe Python DSL | Compose and author lower-level CUDA kernels. | Python removes much template spelling, but expert kernels still expose machinery. | Layout algebra, operand partitions, copy/MMA atoms, work decomposition, and pipelines. |
| TileLang | Author algorithms over tiles using Python-based syntax. | Regular tiled loops and common pipelines can be compact. | Memory placement, layouts, loop/pipeline annotations, and lower-level operations where supported. |
| Proposed STile | Start with semantic operations and refine the same typed operations. | Ordinary GEMM and fusion need little compulsory scheduling code. | Tile sizes, memory scope, layouts, ownership maps, scheduling, numerics, and explicit device operations. |

CUTLASS's configured operator use can indeed look simpler than writing an explicit TileLang kernel. That is a valid observation, not a contradiction. The fair comparison for **custom kernel authoring** is TileLang against CuTe or lower-level CUTLASS components. [E01][E02][E03]

### 3.2 Grammar and API mapping

These are API-family mappings, not standalone runnable programs.

| Intent | TileLang spelling/family | CuTe spelling/family | Proposed Simple spelling |
|---|---|---|---|
| Function/kernel declaration | Python function plus JIT/kernel construction | `@cute.kernel` / `@cute.jit` | Existing `fn` plus reconciled `@simd` intent |
| Iterate output tiles | Kernel grid and tile indexing | Local tiling and cooperative partitions | `for t in gpu.tiles(c)` |
| Allocate accumulator | `T.alloc_fragment` | Operand/accumulator fragment construction | `gpu.fragment<f32>(t.shape, fill: 0)` |
| Matrix multiply-accumulate | `T.gemm` | `cute.gemm` with an MMA operation | `acc.mma(x, y)` |
| Ready data movement | `T.copy` | Copy operations plus required coordination | `gpu.load(view)` |
| Pipeline | `T.Pipelined` | Pipeline objects and producer/consumer protocols | `gpu.pipeline(range, step: ..., stages: ...)` |
| Storage layout | Layout annotations | Composable layout objects | `gpu.layout(...)` and ordinary methods |
| Worker mapping | Inference or explicit annotations | Tiled/thread partitions | `gpu.distribution(...)` |
| Device async | Explicit copy/MMA primitives and waits | Atom/pipeline-specific protocols | Typed pending handles and scoped waits |
| Host target selection | Target/compiler configuration | CUDA compilation configuration | Existing SDN/build/environment owners only |

The three languages do not share an identical abstract machine. A similar operation name is not proof of identical completion, memory visibility, or numerical behavior.

### 3.3 What can and cannot be carried across

| Requirement | Proposed common DSL | Limitation |
|---|---|---|
| GEMM, reductions, elementwise fusion | Yes, with defined contracts and provider coverage. | Performance and fusion availability vary. |
| Explicit tile extents and pipeline slots | Yes. | Particular sizes may be illegal or inefficient on a selected target. |
| Storage transformations and ownership mapping | Yes, through typed descriptors. | Some mappings need communication or cannot map to a provider's supported instructions. |
| Arbitrary producer/consumer scheduling | Advanced staged feature. | Requires verified lifetime, visibility, and collective protocols. |
| Exact vendor instruction selection | Not in portable application source. | Put the requirement in deployment/provider configuration; the provider must prove its lowering. |
| Every CuTe hardware primitive | No universal guarantee. | Some need a new semantic operation and provider extension; configuration alone cannot invent missing semantics. |
| One kernel on every GPU API | No universal guarantee. | Source portability is qualified per operation and capability subset. |
| CPU fallback for everything | No. | Device-only resources, required native execution, or partially completed effects can make fallback invalid. |
| Identical floating-point bits everywhere | Only under a specifically admitted reproducibility contract. | Ordinary accumulation type alone is insufficient. |
| Peak performance without tuning | No. | Inference is a starting point, not evidence of optimality. |

### 3.4 TileLang and CuTe are not mutually exclusive

TileLang's current target documentation includes a `cutedsl` route that depends on NVIDIA's CUTLASS DSL package. Therefore the proposed integrations can compose:

- Simple to a recognized CUTLASS operator.
- Simple to TileLang, then an admitted device target.
- Simple to TileLang, then CuTe.
- Simple directly to CuTe for supported expert capabilities.

These are **proposed Simple routes**, not verified Simple features. A target appearing in TileLang documentation does not establish equal operation coverage on every target. [E04]

### 3.5 Performance and code-size conclusion

No universal speed ranking is justified here. TileLang can benefit from a specialized or fused algorithm; CUTLASS can be excellent for a supported tuned operator; either can lose on a different shape or precision policy.

Similarly, no “X times shorter” claim is made. Count call-site code, authored kernel code, scheduling/configuration, wrappers, and generated output separately. Section 16 defines the experiment needed to make numerical claims.

### 3.6 Short code comparison: invocation versus kernel operation

These independently written excerpts illustrate abstraction boundaries, not complete programs or a benchmark. Assume the operation/configuration, buffers, and necessary setup already exist.

**Configured CUTLASS C++ invocation:**

```cpp
Gemm operation;
auto status = operation(arguments);
```

This can launch a whole supported GEMM. The `Gemm` type, argument construction, resource management, and error handling are outside the excerpt. They must be counted in an end-to-end source-size comparison. The initial Simple adapter uses these C++ device/library concepts; it is distinct from NVIDIA's separately named CUTLASS Operator API.

**TileLang tile-level update:**

```python
T.gemm(a_tile, b_tile, accumulator)
```

**CuTe tile-level update:**

```python
cute.gemm(mma_atom, destination, a_part, b_part, accumulator)
```

The CuTe operands must already be partitioned for the operation. Required operation-specific completion still has to occur before dependent consumption.

**Proposed Simple update at the same algorithmic point:**

```simple
acc = acc.mma(a_tile, b_tile)
```

The proposed Simple call returns a ready logical accumulator. The compiler/provider owns any admitted internal partitioning and completion not explicitly constrained by the author.

These short calls can all look simple because substantial work is represented by their arguments or library definitions. The meaningful ergonomic question is how much setup and detailed control must be authored for the **same complete kernel**, not which multiply line is shortest. Full Simple easy/explicit examples follow in Section 5.

---

## 4. One DSL with progressively explicit detail

### 4.1 The five levels are teaching levels, not five grammars

| Level | Author supplies | Compiler/provider supplies |
|---|---|---|
| 0 — Matrix expression | The operation and visible mathematical fusion. | Legal operation recognition, allocation/dispatch policy, and optional fusion. |
| 1 — Semantic tile operation | Output tiles and a tile-level mathematical operation. | Tile defaults, memory plan, mapping, tails, and common schedule. |
| 2 — Explicit tiled algorithm | Tile extents, K loop, loads, accumulator, stores. | Legal lane mapping, common synchronization, and lowering. |
| 3 — Layout and schedule refinement | Storage maps, ownership maps, resource constraints, scheduling details. | Verification, compatible primitive selection, and code emission. |
| 4 — Expert device coordination | Typed asynchronous operations and explicit producer/consumer lifecycles. | Validation and exact admitted lowering, not invention of missing synchronization. |

A developer may mix levels inside one function, subject to effects and ownership. One unusually complex load does not require replacing the whole function with a vendor-language block.

### 4.2 Prefer refinement over repeated configuration

The common case must not require all of the following:

- Thread count.
- Warp/subgroup count.
- Copy atom.
- MMA atom.
- Register layout.
- Shared-memory swizzle.
- Barrier number.
- Pipeline stage ordering.
- Backend name.
- Device architecture.

Infer what is safely inferable. Expose the rest as ordinary typed arguments or helper values. Do not introduce a large mandatory `schedule` object just to multiply two matrices.

### 4.3 Keep source intent and hardware realization separate

A source-level requirement such as “this tile is shared by the workgroup” is meaningful without naming a vendor. A demand for a particular instruction encoding is not a portable algorithm property.

Conversely, a vendor-neutral name is not automatically portable. A precise subgroup mapping or special memory behavior still restricts the set of legal implementations.

---

## 5. Canonical examples and their exact meaning

### 5.1 Example conventions

All Simple examples below are proposed, not executed.

For the complete GEMM examples:

- `Matrix<T>` denotes a proposed facade over the canonical typed buffer/view owner, not a second allocation subsystem.
- `a` is an M-by-K FP16 input matrix.
- `b` is a K-by-N FP16 input matrix.
- `c` is an M-by-N FP32 output matrix.
- Inputs are read-only; `c` requires exclusive write access for the submitted operation.
- The shown `mut` intent must be backed by actual frontend/kernel validation before safe code is admitted; a parsed annotation is not enforcement.
- The kernel body does not allocate host objects or perform host I/O.
- Types and ordinary module imports can be made concise using the existing library mechanisms; no implicit vendor import is allowed.

### 5.2 Level 0: matrix expression

```simple
val c = (a @ b).relu()
```

Here `a` and `b` are explicitly rank-2 matrix values. This proposal does not redefine the complete existing `@` operator.

This is an application-level matops expression. Allocation, placement, and dispatch follow the ordinary matrix/runtime contract. A compiler may recognize a fused operation, but one line is **not a promise of one kernel, zero allocation, or automatic GPU execution**.

An explicit-output matops API should also exist for allocation-sensitive applications. It should lower to the same operation identity, not a separate implementation.

### 5.3 Level 1: concise semantic tile kernel

```simple
@simd
fn gemm_relu(a: Matrix<f16>, b: Matrix<f16>, c: mut Matrix<f32>):
    for t in gpu.tiles(c):
        val acc = gpu.gemm(a, b, output: t)
        t.store(acc.relu())
```

This is the preferred entry point for a conventional fused GEMM.

For the initial FP16-input operation, the declared default accumulator type is FP32. An explicit dtype refinement uses an ordinary typed enum value, such as `accumulate: gpu.DType.F32`; a new type-as-expression grammar is not required.

The developer supplies the calculation. The implementation chooses an admitted tile shape, memory plan, and schedule. A legal provider may use a library operator, generate a tile kernel, or use a direct-global strategy.

The source remains unchanged when a build profile selects a different compatible provider.

### 5.4 Level 2: the same calculation with explicit tiles

```simple
@simd
fn gemm_relu(a: Matrix<f16>, b: Matrix<f16>, c: mut Matrix<f32>):
    for t in gpu.tiles(c, shape: (128, 128)):
        var acc = gpu.fragment<f32>(t.shape, fill: 0)
        for k in gpu.pipeline(0..a.cols, step: 32, stages: 3):
            val x = gpu.load(
                a.tile(t.row, k, 128, 32),
                memory: gpu.shared,
                pad: 0
            )
            val y = gpu.load(
                b.tile(k, t.col, 32, 128),
                memory: gpu.shared,
                pad: 0
            )
            acc = acc.mma(x, y)
        t.store(acc.relu())
```

The example deliberately exposes shared staging. It is an expert algorithm choice, **not the universal default**.

Ordinary `gpu.load` and `acc.mma` have ready-result semantics. A compiler may implement overlap behind them when its dependency analysis preserves those semantics.

Once general arrow-update parity is implemented, the accumulation line may be written:

```simple
acc->mma(x, y)
```

This remains functional update of the binding, logically `acc = acc.mma(x, y)` with single evaluation. It is not pointer syntax, an atomic operation, or an implicit asynchronous wait. [R11]

### 5.5 Precise execution semantics

1. `gpu.tiles(c)` is a compiler-recognized cooperative iteration domain. It is **not** a scalar loop independently executed in full by every device lane.
2. Each logical output tile has one responsible cooperative group, unless an explicitly admitted algorithm introduces a defined reduction of partial outputs.
3. `t.row` and `t.col` are **element offsets**, not tile ordinals.
4. `t.shape` is the nominal tile shape, including a partial edge tile; `t.valid_shape` describes the in-range extent.
5. `0..a.cols` is a half-open range. With `step: 32`, `k` takes values 0, 32, 64, and so on.
6. `a.tile(...)` and `b.tile(...)` construct bounded view descriptors. They do not form illegal out-of-allocation pointers for masked elements.
7. `pad: 0` defines the values of invalid input positions for this load. Zero is correct for GEMM but is not the default neutral element for every operation.
8. `t.store` only writes valid output coordinates; it must not silently write a padded allocation beyond `c`.
9. `acc` has FP32 elements. Storing to the shown FP32 output performs no hidden FP16 narrowing.
10. The output must not overlap either input unless a separately specified alias-safe implementation is admitted.
11. With K=0, the result is the initialized accumulator followed by the epilogue. With M=0 or N=0, submission is a legal no-op.
12. Exact tile and pipeline settings constrain the plan, but do not promise particular physical overlap or performance.

The easy and explicit forms implement the same mathematical contract. They need not produce bit-identical results when the selected numerical contract permits different accumulation orders.

### 5.6 Explicit output conversion

A different function writing FP16 must say so and define conversion behavior, for example:

```simple
t.store(acc.relu().cast<f16>(rounding: gpu.nearest_even))
```

The final cast API must also specify overflow and non-finite handling through its canonical numeric contract. Do not insert an undocumented narrowing cast just because a backend prefers FP16 output.

### 5.7 Fusion is visible, not unrestricted

The `relu` between accumulation and store is a legal fusion candidate because it is a supported elementwise operation over the fragment.

A host callback, hidden allocation, unknown function effect, or unsupported data-dependent side effect is not silently fused. The compiler either:

- Proves and performs the supported transformation.
- Uses an explicitly permitted multi-operation plan.
- Rejects a required single-kernel constraint with a clear diagnostic.

---

## 6. Small public API and typed object model

### 6.1 Minimum useful operation set

The first useful surface consists of:

| Operation | Purpose |
|---|---|
| `gpu.tiles` | Form a cooperative iteration domain over output regions. |
| `view.tile` | Form a bounded logical subview. |
| `gpu.load` | Obtain ready tile data using an inferred or constrained placement. |
| `gpu.fragment<T>` | Create a logical local accumulator/value fragment. |
| `gpu.gemm` / `fragment.mma` | Express matrix multiplication or multiply-accumulate. |
| `gpu.pipeline` | Express a bounded staged loop with dependency-aware lowering. |
| `tile.store` | Write valid output coordinates under ownership rules. |
| Fragment arithmetic/reductions | Apply typed operations using existing numeric semantics. |

Layout, distribution, and explicit async helpers extend these operations. They do not replace them with a different syntax.

### 6.2 Object and resource categories

These are conceptual type roles. Reuse canonical existing tensor, ownership, and effect types when possible; do not create duplicate public containers.

| Role | Required information | Lifetime/ownership |
|---|---|---|
| Matrix/tensor view | Element type, rank, shape, strides, allocation identity, access mode. | Borrow/lease of an existing allocation. |
| Tile view | Parent allocation, element origin, nominal extent, validity mask. | Cannot outlive its parent view or allocation lease. |
| Fragment | Element type, logical extent, value/accumulator role. | Local logical value; no implicit host allocation. |
| Storage layout | Coordinate-to-offset map, alignment and address-space constraints. | Usually compile-time descriptor; dynamic strides remain explicit inputs. |
| Distribution | Logical-worker-to-element ownership map. | Bound to a cooperative scope. |
| Operation partition | Compatible per-operation operand subdivisions. | Validated against the selected legal operation. |
| Pending operation | Resource identity, completion obligations, scope, generation. | Non-copyable; must be consumed or explicitly drained. |
| Pipeline slot | Pipeline identity, slot index, generation, resource state. | Cannot be overwritten while copies or consumers still use it. |

An FP32 fragment is a **logical** value. It is not a promise that all elements occupy physical registers simultaneously. A provider may legally map it to accumulator storage or spill; strict storage requirements and resource reports make that distinction visible.

### 6.3 Types should express facts, not backend names

Application types should not become `CudaTile`, `CutlassFragment`, or `TileLangTensor`.

Prefer semantic facts such as element type, extent, access mode, ready/pending state, storage scope, and cooperative ownership. A backend's internal representation remains private.

Do not encode every shape, stride, and schedule into gigantic user-visible generic parameter lists. Infer most descriptors; show them through LSP and compiler reports.

### 6.4 Explicit allocation remains distinct from loading

`gpu.load(view, memory: gpu.shared)` is a convenient local staging operation. Expert code can additionally use a scoped shared allocation and copy into it when it needs:

- A particular reuse lifetime.
- Multiple producers.
- A transform performed in shared storage.
- Multiple consumer operations.
- A manually managed rotating buffer.

Those operations must reuse the same shared-memory resource and verifier model, not a second “raw” memory system.

---

## 7. Detailed control without a second language

### 7.1 Keep four maps separate

CuTe's layout algebra demonstrates that detailed layout control is more than row-major versus column-major; composition and partitioning are fundamental tools. The proposed Simple design retains that power while separating responsibilities. [E05]

| Map | Question answered | Typical validation |
|---|---|---|
| Logical indexing | Which mathematical tensor element is this? | Shape and axis compatibility. |
| Storage mapping | Where is that element stored? | Bounds, strides, alignment, injectivity where required. |
| Worker distribution | Which logical worker owns or accesses it? | Coverage, duplicate writers, communication requirements. |
| Operation partition | Which operand pieces participate in one operation? | Matrix/copy primitive shape and participation legality. |

A transpose view changes indexing/storage interpretation; a redistribution can require instructions and synchronization. They must not be confused.

### 7.2 Local layout refinement

Illustrative descriptor construction:

```simple
val storage = gpu.layout((128, 32), strides: (32, 1))
val owners = gpu.distribution(workers: (8, 16), values: (16, 2))
val x = gpu.load(a_view,
    memory: gpu.shared,
    layout: storage,
    distribute: owners,
    pad: 0)
```

For this example, the proposed rectangular distribution maps worker coordinates `(w0, w1)` and local value coordinates `(v0, v1)` to:

```text
row = w0 * 16 + v0
col = w1 * 2 + v1
```

Thus 128 logical workers cover a 128-by-32 tile exactly once. This is a definition of the proposed helper, not an assumption about a hardware warp width.

Here `layout` describes the newly staged destination storage; it does not replace the parent view's global strides. On `gpu.load`, `distribute` assigns cooperative transfer work. It does not grant permanent exclusive ownership of shared elements. The ready/wait contract establishes the specified shared visibility; a later compute partition may differ and must be validated, with redistribution inserted only when permitted.

The surrounding cooperative domain must admit those 128 workers. If not, compilation fails or a separately permitted semantic emulation is chosen; the map is not silently changed.

Additional ordinary descriptor methods can support `compose`, `split`, `transpose`, `tile`, and validated swizzles. Initial implementation accepts a bounded static affine subset before general layout algebra.

### 7.3 Control matrix

| Detail | Easy default | Expert refinement | Where it belongs |
|---|---|---|---|
| Output tile shape | Inferred. | Exact `shape`. | Source or required build schedule. |
| K tile width | Inferred. | Exact pipeline `step`. | Source or build schedule. |
| Pipeline slots | Inferred. | Exact `stages`. | Source or build schedule. |
| Memory placement | Automatic. | Local/shared scope or an admitted specialized resource. | Semantic source constraint; optional preference may be external. |
| Strides/layout | Taken from views or inferred local storage. | Explicit layout/transform. | Source descriptors. |
| Work distribution | Inferred. | Logical worker distribution/partition. | Source descriptors or generated schedule. |
| Copy vector width | Legal inferred width. | Exact or preferred width. | Capability-checked schedule. |
| Producer/consumer roles | Inferred common pipeline. | Typed role/slot resources. | Advanced source helpers. |
| MMA instruction partition | Chosen by provider. | Generic operation partition requirement. | Expert source descriptor if semantically needed; exact ISA choice external. |
| Accumulation/product precision | Defined numeric contract. | Explicit stricter or different permitted contract. | Function/module semantics. |
| Tail handling | Derived for high-level operations. | Explicit pad/mask policy. | Source semantics. |
| Cache behavior | Provider default. | Optional preference. | Schedule/profile; no correctness dependence. |
| Register/resource ceiling | Measured/inferred. | Deployment requirement or tuning preference. | Build configuration and admission. |
| Backend/compiler/toolchain | Selected outside source. | Pinned profile/provider route. | SDN/build only. |
| GPU architecture | Selected outside source. | Required target/capability set. | SDN/build only. |
| Raw instruction text | Not available in portable DSL. | Private trusted provider implementation. | Backend implementation, not application kernel. |

An exact source `stages: N` requires `N >= 1` and defines N logical rotating slots for each staged operand bundle. Loop-carried accumulators are not implicitly copied into N slots. This constrains the logical schedule; it does not guarantee simultaneous hardware execution, a particular allocation size, or a specific instruction. Any physical storage reuse must preserve slot generations, lifetimes, and additional physical-storage constraints.

### 7.4 Ready operations versus explicit asynchronous operations

A ready operation has a simple source-level contract:

```simple
val x = gpu.load(view, pad: 0)
acc = acc.mma(x, y)
```

An expert may expose pending work:

```simple
val pending = gpu.load_async(view, memory: gpu.shared, pad: 0)
val ready = pending.wait()
acc = acc.mma(ready, other)
```

The immediate wait is a correctness example, **not an overlap or speedup demonstration**.

The `wait` contract identifies the participant scope and visibility it establishes. A thread-local completion event does not automatically publish data to every worker. All required group participation must be proven.

This separation is motivated by real API differences: TileLang distinguishes ordinary copies from explicit asynchronous copies, while CuTe's MMA completion behavior depends on the selected operation. Simple must define its own stable ready/pending semantics rather than inherit an ambiguous backend behavior. [E03][E06]

### 7.5 Expert pipeline lifecycle

The advanced API must implement this state transition contract before it is exposed as safe:

| Transition | Required fact |
|---|---|
| Acquire empty slot | No earlier generation owns outstanding consumers. |
| Issue producer work | Destination write ownership and source lifetime are retained. |
| Commit producer obligations | Issued work and required participant scope are recorded. |
| Wait for readable state | Completion and appropriate visibility are established. |
| Consume operands | Read leases remain live through every consumer. |
| Complete asynchronous consumers | No MMA/copy operation still reads the slot. |
| Release slot | The next generation may safely reuse storage. |

Slot identity is the tuple `(pipeline, slot, generation)`. Application code does not manually invent integer barrier IDs.

Completing a copy does **not** authorize overwriting the same storage while an asynchronous matrix operation still reads it.

Start with automatic `gpu.pipeline`. Add local explicit async next. Add independent producer/consumer role scheduling only after the state verifier and drain/exit rules exist. Do not prematurely freeze a new `producer:` / `consumer:` grammar.

### 7.6 Exact detail has a portability cost

Some requirements will deliberately narrow available providers. This is acceptable when visible.

For example, exact workgroup ownership can be portable in meaning but expensive on a CPU; a special accelerator memory space may have no legal implementation on another GPU. A compiler should report that boundary, not pretend the same spelling ensures the same machine behavior.

---

## 8. Numerics, bounds, ownership, and synchronization

### 8.1 Numerical contract

Each operation carries, explicitly or by canonical defaults:

- Input representation and allowed conversion.
- Product precision.
- Accumulator precision.
- Output representation and conversion.
- Allowed reassociation and contraction.
- Rounding, overflow, subnormal, NaN, and infinity behavior.
- Reproducibility scope.
- Reduction ordering requirements.

**FP32 accumulation alone does not establish numerical equivalence.**

Proposed policies:

| Policy | Meaning |
|---|---|
| `standard` | Declared input/product accuracy and accumulator/output types are preserved; only the operation's documented reassociation/contraction permissions apply. No silent reduced-precision product mode. |
| `strict` | A specified operation order, rounding/contraction rule, and non-finite behavior are required. Providers unable to meet them reject or use explicitly admitted emulation. |
| `approximate` | An explicitly chosen accuracy contract permits particular approximations; the choice enters semantic identity and validation. |

“Strict” must be a concrete specification, not a marketing flag. Its exact scalar reference, treatment of NaN payloads, subnormals, and signed zero must be published and tested before claiming cross-target bitwise reproducibility.

For initial GEMM, qualify FP16 inputs with FP32 accumulation/output first. Add FP32 input, BF16, FP8, block-scaled formats, and integer saturation as separate tested semantic combinations.

The build may impose stricter requirements. It may not silently weaken an explicit source contract to enable a faster primitive.

### 8.2 Bounds and shape policy

Cheap static checks and once-per-submission guards establish:

- Rank compatibility and `a.cols == b.rows`.
- Output extents.
- Valid nonnegative dimensions and supported stride signs.
- Byte-offset and extent multiplication without overflow.
- Required alignment or an admitted unaligned path.
- Legal memory address spaces and allocation boundaries.
- Non-overlapping output ownership.

Initially, reject unsupported negative-stride/broadcast-write layouts clearly rather than silently materializing a different tensor.

For a generic load, either prove full in-bounds access or provide an explicit invalid-element policy. For max reduction, negative infinity may be appropriate; for softmax, an invalid lane must not become a valid zero logit.

Keep validity masks available independently of padding values. A reduction must define whether padded values participate or invalid coordinates are excluded. Softmax and other reductions must specify all-masked/empty-domain behavior before admission; do not permit an accidental `0 / 0` result. Zero is not universally numerically neutral: `0 * infinity` is NaN, and extra operations may change signed-zero or NaN behavior. Under a strict contract, prove dummy tail arithmetic preserves the specified result or predicate those terms out. Activation contracts also define non-finite behavior, including whether ReLU propagates NaN.

A predicate applied after forming an invalid pointer is insufficient. Lower masked access through safe indexed address construction.

### 8.3 Ownership and effects

Kernel validation must establish:

- Inputs cannot be mutated through a supposedly read-only view.
- Output writers are unique or use an explicitly defined reduction/atomic operation.
- Pending operations retain the resources they use.
- Fragment and slot reuse does not violate live dependencies.
- Scope exit cannot discard live asynchronous obligations.
- Unknown aliasing or effects are not treated as safe by default.

Use the existing ownership, initialization, typestate, and effect-summary authorities. Add tile-specific transfer rules there; do not build another general borrow checker.

### 8.4 Host async and device async are different

Host submission can return the existing SOSIX/runtime completion object. Device pending tokens represent work **inside** a compiled kernel.

A device pending token is not a host Future, and `pending.wait()` inside a kernel is not coroutine suspension. Host file I/O, network calls, GC, arbitrary allocation, virtual dispatch, ordinary async, and unsupported recursion remain outside the kernel subset. [R05]

### 8.5 Mandatory versus expensive verification

| Always required | Optional or budgeted supplementary analysis |
|---|---|
| Types, shapes, initialization, address-space legality. | Whole-program symbolic proofs. |
| Defined bounds/tail policy. | Broad race/interleaving exploration. |
| Local resource ownership and pending-state validation. | Expensive alias refinement across large call graphs. |
| Collective uniformity for the supported subset. | SMT-based equivalence/termination exploration. |
| Provider capability and resource-limit checks. | Exhaustive schedule search and autotuning. |
| Versioned interface/ABI admission. | Instrumented device tracing and profiling. |

When a required safety property cannot be established within the normal budget, restrict the safe subset, use valid cached evidence, or require an explicit trusted boundary. Do not silently move required soundness into optional lint.

Heavy analysis reports `pass`, `fail`, `incomplete`, `timed_out`, `unsupported`, or `not_applicable`. A timed-out mandatory proof is not a pass.

---

## 9. Grammar and frontend design

### 9.1 No new tile grammar productions

Use existing constructs:

```simple
val x = gpu.load(view, memory: gpu.shared, pad: 0)
for k in gpu.pipeline(0..limit, step: 32, stages: 3):
    acc = acc.mma(x, y)
```

These are regular qualified calls and a regular `for` statement. Named arguments use `:`; defaults in function declarations retain their existing `=` syntax.

Keep optional-parenthesis and comma policies consistent with the existing language. Documentation should use parentheses and commas where nested tile arguments would otherwise become hard to read.

### 9.2 Recognized semantic forms, not a replacement parser

The following is a **recognizer outline**, not a new full language grammar:

```ebnf
tile_domain = qualified_call("gpu.tiles", existing_arguments)
pipeline_domain = qualified_call("gpu.pipeline", existing_arguments)
tile_operation = call_expression_resolved_to_registered_tile_symbol
tile_loop = existing_for_statement_over(tile_domain | pipeline_domain)
```

Recognition happens after ordinary symbol resolution. A user-defined function merely named `gpu.load` must not accidentally become an intrinsic.

Bind operation identities through the existing compiler/intrinsic registry and imported library declarations. Rename aliases remain the same operation when resolution proves identity.

### 9.3 Compile-time descriptors versus runtime values

Usually static:

- Tile extents.
- Pipeline slot count.
- Local storage layout.
- Worker partition descriptors.
- Operation partition requirements.

Usually dynamic:

- M, N, K.
- Device buffer identity.
- Some global strides.
- Scalar coefficients.

Tile extents, pipeline step, and worker extents must be positive; stage count must be at least one. Reject zero/negative descriptor values before scheduling. Zero **problem** dimensions remain valid as specified in Section 5.5.

Compile-time dtype options use existing enum/member expressions such as `gpu.DType.F32`. Element types in `Matrix<f16>` and `gpu.fragment<f32>` use the existing generic/type grammar; frontend parity for qualified generic calls is an explicit TL0 gate. Bare type-as-value syntax is not a prerequisite for this DSL.

Allow bounded specialization of dynamic shapes; do not unroll every dynamic problem size into a distinct unbounded family of kernels.

Do not expose arbitrary compile-time execution merely to express a layout. Constant folding and layout normalization need budgets and deterministic failure diagnostics.

### 9.4 Parser complexity and GPU parsing

Reusing the grammar avoids an additional tile parser or backend-specific parsing rules. It does **not** prove that the whole language is LL(1), or that GPU parsing becomes trivial.

Acceptance work must cover:

- Existing generic-call versus comparison lookahead.
- Named arguments in nested calls.
- Range syntax.
- Annotation placement.
- Optional parentheses.
- Arrow-update parity independently.
- Parser/interpreter/self-host agreement.
- Identical token/AST output under existing scalar, SIMD, or GPU-assisted parsing routes where those routes are qualified.

Type inference, layout normalization, and scheduling occur after parsing. They must not be mixed into a GPU lexer or used to justify new context-sensitive syntax.

---

## 10. SDN configuration and backend selection

### 10.1 Selection belongs outside source

Forbidden in portable application/kernel code:

- `@backend("cutlass")` or `@backend("tilelang")`.
- Imports of concrete vendor implementation modules.
- `if cuda` / `if metal` / ISA dispatch ladders.
- Vendor source strings injected into a kernel.
- Hidden use of the build host to select an output target.

Allowed in source:

- Mathematical operations.
- Generic memory/collective requirements.
- Precise numerical semantics.
- Optional tile/layout/schedule refinements.

A source-level capability contract says what is needed, not which brand must implement it.

### 10.2 Proposed extension of the existing configuration

The following is a **new schema proposal inside the existing configuration authority**. It will not work with the current limited `var_config_selections` reader until the planned parser/schema migration is implemented.

```sdn
var:
    profile: gpu_dev
    profiles:
        gpu_dev:
            platform: auto
            hw: auto
            processing: tiles_dev
        cpu_reference:
            platform: auto
            hw: auto
            processing: tiles_reference

processing:
    schema: 1
    profiles:
        tiles_dev:
            producer: tilelang
            device_api: cuda
            target_profile: local_gpu
            toolchain_lock: tile_tools
            artifact_mode: aot
            fallback: reject
            require_native_execution: true
            schedules: common_tiles
            bindings:
                math.gemm_relu:
                    schedule: common_tiles

        tiles_reference:
            producer: simple_reference
            device_api: cpu
            artifact_mode: aot
            fallback: reject
            require_native_execution: false
            schedules: reference_tiles

    schedules:
        common_tiles:
            defaults:
                tile: [128, 128, 32]
                stages: 3
                memory: auto
            tuning:
                enabled: false
                candidate_limit: 32

        reference_tiles:
            defaults:
                stages: 1

```

The `local_gpu` name resolves to a declared output-target profile through existing target/environment machinery; it is not an independently probing device manager. Cross-compilation must not infer the output target from a local GPU. The runtime prepared session separately checks the real execution device. `tile_tools` references a versioned build dependency lock, not a request to install whatever versions are newest.

Per-function bindings belong to the active processing profile. In this example the GPU profile binds `math.gemm_relu` to `common_tiles`; the reference profile uses `reference_tiles`. There is no global function binding that silently overrides every profile. A schedule's defaults still cannot replace explicit source constraints.

A deployment profile may select `cutlass_operator` or `cute` instead of `tilelang`. If a selected compiler route itself uses another producer, record that chain in the artifact provenance and cache identity.

### 10.3 Bootstrap-safe migration

1. Keep the current legacy selector reader working for existing files.
2. Define and test the new schema before introducing nested options into production configuration.
3. Use the canonical SDN parser in the configuration/build stage when available.
4. For bootstrap, consume a generated normalized selection record or an explicitly supported conservative subset.
5. Make schema version and supported fields explicit.
6. Reject unknown required options; never quietly ignore `stages`, numerical rules, or backend requirements.
7. Keep one normalized selection and one precedence policy. The bootstrap path must not become another scheduler.

Shared authority does not mean one universal mutable resolver: `var_resolution.spl` continues resolving source overlays; the build configuration/planner normalizes compiler and schedule policy; runtime admission binds actual device sessions. They share registered identities and compatibility rules. The module resolver must not become a GPU scheduler because configuration resides in the same SDN file.

The existing configuration documents precedence of CLI selection over environment variables, project profile, manifest defaults, and qualified detection/default behavior. Preserve that policy for **selection inputs**, while applying the semantic constraint rules below. [R07]

### 10.4 Constraint combination is not ordinary override precedence

Resolve settings in two stages.

**Stage A — select the profile/provider candidates:** existing CLI/environment/configuration policy.

**Stage B — validate the combined contract:**

1. Semantic function contract.
2. Explicit source constraints.
3. Required deployment/build constraints.
4. Optional preferences.
5. Inferred defaults.

Items 1–3 are intersected. If they conflict, report an error. A later setting does not simply overwrite an earlier hard requirement.

Example: source `stages: 3` plus a required build schedule of two stages is an error. A build **default** of two stages has no effect on an already specified three-stage source loop.

### 10.5 Preferences and requirements must be distinct

A profile may prefer a tile size or impose a hard resource ceiling. These cannot use ambiguous “best effort” semantics.

The normalized plan records for each choice:

- Value.
- Whether it is semantic, required, preferred, or inferred.
- Source span or configuration key that introduced it.
- Provider acceptance or rejection reason.
- Actual generated choice when a preference was declined.

The LSP and build report show this provenance.

---

## 11. Compiler and ProcessingIR architecture

### 11.1 Reuse existing owners

The intended dataflow is:

```mermaid
flowchart TD
    A["Simple source and typed contracts"] --> B["Shared semantic HIR"]
    B --> C["Tile-capable ProcessingIR"]
    D["Existing SDN and target binding"] --> E["Target-scoped legality and schedule"]
    C --> E
    E --> F["CUTLASS operator adapter"]
    E --> G["TileLang or CuTe adapter"]
    E --> H["Native or reference lowering"]
    F --> I["Versioned admitted artifact"]
    G --> I
    H --> I
    I --> J["Existing SOSIX and device provider"]
```

This diagram is a responsibility map, not a proposal to create ten new services.

Keep compiler numerical planning separate from SOSIX service completion. Keep CPU fixed/scalable SIMD distinct from GPU SIMT while sharing valid semantic transformations. [R06]

### 11.2 Evolve the minimal ProcessingIR deliberately

The current flat fill descriptor should not become a giant record with hundreds of optional tile fields.

Add a versioned operation/region representation under the same owner, with:

- Stable operation identities.
- Typed value and allocation/view references.
- Shape/stride descriptors.
- Region/loop structure.
- Validity masks.
- Numerical contracts.
- Read/write and collective effects.
- Dependency tokens.
- Optional schedule constraints attached by stable node identity.

Retain an adapter from the legacy fill/rect descriptors. Preserve their validation and independent oracle tests.

Do not infer a new deployed version number from the example names here. Negotiate actual schema and ABI versions through the repository's existing versioning policy.

### 11.3 Minimum operation families

| Family | Representative semantic operations |
|---|---|
| Views | Tensor view, bounded tile view, reshape/transpose where legal. |
| Values | Fragment creation/fill, cast, arithmetic, elementwise activation. |
| Memory | Ready load/store, scoped allocation, copy, explicit async issue/completion. |
| Compute | MMA, reduction, broadcast, select, supported scan/atomic variants later. |
| Control | Cooperative tile domain, bounded loop, pipeline region. |
| Synchronization | Scope-aware publication, barrier, wait, slot acquire/release. |
| Effects | Allocation access, pending resource leases, collective participation. |

Do not encode these solely as free-form strings. Backend lowering must consume typed identities and validated operands.

### 11.4 Two scheduling views

Maintain:

1. **Logical plan:** dependency graph, slots, cooperative scopes, numerical permissions, and hard source requirements.
2. **Concrete lowering plan:** actual group sizes, primitive selection, storage placement, instruction schedules, resource estimates, and provider provenance.

The concrete plan belongs to a target-scoped immutable record. Different target tasks must not mutate the shared semantic plan.

Logical edges attach to stable IR operations and values, not to fragile source line numbers. Inserting a scalar alias must not retarget a manually specified dependency.

### 11.5 Mandatory passes

1. Resolve imported operation identities.
2. Type/shape/effect checking.
3. Normalize views and masks.
4. Validate ownership, collective uniformity, and pending states.
5. Recognize supported high-level operation/fusion patterns.
6. Form the logical dependency/resource plan.
7. Intersect requirements with admitted target capabilities.
8. Resolve/infer the concrete schedule.
9. Revalidate schedule lifetimes and resource budgets.
10. Emit through an admitted adapter.
11. Validate artifact structure, ABI, and provenance.
12. Record compile evidence separately from execution evidence.

A failed optional optimization leaves a valid less-optimized plan only if the contract permits it. A failed correctness pass never becomes an optimization warning.

### 11.6 HIR and concurrent target compilation

Reuse `TargetHIR` and existing overlay/cache owners. Finish their live wiring rather than adding a new tile-only HIR wrapper.

Required invariants:

- Semantic snapshot content is unchanged after lowering for target A or B.
- Target-specific symbol creation is owned by a task/overlay.
- Stable operation IDs do not depend on a chosen vendor layout.
- Concurrent tasks never share mutable layout or schedule caches.
- Immutable descriptors may be shared by content identity.
- Failed/cancelled lowering cannot publish a partial artifact as valid.

Source status in Section 2 matters: these are migration acceptance conditions, not assumptions that the current compiler already guarantees them.

---

## 12. Backend adapter designs

### 12.1 Define different adapter responsibilities

A “backend” can mean either a compiler producer or a device execution API. Record them separately.

Examples:

- Producer: TileLang; device API: CUDA.
- Producer: CuTe; device API: CUDA.
- Producer: CUTLASS operator instantiation; device API: CUDA.
- Producer: native Simple lowering; device API: Vulkan.
- Producer: reference lowering; execution environment: CPU.

A TileLang producer using CuTe is a compiler chain, not two independent device submissions.

### 12.2 CUTLASS operator adapter

Best initial use: recognized GEMM and supported epilogues.

Algorithm:

1. Match a semantic operation, shapes/layouts, dtype combination, and permitted epilogue.
2. Verify the exact numerical and aliasing contracts.
3. Select or generate an admitted CUTLASS instantiation.
4. Record required workspace, alignment, architecture, and runtime dependencies.
5. Generate a private stable-ABI wrapper and artifact manifest.
6. Execute through the existing provider/stream ownership model.

It must not accept arbitrary tile control flow just because a GEMM appears somewhere in the function.

If the epilogue is unsupported, reject a required fused plan or choose an explicitly permitted alternative. Never silently drop an activation or change output precision.

### 12.3 TileLang adapter

Translate validated tile IR, not arbitrary Simple source text.

Initial mapping includes bounded views, local fragments, supported copies, MMA, reductions, and regular pipelines. Emit generated TileLang modules using controlled compiler-owned templates or structured construction.

Requirements:

- No application-supplied Python snippets.
- Pin producer/TVM/toolchain versions.
- Preserve explicit masks, placement, numerics, and dependency obligations.
- Maintain source-map links from generated operations to Simple spans.
- Validate each target route separately.
- Treat compile-only export and execution integration as different capabilities.
- Keep Python/TVM construction out of a warm production launch path.

TileLang documents inferred common pipelines as well as manual stage/order annotation. The adapter should translate from stable dependency identities rather than expose statement-number arrays as Simple's primary authoring model. [E07]

### 12.4 Direct CuTe adapter

Use when validated expert operations require control not yet supported by the TileLang route.

Lower logical layouts, distributions, and operation partitions into CuTe objects; translate synchronization into the precise protocol of the chosen atom/pipeline.

Do not expose CuTe's internal tensors or compiler-generated ABI as Simple's stable public interface.

CuTe documents AOT export as paired generated headers and objects, with runtime integration requirements. Keep the generated pair together, wrap it, and inventory dependencies. AOT does not imply a dependency-free binary or universal operating-system support. [E08]

### 12.5 Native/reference adapters

The CPU reference path is the first correctness implementation. It can emulate a supported cooperative algorithm to test semantics without claiming native GPU execution.

Retain existing direct GPU emitters as separate provider lanes. A new TileLang route must not replace already qualified Vulkan or other paths merely for uniform branding.

An implementation may lower ready operations to serial instructions while preserving semantics. It cannot claim required hardware acceleration, exact physical overlap, or native-special-memory support from that emulation.

### 12.6 Capability negotiation

Capabilities must distinguish at least:

- Operation and dtype combinations.
- Ready versus explicit asynchronous operations.
- Storage/address spaces.
- Collective scopes.
- Layout/distribution subsets.
- Dynamic-shape support.
- Numerical/reproducibility policies.
- Resource limits.
- Export mode and runtime ABI.
- Native implementation versus approved emulation.
- Compile evidence versus executed-on-device evidence.

Missing capability means rejection or a documented pre-submission alternative. It is not an empty kernel or a placeholder success.

### 12.7 Why automatic placement matters

The default source should not force every target through global-to-shared staging. TileLang's Metal documentation describes a direct-global cooperative-tensor path and notes that unnecessary staging can add work. [E09]

Therefore:

- `gpu.gemm` leaves placement open.
- Explicit shared resources keep their semantic scope/lifetime requirements.
- Optimizers may remove an allocation only when all its observable semantics are preserved, not merely because another backend prefers a different style.
- Performance-sensitive profiles can require or prefer a concrete realization separately from the abstract semantics.

---

## 13. Runtime, ABI, deployment, and provider lifetime

### 13.1 One resource lifecycle

The host path should use the existing operation model:

1. At build time, admit the compiler producer and bind an explicit output-target profile; no local device execution is implied or required.
2. At runtime prepared-session time, admit the executable artifact and ABI against the actual device, API, driver, resources, and policy.
3. Acquire input/output/workspace leases.
4. Submit through the admitted device provider.
5. Record completion and device-origin evidence.
6. Release resources only after the appropriate completion.
7. Retire provider generations after outstanding work is drained.

No per-tile filesystem access, provider discovery, Python startup, or library loading is allowed in the device or warm inner launch loop.

Generic provider-generation V1 and environment-generation V2 retain their distinct existing authority roles. Use the established integration seam to bind their identities, pins, and retirement; do not replace either state machine or assume build-time admission authorizes runtime execution.

### 13.2 Stable Simple-side ABI

Extend the existing GPU/provider ABI authority instead of exporting compiler-specific tensor objects.

The boundary must carry or validate:

- ABI/schema version.
- Artifact and entry-point identity.
- Buffer handles/views with allocation identity and device association.
- Shape, strides, offsets, scalar parameters.
- Access modes and required alignment.
- Workspace requirement and ownership.
- Prepared queue/session reference.
- Completion and error contract.
- Provider generation pin.
- Numerical and capability contract digests.

Use registered types and codecs. Do not assume a raw host pointer is usable by every device API.

SFFI validation must catch missing entry points, type/layout mismatches, unavailable dependencies, and wrong ABI versions before kernel submission.

### 13.3 AOT first; JIT optional

Initial production target:

- Build-generated artifacts.
- Pinned compiler/toolchain inputs.
- Cached output.
- No mandatory Python interpreter in the warm launch path.

JIT may be added through the build/cache service when authorized, with bounded specialization and clear cold-start cost. It must not unexpectedly download dependencies or execute arbitrary configuration text.

Offline builds need a locked dependency bundle or mirrored artifacts. Missing tools should disable the selected optional lane or produce a precise build error, not break an unrelated host-only compiler bootstrap.

### 13.4 Static and dynamic linking

Both should consume the same provider contract:

- Static linking for constrained/offline deployment.
- Dynamic compiler/provider modules for development and optional targets.

Dynamic unload must be prevented while pending GPU work retains artifact code, launch metadata, buffers, or callback state. Generation retirement is an existing ownership problem; do not solve it with a new unrelated reference counter.

### 13.5 Failure and fallback

Pre-submission failure can choose another **already admitted** implementation if policy permits.

Post-submission failure must not automatically replay the operation on CPU unless idempotence, completion status, and output ownership establish that replay is safe. A device may have partially written output.

Return actionable errors for resource exhaustion, invalid configuration, unsupported features, failed compilation, admission failure, device loss, and unknown completion. Keep unknown completion distinct from successful completion.

---

## 14. Compiler cost, caching, and bootstrap isolation

### 14.1 Costs should be paid at the appropriate stage

| Work | Preferred cost placement |
|---|---|
| Parse ordinary calls/loops | Existing parse pass; no second parser. |
| Resolve tile symbols and local types | Normal checking. |
| Static shapes/masks and local resource validation | Normal checking, cached by semantic input. |
| Complex layout proofs | Bounded solver; reject unsupported safe patterns or use exact-version evidence. |
| Global schedule search | Explicit tuning/diagnostic job. |
| Backend tool invocation | Build task, usually out of process. |
| Compiler producer and explicit output-target admission | Build boundary; no local target device is required. |
| Real device discovery and executable-artifact admission | Runtime prepared-session boundary. |
| Per-launch dynamic shape guards | Once per submitted operation, not per element. |
| Runtime instrumentation | Explicit profile/debug selection; absent in the release fast path unless requested. |

A small grammar does not imply a small compiler. The implementation cost is mainly typed semantics, resource planning, lowering, and qualification.

### 14.2 Cache identities

Keep at least these layers distinct:

**Semantic key**

- Canonical source/typed IR digest.
- Imported interface and operation-schema versions.
- Numerical and shape/alias/effect contract.
- Constant specialization values.
- Compiler semantic version.

**Concrete lowering key**

- Semantic key.
- Normalized schedule constraints and selected choices.
- Target/capability profile.
- Producer chain and exact tool versions.
- Provider/ABI schema.
- Optimization policy.
- Backend-relevant layout and resource decisions.

**Execution qualification record**

- Concrete artifact identity.
- Device/driver/runtime identity.
- Test workload and correctness policy.
- Native/emulated/fallback status.
- Evidence version.

The current backend semantic-key function includes a target identity in its string. Any separation into semantic versus concrete keys must be an explicit versioned migration, not a silent reinterpretation of old cache entries. [R03]

Use existing immutable build-cache and first-requester/awaiting-consumer mechanisms. Canonical key bytes and collision verification are authoritative; a fast hash alone is not sufficient proof that two artifacts are interchangeable.

Publish artifacts atomically only after validation. A failed producer must not leave an apparently valid cache entry.

### 14.3 Avoid specialization explosion

- Normalize equivalent layouts before caching.
- Intern immutable descriptors where profitable.
- Bound candidate tile/schedule combinations.
- Use shape buckets or generic guarded kernels when valid.
- Report why a new specialization was needed.
- Separate tuning results from semantic compilation.
- Evict tuning artifacts by policy without invalidating necessary source contracts.
- Never instantiate the Cartesian product of every CPU/GPU variation during an ordinary local edit build.

### 14.4 Bootstrap and phased compiler builds

Keep the optional tile adapters outside the mandatory local-host bootstrap closure.

For the requested bootstrap direction:

- Phase 3/local-host work builds and validates the local CPU compiler without requiring GPU SDKs or Python packages.
- Optional tile compiler adapters are separate artifacts.
- Phase 4/release qualification can build the selected debug/release provider set.
- A missing optional SDK must not become a late unresolved symbol in the main compiler binary.
- Module manifests and SFFI/provider contract checks should detect missing implementation bindings before final link.

This is integration with existing bootstrap and dynamic-backend planning, not a replacement of it.

---

## 15. LSP, diagnostics, and profiling

### 15.1 Show inferred facts without forcing them into source

The LSP should expose:

- Logical tile extent and validity mask.
- Input/product/accumulator/output types.
- Storage layout versus worker distribution.
- Inferred group size and operation partition.
- Pending resource state.
- Pipeline slots and dependencies.
- Shared-memory estimate, registers/spills where known.
- Numerical permissions.
- Selected provider and target as a **view**, not source text.
- Compile/execution/performance evidence status.
- Provenance of each explicit, required, preferred, and inferred setting.

Backend information in a hover or build report does not violate the no-backend-in-source rule.

### 15.2 Useful code actions

Proposed actions:

- Expand `gpu.gemm` into a validated tile loop.
- Collapse a recognized safe pattern into the concise operation.
- Make one inferred choice explicit.
- Remove a redundant explicit constraint.
- Move a tuning preference to SDN.
- Show a tail mask or required cast.
- Explain a capability rejection.
- Navigate to the source of a schedule constraint.
- Show generated code and its Simple source map.
- Compare two provider plans without modifying the kernel.

An expansion is valid only when it preserves the selected numerical and effect contract. Do not invent a universal source-to-source equivalence rewrite.

### 15.3 Diagnostic catalog

Identifiers below are proposed stable rule IDs.

| ID | Example problem | Required response |
|---|---|---|
| TILE-SHAPE-001 | A/B/output extents do not match. | Show both dimensions and the responsible declarations. |
| TILE-TAIL-001 | A possibly partial generic load has no pad/mask policy. | Offer a context-appropriate policy; do not assume zero for every reduction. |
| TILE-NUM-001 | A selected primitive weakens product precision. | Reject or require an explicit semantic change. |
| TILE-ALIAS-001 | Output overlaps a live input without an alias-safe algorithm. | Explain the overlap; suggest separate output if appropriate. |
| TILE-PENDING-001 | Data is read before completion. | Show issue and consumer spans; suggest a scope-correct wait. |
| TILE-REUSE-001 | A pipeline slot is reused before consumers finish. | Show slot generation and retained consumer lease. |
| TILE-COLLECTIVE-001 | Divergent control skips required participants. | Identify the branch and collective scope. |
| TILE-LAYOUT-001 | Layout/worker map has illegal overlap or incompatible shape. | Show logical versus storage/ownership maps separately. |
| TILE-CONSTRAINT-001 | Source and build hard requirements conflict. | Show both origins; do not silently choose one. |
| TILE-CAP-001 | No admitted provider implements the required operation. | List failed capability checks and valid alternatives. |
| TILE-RESOURCE-001 | Shared storage or other resource ceiling is exceeded. | Report required/available amounts and tunable contributing values. |
| TILE-EVIDENCE-001 | A compile-only artifact is being reported as executed. | Reject the support claim; require device-origin evidence. |

Autofixes that alter numerical semantics, move synchronization, or change ownership require user review. They are not formatting fixes.

### 15.4 Profiling integration

Reuse existing profiling/XRay/aspect infrastructure for host-side build, dispatch, and completion events. Do not assume a CPU function instrumentation mechanism automatically observes device instructions.

Device timing and traces need provider-native timestamp/event mechanisms. Correlate them with stable source/IR operation IDs.

Record:

- Compile and cache time.
- Host dispatch time.
- Device execution time.
- Queue wait time.
- Transfer time and transferred bytes.
- Resource usage and occupancy estimates where available.
- Pipeline stalls and memory behavior where supported.

Instrumented and non-instrumented measurements must be labeled separately. Profile-guided tuning produces an external schedule record; it must not silently rewrite source semantics.

---

## 16. Performance and code-size evaluation

### 16.1 What the comparison must answer

1. Does the Simple frontend preserve the performance of the same admitted backend kernel?
2. When does a specialized/fused Simple kernel outperform a standard operator sequence?
3. What is the compile/startup cost?
4. How much code does a user actually maintain?
5. What is the artifact/binary size cost?
6. Which targets and shapes genuinely pass?

These are different questions and need separate measurements.

### 16.2 Baselines

Use matched implementations where available:

- Direct CUTLASS configured operator.
- Direct TileLang kernel.
- Direct CuTe kernel.
- The same producer route through Simple.
- Existing direct Simple/native/reference route.
- Optional cuBLAS/cuBLASLt for standard GEMM context, clearly labeled as a library baseline.

Do not compare a bare GEMM with a fused GEMM+bias+activation and report the difference as a language speedup.

### 16.3 Workload suite

| Family | Required cases |
|---|---|
| GEMM | Square, tall/skinny, wide, tiny, batched, and large throughput cases. |
| Tails | Odd M/N/K, dimensions smaller than a tile, and K not divisible by the tile step. |
| Layout | Row/column-compatible forms, supported non-contiguous strides, misalignment tests. |
| Fusion | Plain GEMM; GEMM+ReLU; GEMM+bias+activation with equal semantics. |
| Reductions | Sum/max, partial tiles, non-finite inputs, deterministic mode where claimed. |
| Memory behavior | Reuse-heavy shared staging and a placement-auto comparison. |
| Scheduling | Automatic and explicit layouts/pipelines for the same algorithm. |
| Dtypes | FP16→FP32 first; later combinations qualified separately. |
| Failure | Unsupported feature, exhausted resource, unavailable toolchain, invalid contract. |

Use both correctness-sensitive randomized data and adversarial edge cases. A zero-filled performance workload is not sufficient correctness testing.

### 16.4 Measurement procedure

Fix or report GPU/device identity, driver, producer versions, compiler flags, precision, shape, alignment, tuning budget, power/clock policy, and cache policy.

Measure warmup separately, keep unrelated work out of timed loops, and choose a stated reuse or buffer-rotation policy. NVIDIA's methodology discusses these distinctions; use a policy appropriate to the reported workload rather than silently changing it between implementations. [E10]

Report at least:

- Cold compile time.
- Warm cache preparation time.
- Host launch latency.
- Device-only latency distribution.
- End-to-end latency with transfers separately identified.
- Memory/workspace usage.
- Correctness results.
- Candidate tuning count and total tuning cost.

For ordinary GEMM, report throughput as `2*M*N*K / device_time` with the unit convention stated. Do not count unrelated epilogue work as extra GEMM FLOPs to inflate the result.

Use repeated independent batches and report medians plus dispersion/confidence intervals. Test order should avoid giving only one implementation a warm device/cache advantage.

### 16.5 Frontend overhead acceptance

When Simple emits or selects the **same kernel artifact**, device-code equivalence and device timing should be investigated before claiming a frontend overhead.

Proposed engineering target, not a measured result: no reproducible device-latency regression beyond a predeclared measurement band for identical artifacts. Host wrapper overhead must be reported separately, especially for tiny kernels.

Do not declare a universal 0% overhead or promise a fixed percentage across devices. A numerical threshold is chosen and recorded for each qualification lane before testing.

### 16.6 Source-size accounting

Report these separately:

| Metric | Includes |
|---|---|
| Application LOC | Calling the operation, with equivalent error handling. |
| Authored kernel LOC | Actual algorithm and mandatory detailed controls. |
| Schedule/config LOC | External requirements and tuning settings. |
| Integration LOC | Wrappers, launch setup, dependency/configuration glue. |
| Test LOC | Correctness and benchmark harness. |
| Generated LOC | Emitted provider code, reported but not counted as user-authored code. |
| Compiled size | Host wrapper, device artifacts, metadata, optional runtime dependency attribution. |

Use nonblank/noncomment physical LOC plus a logical statement count. Keep formatting rules consistent and list excluded scaffolding. Do not collapse many operations onto one line to claim concision.

For the examples in this document, the easy kernel's body has three logical statements: tile iteration, GEMM, and store. The expanded body has seven: tile iteration, accumulator creation, pipeline iteration, two loads, MMA update, and store. These are **design-example counts**, not a measured reduction against a matched runnable CUTLASS/TileLang implementation.

### 16.7 Benchmark evidence table to fill during implementation

| Artifact identity | Provider chain | Device | Shape/dtype | Numerical policy | Correctness | Device latency | End-to-end | Authored LOC | Status |
|---|---|---|---|---|---|---|---|---|---|
| Not yet produced | Not yet qualified | Not measured | FP16/FP32 initial lane | Defined in test manifest | Not run | Not measured | Not measured | Measure executable implementation | Planned |

No fabricated benchmark numbers should replace these entries.

---

## 17. File-by-file implementation and refactoring map

### 17.1 Existing files/owners to extend

Paths are pinned by the baseline; symbols and ownership should be rechecked when implementation starts. The table is a change plan, not a list of edits already made.

| Existing file/owner | Planned change |
|---|---|
| `src/lib/common/processing/processing_ir.spl` | Add a versioned tile-capable representation beside a compatibility adapter for fill/rect operations. |
| `src/lib/common/processing/backend_contract.spl` | Extend capability, arguments, resource, artifact, and evidence contracts; migrate cache identity explicitly. |
| `src/lib/gc_async_mut/processing/backend_pipeline.spl` | Route admitted producers through the existing facade; remove unsupported-target fallthrough from new paths; keep real execution evidence. |
| `src/compiler/70.backend/gpu_intrinsics.spl` | Register semantic tile operation identities and lowering hooks; avoid name-string-only recognition. |
| `src/compiler/20.hir/target_hir/target_hir.spl` and sibling snapshot/overlay owners | Attach semantic obligations and target-scoped tile plans without mutating the shared snapshot. |
| `src/compiler/50.mir/mir_target_hir_symbol_writes.spl` | Track tile-generated symbols through the existing ownership migration; test concurrent target isolation. |
| `src/compiler/80.driver/driver_target_hir_cache_v1.spl` | Separate reusable semantic work from target/provider/schedule artifacts. |
| `src/compiler/80.driver/environment_variant_build_planner_v1.spl` | Admit optional tile compiler producers and explicit output targets independently of build-host capabilities. |
| `src/compiler/99.loader/module_resolver/var_resolution.spl` | Extend accepted configuration through one normalized resolution path. |
| `config/var.sdn` and `variants/` | Add schema-backed selection entries and profile bindings; preserve legacy reader compatibility during migration. |
| `src/lib/nogc_sync_mut/composition/environment_variants/contracts_v1.spl` and `target_codegen_profile_v1.spl` | Add missing capability/contract facts through negotiated schema evolution, not parallel target types. |
| `src/os/smf/provider_loader.spl` | Bind artifacts using existing admission and lifetime rules. |
| `src/lib/nogc_sync_mut/composition/provider_generation.spl` | Retain generation pins across queued and pending device work. |
| `src/runtime/simple_gpu_provider_abi_v1.h` | Extend or version the canonical GPU ABI only as needed; hide producer-specific ABI details. |
| Existing ownership/effect and error/LSP registries | Add tile transfer rules and diagnostics under the existing authorities. |
| Existing build/test cache and runner owners | Schedule producer tasks, share immutable results, and publish only validated artifacts. |

The current processing compiler helper contains target branching; audit exhaustiveness as part of the integration so an unsupported enum value cannot receive a plausible-looking artifact of another format.

> **Fable revision 1.2 (2026-11-30) — row corrections against `release/1.0.0`.**
> - `backend_pipeline.spl` row: **stale as the tile route.** Keep it for fill/rect; new tile producers are admitted through `configured_sosix.spl` / `prepared_backend.spl` (`PreparedProcessingPlan`, `ProcessingBackendOrigin`, `ProcessingBackendOutcome`) which already carry origin evidence and unknown-completion states.
> - `backend_contract.spl` row: **still open** — it is `ProcessingIr`-typed (fill/rect); no semantic key or artifact record for `ProcessingTileGemmIr` exists yet. The exhaustive-dispatch audit above is also still open.
> - `config/var.sdn` row: **partial** — the `processing.backend` group exists; the producer/lock/numeric-policy schema of §10 does not.
> - `gpu_intrinsics.spl`, `environment_variant_build_planner_v1.spl`, `contracts_v1.spl` / `target_codegen_profile_v1.spl`, `driver_target_hir_cache_v1.spl` rows: **missing** — no tile, producer, or cooperative-matrix facts in any of them.
> - `provider_loader.spl`, `provider_generation.spl`, `target_hir.spl` (+10 sibling owners), `var_resolution.spl` rows: **present and reusable as stated**; nothing tile-specific added yet.

### 17.2 Proposed new files, placed under existing owners

These are suggested destinations, **not verified existing files**:

| Suggested file | Responsibility |
|---|---|
| `src/lib/common/processing/tile_contracts.spl` | Semantic tile/view/operation contracts. |
| `src/lib/common/processing/tile_ir.spl` | Versioned tile regions, values, masks, and effects. |
| `src/lib/common/processing/tile_layout.spl` | Bounded layout/distribution descriptors and normalization. |
| `src/lib/common/processing/tile_validation.spl` | Shared local validity rules used by every producer. |
| `src/compiler/70.backend/processing/tile_schedule.spl` | Target-scoped schedule formation under the existing processing owner. |
| `src/compiler/70.backend/processing/tilelang_adapter.spl` | Controlled TileLang generation/build integration. |
| `src/compiler/70.backend/processing/cutlass_operator_adapter.spl` | Recognized operator selection/instantiation. |
| `src/compiler/70.backend/processing/cute_adapter.spl` | Qualified expert CuTe lowering. |
| `test/03_system/feature/processing/tile_dsl_spec.spl` | End-to-end DSL acceptance cases. |
| `test/03_system/feature/processing/tile_provider_parity_spec.spl` | Artifact/device-origin/correctness evidence. |

If an equivalent owner exists at implementation time, extend it instead. Directory placement is subordinate to architecture ownership; do not create duplicate helpers merely to match this suggested naming.

> **Fable revision 1.2 (2026-11-30) — status of the suggested files on `release/1.0.0`.** `tile_ir.spl` **exists** (GEMM-only: views, output region, validation, CPU reference, packing; no version field, fragments, masks, loops, or effects). `tile_validation.spl` is **partial** — the rules live inside `tile_ir.spl`. `tile_contracts.spl`, `tile_layout.spl`, `tile_schedule.spl`, `tilelang_adapter.spl`, `cute_adapter.spl` are **missing**. `cutlass_operator_adapter.spl` is **missing in Simple**, but an offline producer `scripts/build/build_simple_cutlass_aot.shs` (Linux AArch64 only, SM121, `--sffi-provider[-relu]`) with device receipts under `doc/03_plan/evidence/` exists — see §23. `tile_dsl_spec.spl` is **partial** (`tile_source_gemm_spec.spl` covers the easy GEMM form only); `tile_provider_parity_spec.spl` is **partial** (`vulkan_*_live_spec.spl`, `configured_sosix_profiles_live_spec.spl` cover fill/scan/GEMM per provider, not easy-vs-explicit parity). Unit coverage: `test/01_unit/lib/common/processing/tile_ir_spec.spl` (8 cases: odd tails, K=0, binary32 rounding, subnormals/NaN+ReLU, overflow rejection, strided views).

Expose the public `gpu` facade through the canonical standard-library export mechanism. Do not duplicate its algorithm bodies across GC/no-GC or sync/async directory families.

### 17.3 Existing documents to reconcile

Update the canonical materials together:

- `doc/07_guide/compiler/backends/processing_backend.md`.
- `doc/04_architecture/compiler/backend/processing_backend.md`.
- `doc/05_design/compiler/perf/item5_shared_provider_interfaces_2026-10-09.md`.
- `doc/05_design/compiler/simd_gpu_sosix_variation_final_2026-10-10.md`.
- `doc/07_guide/quick_reference/syntax_quick_reference.md`.
- Existing SIMD/kernel, effect, ownership, SFFI, and backend support references.
- Existing bootstrap/dynamic-provider and HIR migration plans.
- Feature/requirement/test traceability indices.

Replace source-level vendor-selection examples in portable API guidance with configuration-backed binding examples. Preserve historical reports as historical; do not rewrite their observation dates into claims of current support.

---

## 18. Phased implementation plan

These are **tile work packages under the existing processing/variation plan**, not a replacement P0–P9 roadmap or a parallel compiler project.

### TL0 — Freeze contracts and establish executable evidence

*Fable revision 1.2 status (`release/1.0.0`): **partial.*** FP16→FP32 GEMM+ReLU semantics and the legacy fill/rect baseline are frozen in code (`tile_ir.spl`, `processing_ir.spl`, their specs); public API declarations beyond `gemm`, the tail/alias/cooperative specification, and the schema migration design are still open.

Deliver:

- Canonical operation semantics and numerical policy for FP16→FP32 GEMM+ReLU.
- Decision for reconciled `@simd` behavior: DECIDED 2026-11-30 (owner decision, section 2.2).
- Public API symbol/type declarations.
- Tail, alias, and cooperative iteration specification.
- Version/schema migration design.
- Legacy fill/rect regression baseline.
- Parser and frontend parity inventory.

Exit gate: design examples have unambiguous semantics; all current implementation gaps are recorded; no new GPU SDK enters the local-host bootstrap closure.

### TL1 — Tile IR and CPU reference

*Fable revision 1.2 status: **partial.*** Delivered: GEMM views, output regions, shape/overflow validation, CPU reference independent of any device route, minimal `gpu.gemm` library form, legacy routes preserved. Missing: versioned IR, fragments/masks/MMA/store as IR, bounded loops, canonical pipeline verifier.

Deliver:

- Versioned tile IR.
- Views/masks/fragments/MMA/store.
- Restricted bounded loops and static tile descriptors.
- Minimal `gpu.gemm` desugaring to the same canonical tiled algorithm; no operator-specific optimization is required yet.
- A verified canonical automatic pipeline, including copy-ready-before-read, group-uniform participation, rotating-slot lifetimes, valid tails, and resource bounds, before admitting the explicit three-slot example.
- CPU reference evaluator independent enough to detect lowering errors.
- Local type/effect/resource validation.
- Preservation of existing fill/drawing routes.

Exit gate: tails, zero extents, K=0, shape errors, alias restrictions, and casts pass reference and negative tests. No GPU execution claim.

### TL2 — Minimal external-backend vertical slice

*Fable revision 1.2 status: **partial, by a different route than recommended.*** Real device readback for the easy GEMM form exists through native producers — a synchronous CUDA executor (`cuda_tile_gemm.spl`) and a Vulkan ring GEMM (`vulkan_ring_tile_gemm.spl` + embedded SPIR-V `vulkan_tile_shader.spl`) — plus the offline CUTLASS AOT producer and GB10 receipts of §23. The TileLang adapter, SDN producer selection, artifact manifest/source map, and easy-vs-explicit parity are missing. The §23 struct-pointer SFFI binding gap is the concrete remaining CUTLASS item.

Recommended initial lane: TileLang for the regular explicit tile subset, on one available and documented device target.

Deliver:

- Controlled generated module.
- Locked compiler environment.
- Artifact manifest and source map.
- Existing-provider runtime wrapper.
- Minimal fail-closed buffer/artifact/provider lease handling, pending-generation pinning, unknown-completion reporting, and unload refusal while work remains live.
- No unsafe replay after partial or unknown completion; cancellation cannot release resources before true retirement.
- Real device readback.
- Easy and explicit example parity under their numerical contract.

Exit gate: actual device-origin correctness evidence, no fallback mislabeled as GPU execution, and missing-capability failures occur before submission.

CUTLASS operator matching can be implemented in parallel once the common contract and ABI are stable.

### TL3 — Concise operator path and fair comparison

Deliver:

- Optimized `gpu.gemm` selection and recognized fragment epilogue lowering, beyond the minimal desugaring already delivered.
- CUTLASS operator adapter for matched supported cases.
- AOT/warm-cache paths.
- Runtime/workspace accounting.
- Matched executable performance and LOC harness.

Exit gate: compare identical operations and precision policies; report evidence without generalizing one result into a universal language ranking.

### TL4 — Layouts, distributions, and richer automatic pipelines

Deliver:

- Bounded affine layout algebra.
- Logical worker distributions and operation partitions.
- Generalize the canonical slot/resource verifier to richer layouts, schedules, and dependencies; the basic verifier must already exist before TL2 device execution.
- Hard-constraint/preference provenance.
- Correct tail handling under transformed layouts.
- Inferred schedule view in LSP.

Exit gate: explicit constraints are honored or rejected; automatic scheduling cannot introduce read-before-ready or duplicate writes.

### TL5 — Expert async and CuTe integration

Deliver:

- Typed pending handles.
- Scope-correct completion and visibility.
- Consumer-completion-aware slot reuse.
- Advanced producer/consumer protocol.
- Direct CuTe route only for its qualified subset.
- Provider-specific resource accounting and AOT dependency inventory.

Exit gate: adversarial pipeline/exit/divergence tests pass; no dropped live handles; no claim of arbitrary CuTe translation.

### TL6 — Cross-target qualification and bounded tuning

Deliver:

- Additional target/provider lanes chosen by real hardware/toolchain availability.
- Per-capability support matrix.
- Bounded autotuning with persistent external schedules.
- CPU/SIMD/reference distinctions.
- Native-versus-emulated reporting.
- Regression tests for automatic versus explicit memory placement.

Exit gate: support is reported by device, operation, dtype, and numeric policy. A missing hardware lane remains unqualified.

### TL7 — Production tooling and lifecycle hardening

Deliver:

- Stable diagnostics/code actions.
- Cache invalidation and provider generation tests.
- Offline locked dependency workflow.
- Static/dynamic linking lanes.
- Extended cancellation/device-loss/unknown-completion stress coverage; baseline safety is already mandatory before TL2 submission.
- Traceability reports and documentation synchronization.

Exit gate: all mandatory requirements below have passing evidence; optional lanes have explicit status rather than placeholder success.

### Parallel work boundaries

After TL0, independent lanes can work on:

- Parser/type/semantic contracts.
- Reference IR and validation.
- Producer adapters.
- Runtime/ABI/lifetime integration.
- LSP/diagnostics.
- Qualification and benchmarking.

They share versioned interfaces and tests. No lane independently changes the numeric contract, resolver precedence, or runtime completion meaning.

---

## 19. Requirements, acceptance tests, and traceability

### 19.1 Requirement-to-test matrix

Test names are proposed acceptance identifiers, not claims that the tests already exist.

| Requirement | Acceptance test | Required evidence |
|---|---|---|
| REQ-TILE-001: Backend-free application source | `tile_source_backend_neutral` | Same source digest compiled under two admitted profiles; no source edit or vendor import. |
| REQ-TILE-002: One grammar | `tile_parser_frontend_parity` | Seed/self-host/parser outputs agree for the supported syntax. |
| REQ-TILE-003: Easy/explicit semantic agreement | `tile_gemm_forms_agree` | Same mathematical contract, accepted numerical error policy, all edge cases. |
| REQ-TILE-004: Bounds-safe tails | `tile_odd_extent_masks` | Odd dimensions and poisoned/red-zone storage demonstrate no invalid read/write. |
| REQ-TILE-005: No hidden narrowing | `tile_output_cast_contract` | FP32 output exact type path; FP16 conversion explicitly validated. |
| REQ-TILE-006: Required constraints cannot be ignored | `tile_constraint_conflict` | Conflicting source/SDN settings fail with both origins. |
| REQ-TILE-007: Safe asynchronous lifetime | `tile_pending_slot_lifetime` | Negative tests reject early consumption, reuse, drop, and duplicate completion. |
| REQ-TILE-008: Collective correctness | `tile_divergent_collective_rejected` | Unsupported divergent participation fails before execution. |
| REQ-TILE-009: Capability admission | `tile_unsupported_provider_rejected` | No placeholder artifact or silent incorrect fallback. |
| REQ-TILE-010: Target-neutral semantic reuse | `tile_hir_parallel_target_invariance` | Concurrent lowering leaves shared semantic digest unchanged. |
| REQ-TILE-011: Correct cache identity | `tile_cache_contract_invalidation` | Relevant semantic/schedule/toolchain changes invalidate only appropriate layers. |
| REQ-TILE-012: Device execution evidence | `tile_device_origin_readback` | Real completion/device identity plus oracle comparison, fallback disabled. |
| REQ-TILE-013: Legacy preservation | `processing_fill_rect_regression` | Existing fill/draw evidence remains valid after IR migration. |
| REQ-TILE-014: Bootstrap isolation | `tile_optional_dependency_absent` | Host-only compiler build succeeds without optional GPU/Python packages. |
| REQ-TILE-015: Resource lifetime | `tile_provider_unload_pending` | Provider/artifact generation cannot retire while work holds leases. |
| REQ-TILE-016: Numerical mode enforcement | `tile_numeric_policy_matrix` | Strict/standard/approximate acceptance and rejection behave as specified. |
| REQ-TILE-017: SDN schema enforcement | `tile_config_unknown_required_field` | Unsupported fields/versions fail; legacy selection remains compatible. |
| REQ-TILE-018: Honest performance reporting | `tile_benchmark_manifest_complete` | Same workload/precision, warm/cold separation, versions and variance recorded. |
| REQ-TILE-019: Stable error semantics | `tile_failure_and_unknown_completion` | Submission, device loss, and partial/unknown completion are distinguished. |
| REQ-TILE-020: No hidden runtime planner | `tile_prepared_dispatch_hotpath` | No provider discovery, tool startup, or filesystem probe in warm launch loop. |

### 19.2 Test categories

**Unit**

- Layout normalization and equivalence.
- Mask construction.
- Shape/stride overflow checks.
- Numeric policy validation.
- Resource-state transitions.
- Constraint provenance.
- Cache-key canonicalization.

**Integration**

- Source to typed IR.
- IR to each producer.
- Producer artifact to stable wrapper.
- SDN/target binding to capability admission.
- Shared HIR to concurrent target plans.
- Completion to resource/provider retirement.

**System/acceptance**

- Full simple and explicit kernels on reference and actual device.
- Tail/cast/alias/non-finite cases.
- Debug/release and supported bootstrap routes.
- Optional dependency absence.
- Cancellation/failure handling.
- Matched performance and source-size comparison.

### 19.3 Negative cases are first-class

Include at least:

- Invalid K dimension.
- Zero/negative pipeline step or slot count.
- Out-of-bounds generic load without a policy.
- Output overlapping input.
- Multiple workers writing one element without a defined reduction.
- Duplicate wait/consume of a pending handle.
- Reusing a slot after copy completion but before asynchronous MMA completion.
- Exiting with live pending work.
- Divergent workgroup synchronization.
- Impossible storage/resource request.
- Unsupported precise numeric policy.
- Wrong provider ABI/toolchain artifact version.
- Unknown SDN requirement.
- Generated-source success without real execution evidence.
- Failure after partial output writes followed by an attempted unsafe replay.

### 19.4 SSpec and traceability integration

Use the existing requirement/feature/acceptance/unit/implementation graph:

- Assign stable requirement IDs from the table.
- Link each acceptance scenario to the exact operation/schema version.
- Link failures to reproducible bug tests.
- Connect changed source and commits/PRs to affected requirements.
- Generate documentation examples from validated test snippets when implemented.
- Keep design-only examples labeled as design-only until they are executable.
- Prevent CI from marking a hardware feature complete using only the CPU oracle or generated source.

The existing drawing/ProcessingIR readback test is useful for evidence discipline, not proof that tiled GEMM already works.

---

## 20. Risks, limitations, and decision gates

| Risk | Mitigation | What remains to be proven |
|---|---|---|
| Attractive syntax hides unsound scheduling | Ready/pending distinction, scopes, slot generations, mandatory verifier. | Real implementation correctness under adversarial cases. |
| API grows into a second language | Small core; ordinary descriptors/methods; no new tile keywords. | Ergonomic trials on representative kernels. |
| Backend features leak into application source | SDN composition, capability contracts, architecture tests. | Every new provider follows the boundary. |
| “Portable” means silently slower or different math | Explicit native/emulation status and numeric policy. | Measurements and numerical qualification per lane. |
| Forced shared staging hurts some targets | Automatic placement in easy form; explicit semantics in expert form. | Performance of each admitted strategy. |
| Compile-time layout/tuning explosion | Static subset, budgets, normalization, cache separation. | Measured compile time and memory on a real corpus. |
| Existing HIR mutation breaks parallel lowering | Complete existing overlay migration and invariance tests. | Self-hosted read/write routes, not just ledger presence. |
| New SDN fields are silently ignored | Versioned schema and bootstrap compatibility gate. | Parser/reader implementation and diagnostics. |
| Provider ABI changes | Stable wrapper, pinned generated pair, versioned admission. | Each dependency update and target ABI. |
| Optional GPU tools break bootstrap | Separate plugin closure and early binding checks. | Clean host-only builds across supported hosts. |
| Profiling changes behavior/timing | Separate instrumentation qualification. | Release versus instrumented comparison. |
| Benchmark gives misleading winner | Matched workloads, precision, tuning budgets, variance. | Actual measurements; none exist in this document. |

### 20.1 Decisions settled by this document

- Backend selection is outside application/kernel source.
- One API and grammar, not separate easy/expert languages.
- Ordinary operations return ready values.
- Explicit async uses typed pending resources, not host coroutines.
- Layout, ownership, and operation partitions are distinct.
- Source/build hard constraints conflict rather than silently override.
- Automatic placement is the default.
- Existing compiler/runtime/variation owners are reused.
- Current incomplete implementation is not advertised as finished.
- Performance and code-size claims require matched executable evidence.

### 20.2 Decisions requiring implementation qualification

- Exact annotation migration details for `@simd` (decision itself settled in section 2.2; classifier lands with TL1-H).
- The smallest sufficient public type signatures.
- Full supported layout algebra.
- Initial supported device/driver/toolchain combinations.
- Exact strict numeric reference semantics.
- Resource estimation accuracy and admissible schedule limits.
- AOT artifact/runtime dependencies on each host.
- Performance thresholds after a reproducible baseline.
- Which expert operations justify a direct CuTe route versus TileLang.

These are bounded engineering gates. They do not justify claiming the system is risk-free, nor require changing the central source-language design.

---

## 21. Completion criteria and recommended first delivery

### 21.1 First useful release

The first meaningful delivery should be deliberately narrow:

1. One backend-free `@simd` tile syntax with confirmed frontend parity.
2. FP16 inputs, FP32 accumulation/output.
3. GEMM and GEMM+ReLU.
4. Correct dynamic M/N/K and tail behavior.
5. Automatic placement plus an explicit shared-staging form.
6. CPU reference and one real device route.
7. Required shape/alias/resource/synchronization checks.
8. SDN-selected provider and versioned artifact/cache records.
9. Matched correctness/performance/LOC harness.
10. No new mandatory dependency in the host-only bootstrap.

This already answers the central usability goal without promising every low-level primitive.

### 21.2 Full design completion checklist

- [ ] Easy and detailed forms share operation identities and semantic contracts.
- [ ] Backend names are absent from portable application/kernel source.
- [ ] New grammar keywords are unnecessary.
- [ ] Explicit constraints are honored or diagnosed.
- [ ] Layout/ownership/operation maps are distinct and inspectable.
- [ ] Pending-resource and slot-generation rules are enforced.
- [ ] CPU/SIMD/SIMT differences are modeled rather than renamed away.
- [ ] Existing ProcessingIR and variation owners are extended, not duplicated.
- [ ] Reference, compile, device, correctness, and performance evidence are separate.
- [ ] Static and dynamic artifacts obey the same ABI/lifetime contract.
- [ ] Cache keys include semantic, numeric, schedule, provider, and target facts at the correct layer.
- [ ] Default builds keep mandatory safety checks and exclude unrequested expensive analysis.
- [ ] Optional toolchains do not destabilize bootstrap.
- [ ] LSP explains inferred plans and failures without bloating source.
- [ ] Documentation examples and acceptance tests stay synchronized.
- [ ] Benchmark claims are reproducible and properly scoped.

**Recommended conclusion:** Proceed with this DSL. It can remain easy while exposing detailed controls, provided the implementation treats convenience as inference over a precise typed model—not as omitted correctness rules. Start with the concise GEMM and explicit-tile vertical slice, then add layout and asynchronous controls under the same contracts.

---

## 22. Sources and evidence scope

### 22.1 Simple repository — pinned inspection

The following references are pinned to `e4ce64e689f8aae27769f7ee730befa1664bdb0a`. Some are design documents containing older evidence dates; they inform intended ownership, not proof of completed implementation.

- **R01 — Repository baseline:** [main promotion commit](https://github.com/ormastes/simple/commit/e4ce64e689f8aae27769f7ee730befa1664bdb0a).
- **R02 — Current minimal IR:** [processing_ir.spl](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/common/processing/processing_ir.spl).
- **R03 — Artifact/evidence contract:** [backend_contract.spl](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/common/processing/backend_contract.spl).
- **R04 — Existing processing facade:** [backend_pipeline.spl](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/gc_async_mut/processing/backend_pipeline.spl).
- **R05 — Processing direction and kernel restrictions:** [Processing Backend Guide](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/07_guide/compiler/backends/processing_backend.md).
- **R06 — Canonical variation/ownership direction:** [SIMD/GPU/SOSIX design](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/05_design/compiler/simd_gpu_sosix_variation_final_2026-10-10.md) and [shared provider integration](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/05_design/compiler/perf/item5_shared_provider_interfaces_2026-10-09.md).
- **R07 — Actual configuration and reader warning:** [config/var.sdn](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/config/var.sdn).
- **R08 — Target-bound HIR facade:** [target_hir.spl](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/compiler/20.hir/target_hir/target_hir.spl).
- **R09 — Current migration scope:** [mir_target_hir_symbol_writes.spl](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/compiler/50.mir/mir_target_hir_symbol_writes.spl).
- **R10 — Canonical syntax and status notes:** [Syntax Quick Reference](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/07_guide/quick_reference/syntax_quick_reference.md).
- **R11 — Arrow, effects, ownership, verification tiers:** [Robustness design](https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/05_design/language/robust_types/robustness_effects_arrow_pin_design_2026-11-17.md).

### 22.2 Official external documentation

Accessed for this review on 2026-11-29. “Latest” documentation is mutable; implementation must pin exact package/toolchain versions.

- **E01 — CUTLASS configured operator versus kernel machinery:** [CUTLASS C++ Quickstart](https://docs.nvidia.com/cutlass/latest/media/docs/cpp/quickstart.html).
- **E02 — CuTe/Python abstraction layers:** [CUTLASS Python Overview](https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/overview.html).
- **E03 — Tile operations and copy semantics:** [TileLang Instructions](https://www.tilelang.com/programming_guides/instructions.html).
- **E04 — Target routes, including CuTe:** [TileLang Understanding Targets](https://tilelang.com/get_started/targets.html).
- **E05 — Layout composition and partitioning:** [CuTe Layout Algebra](https://docs.nvidia.com/cutlass/latest/media/docs/cpp/cute/02_layout_algebra.html).
- **E06 — MMA operation-dependent behavior:** [CuTe core API](https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/cute_dsl_api/cute.html) and [tcgen05 operations](https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/cute_dsl_api/cute_nvgpu_tcgen05.html).
- **E07 — Inferred and explicit pipeline annotation:** [TileLang Software Pipeline](https://www.tilelang.com/programming_guides/software_pipeline.html).
- **E08 — Ahead-of-time export and integration:** [CuTe AOT Compilation](https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/guides/ahead_of_time_compilation.html).
- **E09 — Target-specific memory strategy:** [TileLang Metal Backend Internals](https://www.tilelang.com/compiler_internals/metal_tilelang_development.html).
- **E10 — Benchmark design:** [NVIDIA GEMM Performance Measurement Methodology](https://docs.nvidia.com/cutlass/latest/media/docs/cpp/gemm_performance_measurement_methodology_guidelines.html).

### 22.3 Evidence limits

This document contains:

- Read-only repository observations.
- Official upstream API/documentation observations.
- Original proposed Simple APIs, semantics, architecture, and work packages.

It does **not** contain:

- Implemented STile changes.
- Executed parser/compiler/device tests for the proposed examples.
- Measured speedups or code-size ratios.
- Proof that every upstream operation is portable.
- A guarantee of equal numerical bits or performance across targets.

One consolidated file is the deliverable; the source/configuration examples and implementation file map are included here so the design does not depend on separate companion documents.

[R01]: https://github.com/ormastes/simple/commit/e4ce64e689f8aae27769f7ee730befa1664bdb0a
[R02]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/common/processing/processing_ir.spl
[R03]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/common/processing/backend_contract.spl
[R04]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/lib/gc_async_mut/processing/backend_pipeline.spl
[R05]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/07_guide/compiler/backends/processing_backend.md
[R06]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/05_design/compiler/simd_gpu_sosix_variation_final_2026-10-10.md
[R07]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/config/var.sdn
[R08]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/compiler/20.hir/target_hir/target_hir.spl
[R09]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/src/compiler/50.mir/mir_target_hir_symbol_writes.spl
[R10]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/07_guide/quick_reference/syntax_quick_reference.md
[R11]: https://github.com/ormastes/simple/blob/e4ce64e689f8aae27769f7ee730befa1664bdb0a/doc/05_design/language/robust_types/robustness_effects_arrow_pin_design_2026-11-17.md
[E01]: https://docs.nvidia.com/cutlass/latest/media/docs/cpp/quickstart.html
[E02]: https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/overview.html
[E03]: https://www.tilelang.com/programming_guides/instructions.html
[E04]: https://tilelang.com/get_started/targets.html
[E05]: https://docs.nvidia.com/cutlass/latest/media/docs/cpp/cute/02_layout_algebra.html
[E06]: https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/cute_dsl_api/cute.html
[E07]: https://www.tilelang.com/programming_guides/software_pipeline.html
[E08]: https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/guides/ahead_of_time_compilation.html
[E09]: https://www.tilelang.com/compiler_internals/metal_tilelang_development.html
[E10]: https://docs.nvidia.com/cutlass/latest/media/docs/cpp/gemm_performance_measurement_methodology_guidelines.html

---

## 23. Implementation design revision 1.1

**Date:** 2026-11-29

**Scope:** Proposed contracts and delivery gates for `release/1.0.0`. The original report records its own source baseline.

**Shared authority:** [DataFrame and Tile Processing Contract](../../04_architecture/compiler/dataframe_tile_processing_contract.md).

### 23.1 Portable module and provider boundary

Keep the existing `gpu` source facade and canonical typed buffer/view owners. The frontend validates mathematical, memory, and collective semantics once and produces typed tile regions under ProcessingIR. Target-scoped planning consumes those regions and selects a legal implementation. DataFrame can delegate eligible physical column kernels through the same ProcessingIR owner. Schema decisions, join multiplicity, row order, and missing-value semantics stay in CollectionPlan, including when a kernel emits a mask or row-ID vector.

Both features use the proposed Processing Execution V1 contract under `std.common.contracts.sosix` for capability snapshots, explicit ranges and access modes on borrowed buffers, preparation, admission, completion, and retirement. `PreparedProcessingPlan`, `ProcessingTicket`, and `ProcessingCompletion` reuse the existing SOSIX lifecycle and carry the shared PX-01–PX-10 requirements. SimpleOS routes host-facing operations through the existing SOSIX and prepared GPU service owners. Hosted CPU or GPU routes use the corresponding portable processing bindings and existing native runtime provider lifecycle. Device barriers and pending tokens are internal typed IR effects. They live under a submitted operation and cannot be converted into host completion handles.

Build preparation binds explicit target, producer chain, numeric policy, and required capabilities. Runtime admission binds the artifact to the actual provider, device, and generation. A profile switch affects newly prepared sessions. An already submitted or unknown-completion operation keeps its original leases and generation until the provider establishes retirement. A transfer between providers requires a source completion, compatible buffer semantics, explicit destination allocation and transfer, and a destination lease before use. Host replay after partial or unknown writes is inadmissible.

The common execution path must support all portable semantics on the CPU reference. A fast provider can add versioned, capability-negotiated SIMD, cooperative matrix, asynchronous copy, stream/event interoperability, batch submission, device residency, or memory-pool operations. Each optional entry either preserves the base operation's semantic and lifetime contracts or rejects admission for a required capability. When an optimization is a preference, tests disable the extra entry and verify identical observable behavior. A required native device profile rejects unsupported work before submission, even when a compatible CPU profile is separately available.

### 23.2 Operation families and qualification

A capability row declares operation identities, accepted descriptors and dtypes, legal numerical policies, access effects, and a support level. The levels are reference, native, native with an optional acceleration, and unsupported. A whole backend may be selected independently of its individual capability rows. A profile claims complete support for a workload only when every required row has executable evidence and all transfers and intermediate allocations fit the policy.

| Requirement | Operation-family coverage | Required examples or negative cases |
|---|---|---|
| TILE-01 | Typed tensor/matrix views, static and dynamic extents/strides, bounded subviews, reshape and transpose when compatible, nominal/valid extents, masks, alignment and access modes. | Empty extents, subviews of non-contiguous inputs, shape/offset overflow, unsupported negative strides, write alias or overlapping output, guard-page/poisoned padding checks. |
| TILE-02 | Cooperative iteration, fragments, fill, casts, elementwise arithmetic and activations, select and broadcast, ready loads, valid-coordinate stores. | Exact ownership at tails, valid padding identities, explicit narrowing and non-finite handling, duplicate writer rejection, shape and partition mismatch. |
| TILE-03 | Semantic GEMM and explicit tiled MMA, batched GEMM, supported epilogues, zero reduction extent, supported accumulation/output combinations. | FP16-to-FP32 baseline, odd M/N/K, K=0, separate M=0 and N=0 no-ops, non-finites, layout/stride cases, easy/explicit comparison under the same numerical policy. Add other dtypes and sparsity as qualified capability rows. |
| TILE-04 | Reductions, scans, masks/compaction, min/max/sum, count, logical segmented reductions, compatible broadcast and supported atomics. | Partial and entirely masked segments, missing-value validity carried separately from numeric padding, overflow and ordering policy, deterministic and permitted associative modes, stable row-ID compaction for DataFrame. |
| TILE-05 | Logical indexing, storage maps, worker distributions, operation partitions, bounded affine layout transforms and swizzles, scoped storage. | Transpose versus redistribution, producer and consumer with different maps, equal layouts with canonical cache identity, resource ceiling or non-injective write-map rejection. |
| TILE-06 | Canonical pipeline, logical slot rotations, explicit issue/wait, publication visibility, consumer completion, uniform collective participation, drain and release. | Ready-before-read, copy complete while MMA still holds a read lease, stale slot generation, early exit with pending work, divergent barrier, duplicates, resource ceiling. |
| TILE-07 | Numerical modes, bounded allocation/workspace, capability admission, explicit backend selection and required/preferred distinction. | Provider accepts the declared policy or fails before submission. Test subnormals, signed zero, NaNs/infinities and payload policy, separately rounded versus fused arithmetic, numeric and schedule conflicts. |
| TILE-08 | Prepared-session pinning, transfer and device-affinity validation, permitted pre-submit fallback, backend switch and lifetime accounting. | Same source and semantic digest under two profiles, provider lost after submit, unknown completion, lease retention, unload refusal and retirement, no CPU replay after writes, exact artifact identity in device readback. |
| TILE-09 | Host-only bootstrap, optional external producer artifacts, independent correctness oracle, AOT/cache and performance qualification. | Missing tools isolate the selected lane, no tool startup/discovery in warm dispatch, cache invalidates only affected layer, compiler/validator/readback evidence separately retained, calibrated direct-provider benchmarks. |

Full portable coverage includes the finite supported tuple of operation, element representation, layout, collective scope, numeric mode, and shape limits published by the implementation. Unsupported hardware-specific protocols remain outside the portable tuple. An extension with genuinely new semantics needs a typed operation, specification, reference meaning where applicable, and its own capability row. A provider performance extension alone cannot add a new public semantic requirement.

### 23.3 Switchable backend routes

| Profile lane | Compilation and runtime path | Qualification boundary |
|---|---|---|
| CPU reference | Simple CPU evaluator implementing portable Tile IR through the shared prepared route. | Mandatory semantic oracle and selectable runner for all portable rows. Admit only explicitly defined host emulation of logical cooperative/device-async semantics. Host execution always reports host origin. |
| CPU optimized | Native Simple scalar/vector lowering using the same checked IR and target profile. | Required independent selectable CPU route. Uses native scalar and SIMD as appropriate. Mandatory O0 reference comparison, effect and order preservation, no accidental width/alignment assumptions, and representative throughput/RSS evidence. |
| CUDA generated | Explicit TileLang-to-CUDA producer, compiled artifact and existing CUDA provider. | First GPU vertical slice uses the same easy/explicit source corpus, required native policy, and real masked GEMM/ReLU readback. Subsequent rows cover the full portable workload the profile advertises. |
| CUDA operator and expert routes | CUTLASS configured GEMM/epilogue and direct CuTe generated artifacts over the CUDA provider. | Independent selectable profiles for their advertised subsets. CUTLASS recognizes whole operations and may delegate remaining legal operations to another admitted CUDA implementation when selected composition permits. CuTe qualifies async, layout and AOT wrapper dependencies explicitly. Each route is benchmarked against direct invocation of its own artifact. |
| Vulkan generated | Native ProcessingIR lowering to validated SPIR-V and existing Vulkan provider. | Independent device API lane. Establish basic scalar/subgroup shader kernels, then enable cooperative matrix and other acceleration with explicit per-device properties and subgroup scope checks. |
| Metal and HIP | Validated Metal producer/native emitter and a separately locked TileLang-to-HIP producer with their matching providers. | Independent hardware, toolchain, ABI and feature qualification. Default placement can use a direct-global implementation. Preserve explicit shared-memory constraints. |
| Other targets | Versioned additions under existing provider and environment authorities. | Record target and compiler support, device admission, native execution and parity. The appearance of a producer target string supplies code generation evidence only. |

Evidence from this release checkout establishes fill and rectangle IR plus a CPU oracle and provider-specific readback routes. The compile helper dispatches CUDA and Metal explicitly and otherwise constructs SPIR-V payload. Tile integration must make all target dispatch exhaustive and reject unsupported operation/target combinations. The current probes and renderer-backed rectangle readback qualify their specific operations. Tile GEMM and portable tile regions require fresh evidence. Local discovery found an NVIDIA GB10 with driver `580.173.02`, `nvcc`, and a render node. Those observations support prioritizing CUDA and probing Vulkan. Device compilation and execution remain to be verified. [ProcessingIR](../../../src/lib/common/processing/processing_ir.spl), [Processing backend pipeline](../../../src/lib/gc_async_mut/processing/backend_pipeline.spl), [GPU provider ABI](../../../src/runtime/simple_gpu_provider_abi_v1.h).

Upstream distinguishes target selection from complete operation support. CUTLASS's device adapter wraps a selected GEMM kernel; CuTe produces a host wrapper and object with dependencies that must be inventoried per host. Vulkan exposes subgroup and cooperative matrix properties through device queries. These differences justify separate qualification rows for producer, execution API, and actual device. [TileLang target documentation](https://github.com/tile-ai/tilelang/blob/main/docs/get_started/targets.md), [CUTLASS GEMM API](https://docs.nvidia.com/cutlass/latest/media/docs/cpp/gemm_api_3x.html), [CuTe AOT guide](https://docs.nvidia.com/cutlass/4.8.1/media/docs/pythonDSL/guides/ahead_of_time_compilation.html), [Khronos cooperative matrices](https://github.khronos.org/Vulkan-Site/tutorial/latest/Advanced_Vulkan_Compute/09_Specialized_Math/02_cooperative_matrices.html).

### 23.4 Ordered implementation gates

1. Freeze semantic contracts and resolve annotation/frontend parity. Pin tested examples, source spans, numeric oracle behavior, terminal status rules, and the profile/capability schema. Preserve legacy fill/rect entry points and evidence while adding a versioned tile region and exhaustive dispatch.
2. Implement checked tile regions and both qualified CPU routes. Start with views, mask and store, then GEMM, elementwise, reductions and scans. Validate canonical pipelines and ownership before admitting explicit shared and pipelined examples. Dispatch profile choices through the common prepared contract from the first executable slice.
3. Qualify generated CUDA and Vulkan as independent lanes, initially on identical easy and explicit GEMM/ReLU source. Require real completion, readback and resource-lifetime assertions. Widen operation coverage through capability rows and list any rejected combinations as visible gaps.
4. Add recognized CUTLASS operator and CuTe expert profiles. Complete structured layouts, scoped storage, explicit async, fused reductions/windows primitives, and prepared interoperable bindings. Qualify Metal and HIP with exact toolchains, devices, and matching semantics. For each new profile, prove cold admission, warm dispatch, fallback behavior and offline artifact availability before declaring it usable.
5. Complete parity and integration evidence. Compare each profile against the portable oracle and alternate admitted implementations for its claimed rows. Run DataFrame mask/compaction and column-kernel integration using compatible resident resources. Record per-route performance, compile/RSS and transfer evidence, capability gaps, and device/driver identifiers.

### 23.5 SPipe acceptance execution

Place Tile specification scenarios in `test/03_system/feature/processing/`. Extend the original REQ-TILE traceability in Section 19 with the TILE-01–09 operation families. Generate the manual from real scenarios when their entry points exist. The same table-driven cases should run against the selected prepared route and the independent oracle, with a capability declaration check before execution. Mark a missing runner or device as unqualified for its advertised row. Keep a separate negative contract scenario for unsupported capabilities and explicit fallback behavior.

For each profile, carry the real source digest through preparation and bind it to the artifact, runtime profile and device in the receipt. Exercise cold build, warm repeat, profile switch with live work, unknown observations with quarantined leases until authoritative quiescence, and exact fallback provenance. Assert all visible effects, including order, dtype, masks, writes, error position and lease ownership. For floating point compare against the declared policy, including exceptional values. For DataFrame interoperability assert row identity and validity in addition to numeric values. Measurements require matched shapes, precision, transfers and artifacts, with fixed tuning budgets and distributional timing. Compile and readback evidence belong to distinct gates.

## Release-branch producer qualification

A read-only audit of release `d53804f66a0` found an AArch64 host, a GB10 device at compute capability 12.1, NVIDIA driver 580.173.02, NVCC 13.0.88, GCC 13.3, and Python 3.12.3. CUTLASS/CuTe headers were absent from the inspected local include roots. TileLang, TVM and CuTe were absent from the default Python environment. Direct CUDA and Vulkan execution have their own receipts. The following producer routes remain candidates and require separate qualification.

- **CUTLASS C++ operator.** Start with v4.3.5 at `4faf1a1568cf1e4ad8ff71846a13e16f2a6a6f6b`. The versioned hardware table pairs DGX Spark compute capability 12.1 with CUDA 13.0, and the changelog records SM121 kernels. Pin the source and exact target in the producer lock. Compile a recognized binary16 GEMM with binary32 accumulation and output, qualify its admissible epilogue and layout subset, and compare physical results against the existing scalar oracle. [CUTLASS 4.3.5 hardware compatibility](https://docs.nvidia.com/cutlass/4.3.5/overview.html) · [CUTLASS SM121 changelog](https://docs.nvidia.com/cutlass/4.3.0/CHANGELOG.html)
- **TileLang.** The public CUDA target guide lists examples through SM120. Verify target lowering and execution on this device before recording an SM121 route. Pin the compiler package and its dependencies independently of the configured CUDA device provider. [TileLang target guide](https://www.tilelang.com/get_started/targets.html)
- **CuTe DSL.** The current 4.9 guide lists CUDA 12.9 and 13.4 and AArch64 Linux. Select a documented version and package for the actual toolchain. Record the exported AOT object/header pair and its CUDA runtime dependencies together. [CuTe compatibility guide](https://docs.nvidia.com/cutlass/latest/media/docs/pythonDSL/quick_start.html) · [CuTe AOT export](https://docs.nvidia.com/cutlass/4.8.1/media/docs/pythonDSL/guides/ahead_of_time_compilation.html)

Use the existing ProcessingIR artifact and variation owners. Store producer, explicit target, exact dependency bytes, and requested operation contract in the producer record. Device admission and launch use the existing CUDA provider, SOSIX lease, and configured operation completion. The first acceptance case selects the producer outside the kernel source, rejects a missing dependency before submit, and compares the same source and strides under the existing and candidate profiles. An AOT compilation result and physical readback require separate evidence.

The pinned CUTLASS C++ operator compiled as an AArch64 executable containing SM121 tensor instructions and no embedded PTX. A separate run of that exact binary on GB10 returned all 24 expected binary32 outputs for a 3 × 8 × 8 binary16 GEMM. The probe instantiated an upstream operator with SM80 as its minimum architecture and requested SM121 machine code. This qualifies the standalone operator and artifact for that workload. The Simple adapter, configured producer selection, and SOSIX launch through the caller's lease remain separate. [Build receipt](../../03_plan/evidence/cutlass_sm121_build_2026-11-29.sdn) · [Device receipt](../../03_plan/evidence/cutlass_sm121_device_execution_2026-11-29.sdn)

The private CUTLASS AOT wrapper exposes versioned inspection and submission calls. Inspection checks the operand spans, alignment, workspace and CUTLASS operation eligibility. Submission accepts the caller's CUDA context and stream; the caller keeps allocation and completion ownership. The native handoff probe verified both the legacy stream and a caller-owned explicit stream on GB10. The caller's terminal events fenced both results, and the two launches matched the CPU oracle. Rejected context, workspace, stream and alignment requests left output sentinels intact. [AOT ABI build receipt](../../03_plan/evidence/cutlass_aot_abi_build_2026-11-29.sdn) · [CUDA Driver handoff receipt](../../03_plan/evidence/cutlass_aot_driver_handoff_2026-11-29.sdn)

A private Simple fixture also ran the exact AOT wrapper through the existing prepared CUDA SOSIX owner on GB10. It matched all 24 binary32 values against the CPU oracle, consumed a terminal 96-byte result, and retired the provider normally. ReLU was rejected before preparation. A deployment-ready route still needs public SDN producer selection, a distribution lock, and qualification of its advertised layout, numerical and failure contracts. [Prepared SOSIX device receipt](../../03_plan/evidence/cutlass_aot_prepared_sosix_2026-11-29.sdn)

The Simple integration still needs a typed admission and binding for the wrapper's integer status and struct-pointer parameters. Use the existing artifact authority, CUDA session, provider pins and SOSIX retirement. The current generic integer-only call path cannot represent this signature. The existing direct CUDA producer remains available while that binding is qualified.

The optional [offline producer](../../../scripts/build/build_simple_cutlass_aot.shs) builds the private wrapper from a pinned local CUTLASS checkout and CUDA toolkit. Independent builds produced identical bytes with a fixed NVCC seed and stable intermediate paths. The exact reproducible image passed standalone GB10 Driver execution on both the legacy and caller-owned streams. Each launch returned 24 expected FP32 values. Rejected requests preserved the output sentinels. The first attempt stopped at context allocation before the image was loaded. Configured runtime admission for the reproducible image remains open. [Offline producer receipt](../../03_plan/evidence/cutlass_aot_offline_producer_2026-11-29.sdn) · [Physical device receipt](../../03_plan/evidence/cutlass_seeded_aot_driver_handoff_pass_2026-11-29.sdn)

The producer's optional `--sffi-provider` mode emits a separate reproducible image with the two versioned `rt_tile_aot_gemm_*` exports and the same C struct-pointer signatures. The standalone invocation still reproduces its original image and receipt byte-for-byte. The exact new image passed the standalone GB10 Driver oracle on the legacy and explicit streams in the caller's context. A separate CPU fixture with a test-only trust root rejected a signed ABI mismatch before mapping, admitted the exact image and observed the expected dependency paths through the loader. Configured dispatch through the admitted functions and production signing remain open. [SFFI image build receipt](../../03_plan/evidence/cutlass_aot_sffi_provider_build_2026-11-29.sdn) · [Physical Driver receipt](../../03_plan/evidence/cutlass_aot_sffi_provider_driver_handoff_2026-11-29.sdn) · [Signed CPU binding receipt](../../03_plan/evidence/cutlass_aot_sffi_signed_binding_2026-11-29.sdn)

---

## 24. Fable revision 1.2 — reconciliation against release/1.0.0

**Date:** 2026-11-30 · **Baseline:** `origin/release/1.0.0` at `474cfd38818` · **Method:** committed content only (sparse worktree), no compiler or device run.

No central decision of §1 changes. Every row below is a statement about what exists in that commit, so that later lanes do not re-deliver it.

| Claim / item | Status | Evidence on `release/1.0.0` |
|---|---|---|
| R01 baseline pin `e4ce64e` | **stale** | Doc itself is landed with §23 (commits `03b9c963bcd`..`b88f6ef929c`); re-pinned to `474cfd38818`. |
| R02 `processing_ir.spl` fill/rect only | **current**; tile IR added beside it | `tile_ir.spl` (193 lines) GEMM-only. |
| R03 `backend_contract.spl` artifact/evidence split | **current**, not yet tile-typed | plus `backend_profile.spl` (CpuReference, CudaHybrid, CudaStrict, VulkanHybrid, VulkanStrict). |
| R04 `backend_pipeline.spl` facade | **superseded for tile** | tile route = `configured_sosix.spl` / `prepared_backend.spl` / `processing_execution_v1.spl`. |
| R05 Processing Backend Guide, R06 variation designs | **current** | files present; not yet updated for tile (§17.3 still open). |
| R07 `var.sdn` bootstrap-safe line reader | **current**; selection **partial** | `processing.backend` group + `backend_selection.spl`; no producer/lock/numeric-policy schema. |
| R08 TargetHIR facade | **current** | `target_hir.spl` + overlay/region_slot/constraints/counters owners. |
| R09 MIR symbol writes still allocate in live table | **current** | header of `mir_target_hir_symbol_writes.spl`. |
| R10 syntax reference | **current** | — |
| R11 arrow update parity gap | **partial** | HIR `arrow_update` flag + `E-ARROW-UPDATE-MISMATCH`; keep assignment as the baseline form. |
| `@simd` reconciled meaning | **decided 2026-11-30 (owner); classifier pending TL1-H** | one MIR tier label only. |
| `gpu.tiles` / `gpu.fragment` / `gpu.pipeline` recognition | **missing** | `gpu_intrinsics.spl` has no tile identity. |
| `gpu.gemm` easy form | **partial** | `std.gc_async_mut.gpu.tile.gemm` with explicit executor. |
| CPU reference oracle (TL1) | **done for GEMM** | `processing_tile_gemm_cpu_execute`, 8 unit cases. |
| Device execution evidence (TL2) | **partial** | CUDA sync executor + Vulkan ring GEMM in tree; GB10/Linux receipts under `doc/03_plan/evidence/`. |
| TileLang adapter | **missing** | — |
| CUTLASS operator adapter | **partial** | offline `build_simple_cutlass_aot.shs` (Linux AArch64 only) + receipts; no Simple-side adapter or typed SFFI binding. |
| CuTe adapter | **missing** | one AOT receipt (`cute_ordered_tile_aot_aarch64_2026-11-30.sdn`), no Simple code. |
| Pipeline slot verifier, layouts, LSP schedule view (TL1/TL4) | **missing** | — |

The §17 file map and §18 phases carry inline callouts with the same findings. Lanes, dependencies, and the TDD spec names are in the companion plan.

---

## 24. Candidate update on 2026-12-01

The 2026-11-30 audit above describes its pinned source. The subsequent
`release/1.0.0` candidate has these additional implementation and
qualification facts.

| Contract area | Current candidate | Qualification still required |
|---|---|---|
| Portable authoring | Typed HIR resolves the declared `tiles` and `pipeline` domains in a supported cooperative region. The dense two-slot form submits `gemm_region_two_slot_ready` to the existing Ready owner and preserves declared defaults and output geometry. | Run the authored LLVM and selected-profile fixtures. Wider pipeline, fragment and effect coverage remains in the original delivery phases. |
| Provider selection | The existing Processing profile selects CPU, CUDA, or Vulkan. The explicit required-AOT variation and producer-specific offline artifacts use existing admission and resource owners. | Qualify installation and signed activation for each advertised producer, operation, and target. |
| Device proofs and throughput | GB10 ran the prepared GEMM comparator and exact command witness. The prepared fused 128³, 256³, and 1024³ routes beat their measured peers. | Close the strict plain 256³ and fused 257×769×511 timing gaps and run the native SSpec itself. |
| Numeric requirements | Prepared integral timing and ordered FP32 conformance have distinct admission and evidence. One observed cuBLASLt odd fused realization maps certain NaNs to zero. | Preserve the ordered ReLU NaN class on every route that advertises the ordered contract. |
| Selection and Tile residency | The common Ready result carries measured scan, Tile and intermediate transfers for the implemented native copied and resident paths. | Run the current signed Vulkan copy and resident cutback fixtures from the checked source projection. |

[Shared delivery and signed replay](../../03_plan/dataframe_tile_processing_delivery.md)
and [executable performance spec manual](../../06_spec/05_perf/processing/cuda_tile_library_parity_spec.md)
carry route-specific evidence and remaining gates.
