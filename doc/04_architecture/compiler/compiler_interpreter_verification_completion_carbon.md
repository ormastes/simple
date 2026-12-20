# Carbon Architecture v1 — Compiler & Interpreter Verification Completion (`release/1.0.0`)

**Status:** Active Carbon Architecture (`release/1.0.0` @ `87a02954c012`)
**Source Decision Plan:** [plan8_compiler_interpreter_verification_completion_2026-12-14.md](../../03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md)
**Carbon Review & Replan:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](../../03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)
**Carbon Detail Design:** [compiler_interpreter_verification_completion_carbon_2026-12-14.md](../../05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md)

---

## 1. Layered Verification & Assurance Architecture

```mermaid
flowchart TD
  subgraph S["Layer 1: Normative Contracts & Canonical Owners"]
    CONTRACTS["FE-01..06 / HIR-01 / TY-01..05 / EF-01..02 / BOR-01..30 / MIR-01..10 / OPT-01..10 / CG-01..18 / INT / RT / CACHE"]
    OWNERS["src/compiler/{10..99} + src/lib/nogc_sync_mut/ptr + src/runtime"]
  end

  subgraph E["Layer 2: Dual-Lane Execution & Differential Oracles"]
    P3["Admitted P3 (rc.75 native-build) -> Standalone Native Probes + Opt-Level Parity + C ABI Harnesses"]
    P1["P1 Seed Diagnostic Runner -> Executable SSpec Unit / Integration / System Suites"]
    DIFF["engine_differential_runner.spl -> Independent Oracle + Pairwise Engine Comparison (Zero Silent Fallback)"]
  end

  subgraph F["Layer 3: Independent Formal Evidence (Zero Normal-Build Overhead)"]
    LEAN["44 Existing Lean 4.30.0 Packages (src/verification/*) + #print axioms (0 sorryAx) + Mutant Rejection"]
    TLA["12 Bounded TLA+ Models (spec/tla/*.tla/.cfg) + Guard Mutants + TlaActionMappingV1 Trace Replay"]
    FV2["ScenarioPropertyRegistryV1 + evaluate_property_binding_v1 + 8-Input Freshness Digest"]
  end

  subgraph G["Layer 4: Carbon Packaging, Sealing & Tracking Gates"]
    PACKS["16 Carbon Packs (build-carbon-libs.shs --check-versions) + CRC32/.csm Seals"]
    TRACK["Honest Tracking v2 Closure (bug-db-shard.shs + check-bug-close-evidence.shs + 0 _spec.spl in doc/06_spec)"]
  end

  CONTRACTS --> OWNERS
  OWNERS --> P3
  OWNERS --> P1
  P3 --> DIFF
  P1 --> DIFF
  OWNERS --> LEAN
  OWNERS --> TLA
  DIFF --> FV2
  LEAN --> FV2
  TLA --> FV2
  FV2 --> PACKS
  PACKS --> TRACK
```

---

## 2. Core Architectural Invariants

1. **Short, Synchronous, Non-Retaining Borrow Preservation:** No lifetime parameters or automatic loan widening. Unique, shared, weak, owned lease, and call-scoped runtime pin mechanisms stay orthogonal (`55.borrow` + `35.semantics/param_effects` + `std.nogc_sync_mut.ptr`).
2. **Zero Normal-Build Verification Overhead:** Lean 4, TLA+/TLC, `model_registry.spl`, `mutation_check_harness.spl`, and `ScenarioPropertyRegistryV1` remain isolated in `src/app/verify`, `src/compiler/90.tools/verify`, `src/lib/nogc_sync_mut/spec/property_link.spl`, `src/verification`, and `spec/tla`. Ordinary `compile`/`native-build` invocations load none of them.
3. **Truthful Producer & Mode Attribution:** Every receipt records exact `producer_phase` (`P1-seed-interp`, `P3-llvm-aot`, `P3-llvm-aot-opt`, `Lean-4.30.0`, `TLA-Replay`, or `P4-artifact-pending`), binary SHA-256, and `ToolUnavailable` when `java`/`tla2tools.jar` is absent.
4. **Canonical Extension Over Duplication:** Extend the 44 `src/verification/*` packages, 4 existing `spec/tla/*` models, `ScenarioPropertyRegistryV1`, and `test/01_unit/compiler/*` / `test/02_integration/compiler/*` rather than creating parallel verification frameworks or duplicate DB fields.
5. **Carbon Pack & Seal Discipline:** Any `pub` surface edit in `src/lib/*` or `src/compiler/*` bumps `config/build/carbon_lib_packs.sdn` and re-seals CRC32; every closed bug shard carries two distinct `*_spec.spl` files and `.csm` seal.
