# Simple — Slim Frontend, Extensible Backends and Verification-Native Architecture
**Consolidated architecture, design and implementation plan** | 2026-11-30 | Status: proposed for review
**Scope:** Compiler, interpreter, loader, backend SDK, Simple Tile, TLA+, MDSOC+, SSpec, SDoctest, build runner, LSP/MCP, Caret, and verification policy. This document supersedes the *proposals* in the preceding conversation on backend extensions and deterministic architecture; it does not supersede accepted repository ADRs until reviewed.

## 1. Executive decision

Keep the compiler frontend as slim as possible. The frontend owns the language, not the collection of target technologies. Domain semantics belong in typed libraries and independently versioned domain packages; code generation, expensive domain analysis and formal verification belong in selected providers. The default build pays only for required correctness and inexpensive checks. Diagnostic builds automatically enable medium and high-cost applicable analysis, with explicit resource budgets; expensive proofs, exhaustive exploration and long campaigns run in the verification lane when necessary. Lint defaults to medium/high-cost applicable analysis rather than requiring users to discover dozens of flags.

The design has five mandatory properties:

1. Adding a backend, backend-only attribute, intrinsic or optimization does not require rebuilding the frontend executable if the existing extension contract is expressive enough.
2. Missing attributes, unsupported operations, unresolved intrinsic implementations, incompatible ABIs and missing backend packages are discovered as early as their dependencies permit; never silently generate invalid code.
3. Ordinary non-domain compilation does not load domain plugins, allocate domain metadata on every node, or execute verifier callbacks per node.
4. Simple Tile supports direct CUDA Tile IR, CUDA Tile C++, portable tile algorithms, and explicit hardware-specific operations. TileLang is one adapter, not the definition of Simple Tile.

5. TLA+ is an independently installable formal verification provider, with a Simple model DSL, implementation trace validation, counterexamples converted to SSpec and architecture decisions bound to verification evidence.

**Key distinction:** slim does not mean unchecked. Mandatory semantic and safety checks cannot be skipped in release/fast builds. Only *additional* analyses, alternative proof methods and optional diagnostics are deferred. A required expensive check must run, use valid cached evidence, or reject compilation/admission; it cannot be treated as an optional warning.

## 2. Evidence and repository reconciliation

A targeted GitHub code search on `ormastes/simple` returned matches pinned to commit `6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4`. This is not an exhaustive audit or a confirmed `release/1.0.0` checkout. The user-provided prior architecture plan is the requirements baseline.

| Located evidence | Consequence |
|---|---|
| [MDSOC completion requirements](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/02_requirements/infra/mdsoc_complete.md) describes MDSOC tests and numbered-directory migration | Extend existing capsules, manifests and dependency checking; do not invent a parallel architecture system. Historical test counts are not current verification. |
| [MDSOC+ public view requirements](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/02_requirements/app/lsp/mdsoc_public_view.md) | Reuse feature/layer views and LSP/MCP presentation. |
| [Shared diagnostic SSpec](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/06_spec/01_unit/compiler_shared/diagnostics/diagnostic_spec.md) | Extend the common diagnostic contract, not separate plugin-specific error UIs. |
| [Bootstrap recovery skill](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/.codex/skills/unstable-build-fixes/SKILL.md) discusses Phase 3/4 diagnostics after Hello World, isolated caches and immutable producer artifacts | Keep the current phase admission sequence and protect bootstrap recovery. |
| [NVFS formal verification research](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/01_research/os/nvfs/nvfs_formal_verification.md) and [external language comparison](https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/01_research/domain/simple_language_external_comparison.md) mention TLA+ | Retain prior Lean/NVFS research; TLA+ should complement, not replace it. Search did not establish working TLC integration. |
| Targeted `TileLang` search returned no hits | No conclusion about absence of Tile or CUDA infrastructure; inspect actual sources and branches before implementation. |

P0 inventory must map AST attributes, HIR/MIR nodes, SFFI, native/LLVM/WASM/GPU backends, module loader ABI, build runner caches, existing tile/SIMD libraries, verification tools, `__init__.spl` rules, architecture manifests, SDN registries and SSpec to concrete source locations on the chosen branch. Record current performance and available capabilities.

Record acceptance in the existing requirement/spec/design/bug tracking conventions and link relevant IDs rather than introducing competing databases. Measure recurring defects, escaped critical bugs, stale evidence, mutation effectiveness, replay reproducibility, agent repair attempts, verified-task cost, bootstrap time and peak memory. Do not optimize PR volume or comment count.

<!-- TODO(owner): the remainder of §2 onward arrived garbled on 2026-11-30 (paste corrupted after "All paths and APIs"); re-supply it. -->
