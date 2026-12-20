# Simple — 1,000-file slim core, library-first DSLs, pluggable frontend/backend, and self-hosted bootstrap

**Final consolidated architecture, detailed design, migration and implementation plan**  
**Date:** 2026-12-02 (Korea)  
**Repository / target:** [ormastes/simple](https://github.com/ormastes/simple), `release/1.0.0`  
**Status:** Proposed implementation baseline; not a claim of completed refactoring or measured performance.

## Reading map

- **§0–§3:** decisions, repository audit, 1,000-file budget and MDSOC architecture.
- **§4:** exact dependency tracing, concrete source cuts and link-size optimization.
- **§5–§7:** block/file switching, all 29 registered DSLs, additional domains, and verification helpers.
- **§8–§9:** packaging and actual frontend/backend pairing, LSP, shared compiler and incremental performance.
- **§10–§11:** SHS P3/P4 redesign, Debug/Spy and Release, all hosts and existing .spk distribution.
- **§12–§14:** staged refactoring, functional/closure/performance gates, definition of done and references.

## 0. Executive decision and document control

The default Simple executable shall be a **complete general-purpose language engine**, not a static collection of the whole ecosystem. It must run Simple, passive SDN and SHS without optional language packages; support AOT compilation, interpreter, JIT/hotspot, SMF loading, native linking and ordinary SSpec tests; include one host CPU backend statically; and admit optional frontend grammar, verification, domain lowering, language-service and backend providers on demand. Both Debug/Spy and Release have the same required semantic capabilities and nearly the same source composition.

**Target: at most approximately 1,000 unique compiled Simple-language source files in the default core, ultimately a gate of 1,000 per qualified host/profile.** Start with a measured baseline, drive to 1,200, then 1,000; never achieve a count by joining unrelated files, disabling checks, excluding generated sources, moving essential code into a required sidecar without accounting for it, or replacing the working implementation with stubs. The reported 1,700 files is the user's observed build, not a verified closure of this exact branch. A reduction from 1,700 to 1,000 would be 41.2%, not a claim of an achieved reduction in executable bytes or build time.

### 0.1 Decisions

| ID | Binding design decision |
|---|---|
| SC-01 | Default built-in language services are Simple (including ordinary SimpleScript profile where semantics match), passive SDN, and SHS shell grammar/execution. SHS is the explicit mandatory third service; this revises the Dec 1 plan's two-built-in-grammar rule, not its optional-domain architecture. |
| SC-02 | Library-first DSL: ordinary Simple and SDN syntax, imported types, functions, attributes, macros and callbacks first. A verification helper when additional rules are necessary. A distinct parser only when preserving actual foreign syntax. |
| SC-03 | A named `alias{...}` block and a registered file extension are two containers for the same source profile/entry contract; they must round-trip and agree semantically. Normal Simple code also remains usable without a block. |
| SC-04 | Parser, verifier, lowering, tooling, backend and runtime library are independent roles, not mandatory separate binaries. A library with passive SDN rules may have **no executable plugin** at all. |
| SC-05 | Core correctness remains mandatory; selected domain and backend legality checks cannot be skipped in release, low-memory, quick, incremental, interpreter or JIT modes. Optional costly diagnostics/formal analysis remain explicit and budgeted. |
| SC-06 | Host backend is static in default Debug/Spy and Release. Non-host backend implementations, non-host target-specific validation, heavy domain parsing and tools stay out of the core closure. Generic target facts and language rules remain. |
| SC-07 | Reuse `SessionBlockCatalog`, `BlockDefinition`, `BackendPortV1`, existing V1 backend ABI, target preflight, package registry and loader. Add only versioned missing operations, not another registry or a separate language implementation per tool. |
| SC-08 | Core/CLI/compiler/interpreter/loader/test remain available offline. Optional UI, office, browser, editor, MCP, project administration, rich reports and specialized test tooling are independently installed/selected. Keep public command compatibility via thin dispatch; default absence is explicit. |
| SC-09 | One canonical composition manifest and source graph for debug/release. Select actual host, kernel and linker implementation explicitly; use file-based incremental workers by default, keeping phased HIR/MIR as a supported alternative. Compile granularity is not a link composition. |
| SC-10 | Require real closure, symbol and load receipts, minimum product smoke/negative tests, measured cost, protected bootstrap permission and cross-host evidence. No fabricated admission, seed fallback relabeling or silent dependency deletion. |

### 0.2 Inputs and scope

This plan consolidates the prior **Simple DSL, Frontend, LSP, and Backend Plugin Architecture** (2026-12-01), **Simple — Minimal binaries, fast startup, low runtime memory and measured execution performance** (2026-12-01), and **Simple slim frontend/domain backend DSL extension and deterministic verification** (updated 2026-12-01). Preserve the earlier architecture requirements unless explicitly refined here. It adds source-closure reduction for the product compiler, a per-domain grammar/verification split, block-to-file switching, frontend/backend packaging, P3/P4 SHS script integration, and executable acceptance criteria. It does not supersede the separate application-size, JIT/loader, formal verification, or registry implementation contracts; they are integrated through the owners identified below.

Source observations are from release-branch snapshot `c8546cb04bd272aed0719d058b2072114ac8fb9a`; branch head was additionally observed at `769c0425d5b94db495241a12543ab2516dde833e` (merge #13666, attributed file-worker profiling). Do not treat the earlier frozen tree as a continually updated inventory. Before a migration PR, pin that PR's exact source identity and rerun the census. No compiler build, binary link map or runtime measurements executed for this architecture review. All new budgets, schemas, layouts, API examples and implementation changes below are proposals unless individually identified as existing.

---

## 1. Repository audit: what is already present and what is still wrong

| Inspected owner | Current situation | Refactor requirement |
|---|---|---|
| `src/compositions/backends_host_only/plugins/backend_registry/full_static_backend_registry.spl` | Host-only overlay resolves the registry ahead of the full plugin tree; admits host-only mode and disables CUDA static composition. | Keep this seam, generate the selected host table from one composition manifest. Prove link closure; this overlay alone cannot prune all optional frontend/domain/tool imports. |
| `scripts/bootstrap/build-phase3-phase4.shs` | Canonical shared POSIX-compatible SHS script; defaults one-binary P3/P4; selects K1 overlay, CUDA-disabled, host-only, compiler/app/lib/os roots and entry closure. | Keep exact source authority, atomic outputs and stage gates. Add composition-specific entry roots, prebuild closure check and postlink verification. |
| `src/app/cli/bootstrap_main.spl` | Self-host build entry directly imports driver, workers, parse shard, source authority, cache/SCV, native output helpers. Comment explains why a previous lazy driver import was unresolved. | Required bootstrap mechanisms must stay available. Do not mechanically convert imports to lazy when a provider/export has not been implemented. |
| `src/app/cli/main.spl`, `_CliMain/main_and_help.spl` | Full CLI uses static imports for browser, office, IDE, play, UI, T32, JJ, statistics, architecture tools, DevHub, OS commands, test daemons and many other routes. Some other routes already use lazy imports. | Separate core command dispatch from optional implementation imports. Ship real provider/standalone tools and ABI/command tests before switching callers. |
| `src/compiler/00.common/extension_sdk/{dsl_profile_catalog,provider_manifest,target_preflight}.spl` | Catalog, manifest and preflight seams exist. | Descriptor-driven dispatch, selected provider only; do not introduce competing registry. |
| `src/compiler/15.blocks/blocks/{session_catalog,definition,registry,default_composition}.spl` | Session/definition and legacy/builtin paths exist; many implementations still reside in compiler. | Built-in defaults only Simple/SDN/SHS services and generic interfaces; external optional compatibility profiles. |
| `src/compiler/10.frontend/core/region_kinds.spl`, `frontend.spl`, `treesitter/outline_lexer.spl` | Dec 2 M7 inventory reports consolidation into catalog and outline consumer; parser tables/compatibility still need full admission proof. | Preserve generic framing; remove implementation imports and per-domain special cases; lazy descriptor-only discovery. |
| `src/compiler/35.semantics/gpu_checker.spl`, `simd_check.spl`; `30.types/simd_capabilities.spl`, `simd_platform.spl` | Backend-aware and vector-specific source remains under core. | Separate generic vector rules and core effects from GPU/ISA/target-specific legality. Host baseline can depend on selected host facts; optional GPU checks belong to its provider. |
| `src/compiler/15.blocks/blocks/builtin_blocks_*.spl`; `10.frontend/domain/*` | Foreign block and domain implementations remain; M3/M4/M5/M7 migration slices under development. | Library-first classification in §6, move selected implementations to owner packages, qualify compatibility paths. |
| `src/compiler/00.common/backend_plugin/*`; `BackendPortV1`; existing C ABI | Source contracts and descriptor/pairing progress. Prior plan reported weaker synthetic descriptor projections and opt-in actual descriptor checks; newer M6 work partially addresses them. | Use actual loaded descriptor; separate host and emission target; verify versioned frontend and backend pairing; preserve existing ABI. |
| `src/compiler/80.driver/driver_entry_closure_core.spl`, `driver_build/native_entry_closure_owner.spl` | Existing closure machinery. | Add a cheap typed reason ledger and canonical composition selection here, not another independent closure finder. |
| `src/compiler/70.backend/linker/elf/section_gc.spl` | Existing section reachability machinery. | Reuse it; qualify Mach-O, COFF, SMF and alternate linker retention parity. |
| `doc/08_tracking/bug/bootstrap_unit_slowdown_cache_explosion_2026-12-02.md` | Historical live report of repetitive import/HIR fallback, queue scans, peak memory and reverse-reference rebuilds at hundreds of compiled objects. | Closure pruning must cooperate with interface-only HIR, incremental worker receipts and cache fixes; avoid repeated global closure walks. |
| `doc/08_tracking/bug/bootstrap_debug_spy_and_release_perf_2026-12-02.md` | Historical 4,207-module CLI inventory, ~2,600+ user object link configuration, frontend-dominated work, codegen and link hot paths. | Do not confuse inventory, discovered closure, compiled files and linked objects. Re-measure comparable Debug/Release profiles. |

The existing DSL plan is not finished: its `.spipe/dsl-frontend-backend-plugin/state.md` records M0 partial, M1/M6/M7 in progress and M8 open, with source inventory/contract progress but final runtime and closure evidence still pending. The December 2 M7 inventory reports one profile table and several metadata/parser/outline consumers migrated. That is useful groundwork, not proof that optional code is excluded from the produced executable. Likewise a backend provider file on disk does not prove it is installed or works.

### 1.1 Source inventory versus product closure

Counting tracked `.spl` files under major compiler phases at the inspected snapshot gives:

| Subsystem directory | Source files |
|---|---:|
| 00.common | 243 |
| 10.frontend | 229 |
| 15.blocks | 42 |
| 20.hir | 140 |
| 25.traits | 11 |
| 30.types | 73 |
| 35.semantics | 242 |
| 50.mir | 199 |
| 55.borrow | 17 |
| 60.mir_opt | 99 |
| 70.backend | 473 |
| 80.driver | 505 |
| 85.mdsoc | 162 |
| 90.tools | 328 |
| 95.interp | 22 |
| 99.loader | 88 |
| **Total in listed phase directories** | **2,873** |

Reproduce with `git ls-tree -r --name-only <revision> src/compiler` grouped by path for `.spl`. This is an inventory of tracked files, including implementation variants and inactive/optional sources; not the default closure, not a count of LOC or retained symbols. The total excludes other compiler subdirectories, CLI, stdlib, OS, runtime C/assembly and plugin trees.

---

## 2. Define the complete default product and its budgets

### 2.1 Required behavior, not optional add-ons

The core product shall operate without any optional domain/artifact provider package installed:

- `simple --help`, `--version`, basic CLI, ordinary script and REPL, argv, diagnostics.
- Ordinary Simple full grammar, types, generics, traits, effects, safety, macros, generic AOP/DI machinery, module loading, imports, re-exports, generic region admission; no scripting-only subset of the language.
- Passive SDN parse, validation primitives/serialization, manifests, ordinary SDN workflows.
- SHS run and shell semantics, pipelines, quoting, exit status, redirection, environment handling, script arguments and native process/IO abstractions. SHS can run bootstrap workflows using the declared host facilities. If compiled SHS-to-host artifacts are supported today, preserve that route; if not, qualify a shared SHS AST/IR lowering route separately rather than claiming it already exists. SDN is data: compilation means validated data/artifact materialization, not silently executing arbitrary data.
- Self-host native AOT compiler, normal project/module invocation with incremental cache, workers and source authority. Host backend code statically linked; selected external toolchain/runtime dependencies reported honestly.
- Interpreter, JIT/hotspot and loader (SMF/native, as supported), shared semantic and execution infrastructure; prebuilt artifacts actually execute. Host JIT codegen remains available offline without optional target plugins; disclose necessary shipped/system toolchain/runtime.
- Standard test entry, discovery of project-selected specs, SSpec assertion/report/isolation, correct failure exit. Test executable can be independently distributed too, but the default test route cannot require an optional domain pack.
- Generic plugin discovery/admission, dynamic load (host native format or admitted SMF), explicit static composition for specialized hosts, library-backed validators, selection of optional targets and clear unsupported diagnostics.

Not required statically in the core: browser, office, full GUI/TUI frameworks, IDE, Caret, MCP/LSP servers, rich debugger UI, distributed orchestration, application suites, optional code analysis engines, optional DSLs, non-host machine emitters, every VM/emulator or kernel implementation, all runtime library source files, or every test fixture. Retain existing commands and package compatibility via a thin route with an actionable provider-required diagnostic, or an installed tool; do not silently substitute a different command.

### 2.2 Engineering budget — 1,000 unique Simple sources

These are allocation targets after refactoring, **not measured current closure counts**. Assign each canonical file to exactly one owner; common dependencies counted once. Compare both profiles separately, do not sum debug and release. Include generated Simple sources in a separate column and in the total. The base allocation is:

| Ownership bucket | Target |
|---|---:|
| Simple lexer/parser/Core AST/source | 115 |
| Passive SDN | 20 |
| SHS grammar/evaluator/core shell | 40 |
| HIR/lowering | 85 |
| Types/traits/inference | 85 |
| Core semantics/effects/safety/borrow | 90 |
| Generic macro/AOP/DI/attribute machinery | 40 |
| MIR/lowering | 95 |
| Core MIR optimization | 45 |
| Selected host codegen + JIT lowering adapters | 65 |
| Native linker and selected object formats | 45 |
| Interpreter / JIT runtime coordination / hotspot | 50 |
| SMF/native loader and dynamic linking | 35 |
| Driver/cache/SCV/parallel workers | 65 |
| Generic profile/provider/wire contracts and admission | 20 |
| SSpec + test execution | 25 |
| Core CLI/startup | 15 |
| Essential stdlib/runtime bindings and shared support | 65 |
| **Total target** | **1,000** |

The last bucket is essential dependencies not assigned above, not the entire installed stdlib. C, assembly, generated runtime stubs, third-party static archives and external dylibs are measured independently and included in full deployment size, so moving 200 `.spl` files into a giant generated C object is not success. Host architecture variations may require a temporary ratchet exception with owner, rationale, expiry and next measurement. Debug/Spy-specific sources get a temporary budget of at most +30 over the same base until they are reduced or absorbed into the 1,000-file target; report actual common and delta sources. Platform differences and provider-using builds get their own rows, not exemptions for domain-free default.

### 2.3 Product profiles

| Profile | Meaning |
|---|---|
| `core-release` | Complete default features, host static K1, optimized, no Spy/XRay instrumentation; optional packages separate. |
| `core-spy` | Same semantics and selected host backend, debug info and Spy/XRay on qualified hosts; debug support provider variants separate. |
| `core-debug-plain` | Same semantics on unsupported Spy hosts, no false instrumented claim; debug info without Spy. |
| `bootstrap-min` | Transitional bootstrap capsule with only required producer operations, not the shipped complete `simple`; do not conflate its count or status with full core. |
| `specialized-static` | Explicit additional providers statically linked for offline/freestanding/single-binary use; self-describing manifest and separate budget. |
| `full-package` | Complete core plus selected optional packages distributed together but not statically compiled into `simple`. |
| `user-app-min` | Ordinary emitted applications (empty main/Hello/argv) use exact demanded runtime closure, not the compiler's own closure. |

### 2.4 Proposed size and timing targets

Measure rather than predict absolute executable size from source count. Initial release core executable budget 15–30 MiB and stretch 8–15 MiB (if the selected LLVM/toolchain is external); Debug/Spy 25–60 MiB excluding detached symbol artifacts, stretch 15–30 MiB. These are provisional budgets, not measured guarantees; statically linked LLVM or other third-party code may change the budget materially. Record executable, loader dependencies, required runtime/toolchain, optional packs and debug symbols separately and total shipped bytes. On each native host, compare p50/p95 startup for version, empty source, Hello, compile, SMF load, test, SHS and first provider use; target no regression while shrinking, stretch warm `--version` 2–5 ms and empty script 10 ms where achievable. Do not enforce universal millisecond numbers across platforms without reference hardware; initial baseline reduction and correctness gates govern promotion.

---

## 3. Target architecture and MDSOC ownership

```mermaid
flowchart TD
    CLI["Core CLI / Stage-0"] --> S["Shared language session"]
    S --> L["Simple, SDN, SHS services"]
    S --> X["Profiles and selected providers"]
    X --> V["Rules / verification / optional grammar"]
    L --> C["Core semantics and HIR/MIR"]
    V --> C
    C --> E["Interpreter, JIT, AOT, loader"]
    E --> H["Static host backend / linker"]
    E --> B["Selected optional backend"]
    S --> T["SSpec test execution"]
    LS["LSP/MCP/tool processes"] --> S
```

The diagram is about ownership, not one shared mandatory daemon or one library per box. Share immutable source and semantic contracts across the compiler, interpreter, loader, test runner, and LSP. Store implementation-independent domain attachments rather than per-DSL AST variants. Use an existing work/session lifecycle; do not make an optional provider initialize merely because its manifest is installed.

### 3.1 Concern separation

| Owner | Owns | Forbidden coupling |
|---|---|---|
| Core source/front end | Simple lex/parse, source spans, generated AST/semantic representation, generic attribute/macro capture, profiles, passive SDN and SHS service routing | Import of domain implementation or optional target implementation |
| Core semantics | Types/traits, ordinary name resolution, safe array/ownership/effect and structural IR rules | Target-specific legality shortcuts, per-domain hardcoded tag lists |
| Domain library | Typed APIs, runtime behavior, macros, optional attachment metadata | Compiler internals, choosing a target backend |
| Verification helper | Domain-specific typed rules, bounded fact queries, diagnostics, obligations, required validation | Replacing core checks, unbounded synchronous callbacks in hot path |
| Grammar provider | Foreign syntax, capture/framing, normalized parsed representation | Redefining normal Simple grammar, choosing backend |
| Domain lowering | Domain IR or ordinary Simple expansion, domain-specific optimizer and translation evidence | Coupling to one vendor unless explicitly selected capability |
| Backend provider | Target capabilities, target legality, lowering/codegen, artifact validation | Parser extension side effects; linking every backend to discover it |
| Execution/loader | Verified runtime contracts, versioned host/target admission, buffer ownership and execution frames | Treating compiled modules as authorized merely because file suffix matches |
| Tool adapter | LSP, MCP, application routes, test/report frontends | Duplicate parsers/rules or retaining unrelated applications in core static graph |

MDSOC allowed-import rules should be generated from existing concern manifests and composition policy, with narrow typed boundary exceptions reviewed as executable architecture decisions (EADR). One owner per implementation. Shared contracts belong to core only when needed by core; optional domain IR types and validators remain with their domain. Do not move ten heavy validators into `00.common` to satisfy a path-based linter.

### 3.2 Target source tree (logical, respect current numbered roots)

- Keep `src/compiler/10.frontend`, `15.blocks`, `20.hir`, `30.types`, `35.semantics`, `50.mir`, `70.backend`, `80.driver`, etc. as existing canonical owners. Reduce cross-concern imports, not reorganize the entire repository.
- `src/compositions/`: generated thin host/core profile tables; reuse K1 and host-only overlays with manifest-selected linker/runtime facts. No copied full implementations.
- `src/lib/`: ordinary domain API libraries (current domain owners reused), not interpreter or compiler-specific import cycles.
- `src/plugins/`: optional existing backend/domain providers and their concrete package artifacts; use existing MDSOC provider naming and package registry conventions.
- `src/app/cli/`: core command router; tool-specific entry/adapters behind selected providers or standalone executables.
- `scripts/bootstrap/`: existing protected SHS orchestrators; manifest authority and receipts, not a second source-closure algorithm.
- `test/`, `doc/`: behavioral contracts, closure rules, measurement evidence and ownership.

No new root folders or duplicate package manager. Preserve the repo's protected directory and bootstrap policy.

## 4. Source closure and binary-size refactoring

### 4.1 First prove exactly what the 1,700 files are

Use the existing `NativeEntryClosureBindingV1` and `NativeEntryClosureSelectionV1` (driver/build closure owners). They already bind immutable source revision/commit/tree/inventory, ordered roots, entry, policy and producer identity, selected file identities and digests. Extend the authoritative result with an optional diagnostic attribution sidecar, rather than a second source resolver. Preserve source authority even when a checkout changes concurrently.

Build receipt columns are deliberately noninterchangeable:

| Count/measurement | Definition |
|---|---|
| Inventory | All eligible/discovered source candidates under declared resolver roots |
| Selected source closure | Unique canonical source identities reached by resolved imports, re-exports, required init, generated/macro/registration edges and platform/composition policy |
| Parsed | Unique bodies read/parsed this invocation; count interface-only reads and repetitions separately |
| HIR/MIR | Unique modules lowered, reused, regenerated; count generic instantiations separately |
| Compiled source | Unique sources whose selected definitions contribute to product code generation (including those restored from cache); separately record fresh compilations and cache hits |
| Object emission | Objects, archive members and generated C/assembly; shared-object build separate |
| Link submission | Ordered actual object/archive/library inputs passed to selected linker |
| Retained closure | Live objects/sections/symbols after actual linker retention and GC, attributable to source where known; account for stripped debug info |
| Init/load closure | Initializers executed, DSO imports, provider load events, required libraries and resources before first useful result |
| Deployment | File bytes, executable mapped segments, required libraries/runtime/toolchain, optional packs and debug symbols separately |

The 1,000-file gate applies to selected product sources compiled or restored to make code-bearing artifacts for the core executable and **all mandatory product-owned static or shared implementation components**. Publish selected interface-only source count too; a driver compiling unnecessary sources then discarding them at link time has not met the reduction goal. The mandatory shared closure is included to prevent shifting required code to a sidecar to game the budget. Count canonical physical source identities once and report generated source count, object count and source byte count separately. Do not count consumer user project sources as part of the compiler product.

### 4.2 Reason graph and ranking

Extend existing closure machinery in `driver_entry_closure_core.spl`, `native_entry_closure_owner.spl` and entry receipts. The ordinary build obtains the same inexpensive authoritative closure it needs anyway; detailed explanation is opt-in or CI evidence.

Illustrative logical record:

```sdn
schema: "simple.core-closure-attribution/v1"
source_revision: "<bound-revision>"
composition_id: "core-host-v1"
profile: "core-release"
host: "<actual-host-triple>"
producer_digest: "<digest>"
entry: "src/app/cli/main.spl"
source_authority_digest: "<digest>"
root_reason: "product-entry"
edges:
    - from: "app.cli.main"
      to: "app.cli.core_dispatch"
      kind: "resolved_import"
      symbol: "dispatch"
    - from: "app.cli.core_dispatch"
      to: "compiler.driver.host_build"
      kind: "required_command"
counts:
    selected_source: 0 # example placeholder; missing/unknown NEVER passes
    compiled_or_restored_source: 0
```

In real receipts include per-source digest, owner category, path, resolved symbols, edge span and condition, whether generated/required, reason code and explicit unknown status. The example is not an existing schema or measurement. Extend existing receipt writer, sidecar producer and checker; avoid serializing the whole graph for every worker batch.

Reason types include entry, import, re-export, generic instance, macro expansion, AOP/DI generated edge, mandatory initializer, runtime binding, registration/export root, callback/reflection retention, selected host capability, optional-tool leakage, domain leakage, conservative/unresolved. Unknown reasons are investigated, not declared removable.

Algorithm for an optimization report:

1. Collapse strongly connected import components; retain typed edge origins and root groups.
2. Mark the default transitive closure using resolved imports and root requirements, with platform/config predicates applied by the actual composition.
3. Rank suspected optional groups by *exclusive marginal* removal: compute reachable sets with and without a proposed optional root/edge cut; SCC dominance is a useful fast estimate. Do not sum overlapping transitive closures.
4. For each group report unique files, source bytes, parse/HIR/MIR/cache time and final retained sections; include compile time measured per attributable file or explicitly grouped work unit (not guessed from progress counters).
5. Only refactor after verifying which core features still use the removed common leaves. Re-run actual build/test/link receipt after every slice; keep independently useful changes.
6. Maintain one top-20 attribution report, with baseline, previous and current rows, evidence and a regression owner.

### 4.3 Specific dependency cuts, in recommended order

| Priority | Existing owner / expansion point | Refactor and verification |
|---|---|---|
| 1 | `app.cli._CliMain.main_and_help`, `args_and_os_commands` | Split Stage-0 help/version/arg parse and ordinary run/compile/test/SHS commands from browser/GUI/office/IDE/play/T32/devhub/OS/QEMU/architecture/stats/update/lock/tooling. Reuse command registry dispatch and existing startup provider routes; ship the real implementations as installed tools/providers with identical argv, stdout/stderr and exit semantics. |
| 1 | `app.io.cli_commands`, `_CliCommands/run_commands`, `handler_commands` | Narrow runtime (source/code/repl/loader) and test entry facades from formatting, lint/fix, watch and daemon routes. Keep ordinary test core static; optional report/distributed features separate. |
| 1 | `app.io.cli_compile`, `_CliCompile/compile_targets` | Separate normal host compile and output from concrete CUDA/OpenCL/VHDL/C/SimpleOS/foreign producers. Dispatch target preflight and artifact-role interfaces, not all implementation imports. |
| 1 | `15.blocks/blocks/default_composition.spl`, `registry.spl`, re-export shims | Remove eager optional math/shell-markdown/regex/JSON implementations (SHS core is separately selected); SQL/UI lazy adapters still need closure evidence. Generic catalog/definition remain. Install exact provider for requested profile; explicit legacy compatibility package. |
| 1 | `35.semantics/gpu_checker.spl`, SIMD capabilities/platform | Extract GPU-specific checks and facts; keep generic shape/ownership/vector legality and selected host capability where truly mandatory. Domain-free compile must not import GPU target analysis. |
| 1 | `80.driver/driver_types.spl` | Audit `VhdlHardwareMetadataFlatRow`, broad TreeSitter and backend-specific fields: replace domain-specific context with versioned provider-owned attachments, while preserving all common source/safety/cache contracts. |
| 2 | `driver_aot_native_output.spl` (historically ~110 direct imports) | Split normal AOT/link orchestration from selected shared-output packaging, runtime-stdlib SMF grouping and advanced diagnostic routes; maintain real initialization and native link receipts. |
| 2 | `70.backend` and host composition overlays | Select actual host CPU codegen/JIT and target format, not all ISA/object writer implementations. Keep generic object/fact contracts and any selected format needed by the host. Non-host implementations packaged. |
| 2 | Broad stdlib/runtime facade imports | Use narrow required leaf imports, retain public facade compatibility outside default entry closure; avoid duplicate runtime implementations and broken re-export resolution. |
| 2 | Driver cache, unit workers, generated AST/HIR codecs | Reuse interface-only HIR, identity keys, flat cache scans, per-unit receipts and proper HIR dependency tracking. Remove repeated scans, full context builds and global cache saves in unit workers, not correctness data. |
| 3 | Global init, code generation and linker | Retain mandatory init order and observable semantics; remove unintended registration roots; qualify archive extraction, section GC and symbol-level pruning. |

**Do not equate `use lazy` with binary exclusion.** At the inspected revision `driver_entry_closure_core.spl` handles `export use` and named lazy imports such as `use lazy M.{a,b}` as static closure edges. A prior bootstrap comment also records unresolved driver symbols when the corresponding dynamic provider was absent. Add the real provider/entry interface and tested artifact first, then replace the resolved dependency edge. Re-exporting an entire optional module from a core façade also retains it even when no command executes.

Resolver roots are not selected dependencies. Do not remove `src/os` indiscriminately: the existing bootstrap provider load path can require `os.smf.provider_loader`. Keep that leaf visible and prove required inclusion; do not pull the SimpleOS kernel, UI, QEMU app and OS-management commands into every default CLI. Historical façade narrowing reports (134→30 source opens, CLI util 183→61, help 203→81) show the direction is worthwhile, not a measured reduction of this product. Historical 813-file Phase2→3 Windows closure was an incomplete build, not the full feature target.

For regular users, `simple check`/basic lint retains the ordinary, low-cost language checks. Optional lint engines and repository administration remain separate. Preserve simple command names via existing `app.cli.command_registry.spl`; static dispatch handles built-ins, explicit installed tool commands use a typed route. High-level help enumerates small metadata, not optional application initializers. Missing optional tools return explicit installation guidance and nonzero status; compatibility distribution includes the broader package set.

### 4.4 Link-level optimization and host selection

Use the existing `scripts/check/{produce,check}-native-link-attribution.shs` schema `simple.native-link-attribution/v1` and `driver_build/native_link_receipt_v1.spl`. Bind binary digest/size, ordered link inputs/options, toolchain/runtime, raw link map, removed sections, exports, init and DSO closure, and the reason ledger. Map source → object member → retained sections. Attribute actual compiled/retained data, not symbol-name guesses alone.

- ELF: existing `elf/section_gc.spl` mark/worklist logic, compatible platform toolchain flags and LLD archive extraction/Map/cref/why-extract diagnostics where supported.
- Mach-O: actual ld64/compatible linker dead stripping plus load/initializer map; preserve unwind, dyld, security and signing requirements.
- PE/COFF: supported linker elimination/COMDAT and actual map/import reports; retain CRT, TLS, unwind, CFG and exported symbols.
- SMF/SimpleOS: reuse native/SMF linkage and actual loader roots; verify retained dependency/export/section relations.
- All: function/data sections where supported, only required export roots and registration tables, controlled archive extraction instead of broad whole-archive. Required TLS, global initialization, constructors, reflection/callbacks, exception/unwind, Spy tables and safety checks may not be discarded.

Enable costly whole-program optimization, LTO, ICF/layout tuning and hot/cold placement only after actual feature and ABI tests; preserve debug/Spy identification. Profile builds and test loader correctness. Eager initialization is not equivalent to eager linking: module init roots need proof, and moving a legitimate effect from before main to after main is not an optimization unless semantics permit it. Optional providers initialize on admission/first demand, with session lifetime and rollback.

Core source count and artifact bytes can improve differently. Source closure reduction helps build time; section and archive GC helps retained size but cannot recover already-wasted parse/codegen. Evaluate both. Keep the prior application-size fixtures separately: empty main, Hello, argv consume, argv greeting, each direct artifact with exact bytes/exit and runtime closure. A tiny emitted Hello executable is not the size of the compiler itself.

---

## 5. DSL use and source-profile contract

### 5.1 Mechanism ladder: library first

Select the least powerful mechanism that preserves the required authoring semantics.

| Design class | Needs foreign parser? | Implementation | Deployment |
|---|---|---|---|
| L0: ordinary library | No | Types/traits/functions, runtime checks as appropriate | Pure Simple source or existing package artifact |
| L1: typed library + macro | No | Explicit imported macros, attributes, symbolic capture restricted to accepted Simple AST | Same library; no executable plugin required |
| V1: declarative verification | No | Passive SDN rules bound to resolved declarations/calls/attributes; bounded rule evaluation | Library + metadata/rules |
| V2: typed semantic verification helper | No | Typed facts/AST attachment checks, optional lowering/capture, domain diagnostics; Simple parser unchanged | Compiled Simple callback/source provider, SMF, native shared library or selected static helper |
| P: native foreign syntax | Yes | A separate grammar and framing/entry provider, optional separate semantic helper | Optional profile/provider artifact (except built-in SHS/SDN) |
| B: specialized backend | Independent | Capability probe, target checks, lowered domain IR, emission, artifact validity | Static if selected host default; otherwise optional backend package |

These design labels complement the existing E0–E4 extension mechanism catalog, not replace it. A V2 typed verifier may be a pure Simple function in a build-time provider artifact; not all verifiers must be dynamic libraries. A foreign parser need not contain target codegen; a backend need not have a foreign parser. A domain may expose both L1/V2 normal-Simple authoring and P native-notation profiles, sharing one semantic checker. A custom extension carrying normal Simple grammar is not automatically a separate parser.

**A foreign grammar cannot be replaced by macro expansion merely by naming the macro.** Macros operate on accepted lexer/parser input. If consumers need syntax not representable in ordinary Simple or SDN, use a selected profile with explicit grammar/capture rules and preserve the legacy form until migration parity. Do not add per-domain tokens to the core.

### 5.2 One profile, inline block and file

Profiles declare grammar kind (`simple`, `sdn`, `shs`, `provider`), grammar/version identity, supported entry rules, imported alias, external extensions, capture/framing contract, semantic roles, output IR/value/schema contract, required vs optional checks, and source-map contract. An optional domain can reuse SHS/SDN/Simple without a new parser. Examples are illustrative; exact import and source reference syntax must be reconciled with the existing language and previous plan.

```simple
# Ordinary library or macro form: no special parser.
@tile
fn kernel(a: Matrix, b: Matrix) -> Matrix:
    # Ordinary Simple code accepted by the profile.
    multiply_tiles(a, b)
```

```simple
# Explicitly imported alias for a Simple-compatible profile:
val program = tile{
    # Same Simple grammar and selected entry rule.
    multiply_tiles(a, b)
}
```

Store the inner payload in `kernel.stile` using the same declared Simple expression/suite entry; project metadata or a declared source import binds its parameter/signature contract. It does not implicitly capture caller locals. For ordinary full Simple modules use a module entry, not pretend that a full module is an expression.

```simple
# With imported sql alias selecting an actual native-SQL grammar:
val query = sql{
    SELECT name FROM users WHERE age >= :min_age
}
```

Switch to file `adult_users.sql` with the exact inner SQL, same query profile, declared parameter schema, named binds and output shape. A separate `query_builder` library can express the same query using Simple grammar and produce the same normalized query IR. Never treat raw SQL syntax outside a named foreign block or declared SQL file as a new Simple production.

### 5.3 Switch/extract/embed algorithm

The compiler/LSP share source views and source-map services from prior M2. Extend existing `parse_simple_source_view_v1`, Simple expression/suite/module entry functions, and passive SDN adapter; keep each grammar's source bytes and entry identity intact.

1. Resolve explicit imported alias or file association using project/lock and profile descriptor; freeze the catalog for the language session. No search over all implementations per token.
2. Select compatible entry rule and capture contract. An inline region produces an immutable byte slice plus path/offset/indentation map; file entry produces an identical logical source view. Do not blindly trim, dedent or rewrite Unicode/newlines.
3. The provider or existing parser captures/consumes only the selected payload. For Simple indentation, preserve physical line/column information using a bounded virtual indentation origin. Native grammars handle their own quoting, comments, delimiter nesting, escapes and multiline strings.
4. Analyze/capture typed symbols with explicit parameters or declared exported interface. Extraction identifies free variables, dependencies, relative imports, effects and entry/result type; either materialize declarations/binds or refuse extraction with explanation if semantics cannot be preserved.
5. Normalize AST/domain IR without path/offset differences; compare semantic identity, dependency graph, mandatory diagnostic codes and output. Maintain spans separately rebased to inline/file original positions. No hidden changes to variable capture, relative resource paths or macros.
6. LSP actions “Extract domain block to file” and “Embed domain file as block” generate a preview and source edits; select the matching profile, preserve original source map, aliases, references and file association. Fail if an entire module or native construct lacks a common inline entry rule.
7. Test inline → external → inline round trip, exact payload where representable, equivalent normalized result, Unicode/CRLF/comments/nesting/quoted braces, explicit capture, malformed syntax and partial editor input.

Core capture supports imported `alias{...}` via reusable region framing; no implicit `sql: raw foreign contents` syntax. For grammars in which unmatched braces inside strings/comments/raw text defeat a universal brace scanner, use a qualified grammar framing operation or documented escaping/raw fence if implemented and versioned. If a construct fundamentally cannot be embedded safely, choose file form (or approved framing contract) and diagnose the limitation. Do not claim a complete round-trip when a provider has no safe framing. Inline and file parity is required for declared shared entries, not every module-only construct.

For SHS, use ordinary `.shs` source and `sh{...}` selection of the built-in SHS profile; native shell quote/comments/heredoc decisions belong to SHS. Legacy `.ssh` suffix only if documented existing compatibility mapping explicitly admits it; avoid ambiguity with unrelated SSH files. Passive SDN files and `sdn{...}` (if registered) return data, not code. Ordinary `.spl/.simple/.sscript` use Simple grammar/profile and existing mode semantics.

### 5.4 Selection and diagnostics

- User code imports the domain library/profile, not a particular target backend; backend selection lives in project/build configuration and target capability resolution.
- Use admitted immutable source profiles and explicit alias/extension conflict rules; file suffix does not confer authority or imply installed executable code.
- If profile metadata is found but the required grammar/helper is unavailable, report profile ID, needed artifact/ABI or package, span and supported remediation. Never parse foreign syntax as Simple to fake success.
- Independent code using an identically spelled `element` or `tile` must not trigger another package's verification. Dispatch by resolved symbol/declaration/attribute identity; support aliases and overloads.
- Legacy aliases remain in an explicit compatibility composition/installed pack; migrate fixture-by-fixture with diagnostic deprecation only after parity.
- Compiler, source interpreter, JIT and LSP share grammar and mandatory domain facts. Loader of previously compiled artifacts verifies required bound obligations/metadata and ABI/target admission; it need not reparse source.

## 6. Per-DSL migration matrix — all registered profiles and additional planned domains

Notation in the matrix follows the earlier D0–D3 migration vocabulary: D0 = L0, D1 = L1, D2 = V1 (declarative) or V2 (typed verification helper), D3 = P (separate grammar). B is an independent optional backend role. Use L0/L1 whenever normal typing and macros are sufficient; D2 does not imply executable plugin. The current 29 descriptors are a starting point, not a limit on future packages.

### 6.1 Current registered profiles: per-domain decisions

At review commit `c8546cb04bd272aed0719d058b2072114ac8fb9a`, `src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl` actually contains 29 profile descriptors; see the December 2 M7 migration inventory. All 29 are covered below. Listed extra suffixes/compound associations are proposals, not claims of existing support. For a Simple-compatible profile, a path such as `view.ui.spl` is optional and may instead be an explicit path-to-profile binding to a regular `.spl` file. For a passive model use `*.domain.sdn`. Choose suffixes in the existing manifest/index with collision diagnostics. No filename extension silently changes legacy meaning.

| Existing profile (29 total) | Preferred form and route | Dedicated parser required? | Domain verification / package and backend role |
|---|---|---|---|
| `simple.lang.simple` | Ordinary `.spl/.simple/.sscript`; inline suite/expression via normal syntax | Built-in Simple only | Core mandatory checks; host backend or explicitly selected target |
| `simple.lang.sdn` | Passive `.sdn` and optional imported `sdn{}` document entry | Built-in SDN (distinct passive grammar) | Strict data/schema/bounds checks; no evaluator or backend |
| `simple.domain.math` | Prefer tensor/number API and macros; legacy `m{}` ↔ proposed `.math` profile | D3 only for legacy implicit multiplication, power/transpose syntax | Numeric/shape D2 checks; same math IR/library; CPU or selected GPU |
| `simple.domain.math.loss` | Simple `loss(...)`/attribute/captured callback; legacy `loss{}` ↔ explicit loss-profile file | D3 only for old math grammar | D2 autodiff scope, shape, scalar loss, effect/purity; shared tape/graph provider |
| `simple.domain.math.nograd` | Ordinary scoped helper/callback/attribute; legacy `nograd{}` ↔ explicit no-grad profile file | D3 only for old math grammar | D2 gradient policy and differentiability; same math provider |
| `simple.domain.shell` | `sh{}` ↔ `.shs` script/command entry | Reuse built-in SHS grammar, no second inline shell parser | Explicit captures/arguments, same shell AST/exec semantics, no compile-time command execution |
| `simple.lang.shs` | `.shs` script, shared shell profile entry with `sh{}` | Built-in distinct SHS | Required shell parser/runner in both full binaries; typed task library also offered |
| `simple.domain.sql` | Typed query builder preferred; native `sql{}` ↔ `.sql` | D3 for actual SQL; D2 only for builder | Schema/parameter/types; shared query IR/optimizer; DB adapter/runtime, not CPU codegen requirement |
| `simple.domain.regex` | Typed regex APIs plus string literals; `re{}` ↔ proposed `.regex` | D3 for raw/native regex syntax via existing regex parser library; no host tokenizer change | Pattern validity, capture types/options; optional compile-time precompiled regex, normal runtime library |
| `simple.domain.json` | Typed values; native `json{}` ↔ `.json` | D3 for native JSON, leverage existing library | Strict JSON semantics/schema; preserve null/number/string grammar, no backend |
| `simple.domain.markdown` | Text/tree library; `md{}` ↔ `.md` | D3 for native Markdown if structured parsing requested; raw text container may need framing only | Optional link/schema/lint checks and render/export tools; no backend required |
| `simple.domain.ui` | Ordinary typed widget calls, callbacks, attributes; optional `ui{}` ↔ `.ui.spl` | D2, reuse actual Simple parser | SDN tag/property/child rules + event binding identity/typed checks; common UI IR; selected UI runtime/emitter |
| `simple.lang.sui` | Preserve existing `.sui` template grammar, add `sui{}` only for equivalent supported entry; migrate new code to UI library | D3 legacy template | Template slot/binding safety; common UI IR when proven; HTML/Wasm output adapters optional |
| `simple.lang.irdsl` | Prefer typed instruction-definition builders or passive schema; existing `.irdsl` ↔ proposed `irdsl{}` instruction module | D3 legacy only, D2 for new authored instruction definitions | Width, operand, opcode/constraint uniqueness and generated tables; development/codegen tool |
| `simple.domain.schema` | Types/attributes and passive `.schema.sdn` or `.schema.spl`; optional `schema{}` | D2 for new grammar; D3 legacy only if actual syntax needs it | Field types, references, compatibility; JSON Schema/protobuf/serialization artifact providers |
| `simple.domain.style` | Typed styles/theme APIs, passive `.style.sdn` or Simple `.style.spl`, optional `style{}` | D2 for typed/data style; D3 for CSS/legacy notation | Property/unit/selector constraints, theme references; CSS/UI renderer adapters |
| `simple.domain.rtl` | Clocked process/types/signal builders, optional `rtl{}` ↔ `.rtl.spl` | D2 new; D3 only existing special RTL / separately imported native HDL grammar | Width, clock/reset, single driver, cycle and target legality; shared RTL IR → VHDL/Verilog/simulation providers |
| `simple.domain.music` | Typed notes/timing/event constructors, optional `music{}` ↔ `.music.spl` | D2 new; D3 only for special literal notation | Duration/pitch/tempo/track constraints; notation/MIDI exporters as selected |
| `simple.domain.bim` | Typed model graphs and unit-aware records, optional `bim{}` ↔ `.bim.spl` | D2 new; D3 only legacy/native format | Units/references/topology/constraints; model export adapters |
| `simple.domain.cad` | Typed geometry/constraint library, optional `cad{}` ↔ `.cad.spl` | D2 new; D3 only legacy/native CAD literal | Geometric validity/units/topology; selected CAD artifact/geometry provider |
| `simple.domain.city` | Typed graph/model builders, optional `city{}` ↔ `.city.spl` | D2 new; D3 only legacy/native literal | Coordinate systems, references, model constraints; export/render adapters |
| `simple.domain.html` | Typed DOM or UI builders preferred; literal `html{}` ↔ `.html` | D3 for actual markup | Tag/attribute/child schema, explicit escaping and bindings; HTML emitter/data renderer optional |
| `simple.domain.graph` | Typed graph constructors and graph validation, optional `graph{}` ↔ `.graph.spl`; native DOT/Mermaid separate profiles | D2 for builder; D3 native diagram text | Reference, edge/type/constraint validation, graph IR; renderer/export tool optional |
| `simple.domain.img` | Typed image/graphics pipeline, optional `img{}` ↔ `.img.spl` | D2 new; D3 only actual custom legacy literal | Dimensions/color format/stride/operation checks; CPU, selected GPU or graphics provider |
| `simple.domain.lean` | Simple typed proof/model DSL and obligation builders; native `lean{}` ↔ `.lean` | D2 for generation; D3 for consuming actual Lean syntax, preferably native Lean service | Explicit proof assumptions and obligations; separate optional Lean proof/export backend |
| `simple.meta.arch` | Typed graph metadata / passive `.arch.sdn`; optional `arch{}` ↔ `.arch.spl` | D2 using existing grammar/metadata attachment | Dependency/ownership constraints, architecture lint; no backend required |
| `simple.meta.config` | Passive SDN preferred, existing Simple metadata entry retained via `config{}` ↔ `.config.spl` | D2, no new grammar | Strict schema/ranges/references; no arbitrary evaluation at metadata admission |
| `simple.meta.metadata` | Typed attribute or passive data; optional `metadata{}` ↔ `.metadata.spl` | D2, no new grammar | Metadata shape, allowed attributes, identities; no backend |
| `simple.domain.aop_pointcut` | Typed selector combinators and attributes; historical `pc{}` ↔ explicit `.pc` profile | D2 for combinators; D3 legacy pointcut wildcard notation when not representable | Resolved target selection/effects and aspect ordering; generic core weaver, optional domain aspect helper |

For currently classified foreign E3 profiles, first compile fixtures against the real Simple parser. Migrate only the compatible subset; do not declare native or historical payloads compatible based on names alone. Preserve old profile IDs/semantics until a versioned migration tool and tests exist. Native syntax can migrate from an old concrete core parser to an external parser package without changing authored files. Group related profiles (the math trio, SHS command/script, UI/template, schema/style and model families) into package roles to avoid per-domain binary overhead.

### 6.2 Additional DSLs and backend semantic checks

These are families from prior plans, not claims they are all already registered:

| Domain | Parser rule | Verification helper / backend pairing |
|---|---|---|
| STile | New typed calls/attributes/macro/capture using Simple; `stile{}` optional, `.stile.spl`; legacy syntax may require D3 | D2 shape, mask/tail, alias, synchronization, memory order/precision and resource analysis. `src/lib/common/tile/stile_domain.spl` currently has a line-based `parse_stile_kernel` handling `nv{}`, `pipeline stages`, `tma load` — migrate explicitly, not assume it is valid Simple. Vendor operations through imported typed extensions and required/advisory capabilities; source syntax never chooses backend. Portable Tile IR → host CPU reference or selected CUDA/Vulkan/HIP/OpenCL/Metal etc. |
| SIMD | Generic vector syntax/types remain core; ordinary APIs; no new parser | Move target width/instruction/resource policy from `35.semantics/simd_check.spl`, `30.types/simd_capabilities.spl`, `simd_platform.spl` where domain-specific. Keep generic core legality and baseline host checks; target provider capability queries. |
| GPU kernel/target | Simple attributes and libraries, optional explicit imported region only for genuinely foreign syntax | Move backend-specific `35.semantics/gpu_checker.spl` policy and GPU capability metadata behind D2/provider, while preserving generic type/effect/safety in core. Distinguish portable kernel checks from target-specific lowering constraints; check launch shape, memory spaces, barriers and required features. |
| Typed DataFrame/query | Ordinary collection/query builder and capture API; no new parser by default | D2 column/type/schema, predicate purity, plan correctness; optional query optimizer and SQL/CPU/GPU lowering. Do not change grammar to accommodate native Python/Pandas surface. |
| SSpec/BDD tests | Ordinary Simple calls/macros/callbacks; `.spl`; no separate grammar | Built-in discovery/runner/assertions, optional coverage visualization and distributed test adapters. Required runtime test semantics remain. |
| Build/task/workflow | Simple functions, typed dependencies, SDN config | Graph cycle/effect checks; optional orchestrator; SHS remains a separate source service. |
| REST/A2UI/API/schema | Typed APIs, Simple macros, SDN expression/profile data | Endpoint/handler/schema/binding/permission checks; optional interface emitter/runtime. |
| Registers/MMIO/protocol/packet | Strongly typed layout/unit types, attributes and builders | Alignment, widths, masks/overlap, endianness/layout and serializer verification; target adapter only if required. |
| State machines | Typed state/actions/transition builders and capture | Reachability, transition and deterministic semantics; transition IR → host code/simulation/TLA+/Lean as requested. |
| Formal TLA+ models | Simple library/capture or passive finite model data; native `tla{}` ↔ `.tla` only with dedicated foreign tooling | D2 transition IR/assumptions/fairness/model legality; optional `src/plugins/backend_tla` exporter/TLC adapter via declared roles; source generation requires no native TLA+ parser in core. |
| Architecture/DI/AOP | Existing types, attributes and macro/weaver infrastructure | D2 dependency, injectable constructor, pointcut identity/ordering, reviewable constraints; expensive graphs optional; generic language checks remain core. |

### 6.3 Concrete migration patterns and ownership

| Existing implementation | Migration | Required proof |
|---|---|---|
| `15.blocks/blocks/default_composition.spl` | Core composition removes concrete optional imports (math/loss/nograd, shell/Markdown combination, regex/JSON, SQL/UI adapters). Separate SHS required parser/runner from optional Markdown. Legacy composition generated only for explicit legacy distribution. | Core builds without optional package source roots; installed legacy programs continue via identical profiles; no named lazy static closure leakage. |
| `dsl_profile_catalog.spl` | Keep core three profile descriptors and generic catalog logic; move optional descriptor rows to installed metadata and generate compatibility profile index. | New package can add profile/extension and alias without relinking core; conflicts/version rules deterministic. |
| `builtin_blocks_ui.spl`, `ui_element_profile.spl`, `ui_simple_validator.spl` | Reuse current metadata, completion and Simple-parser route; use typed widget library, bounded rules, typed binding verifier only where necessary. | No second UI grammar for ordinary typed source; exact tag/child/event rules in compiler and editor. |
| `sql_query_profile.spl`, `sql_language_provider.spl`, SQL builtin/DBFS parser | Split grammar adapter from schema/IR verifier; query builder and native SQL converge on versioned query IR. | Real inline and file parse/query-shape tests, valid and invalid binds/schema, no database access during compilation or editor analysis. |
| `10.frontend/domain/{schema_contract,style_theme,domain_outline,domain_hardening}.spl` | Split generic outline and contract shells from concrete metadata semantics; migrate each legacy domain only after inspecting grammar and payload fixtures. | Each opted-in domain owns validation, completion, diagnostics; ordinary Simple has no domain analysis implementation in closure. |
| Math builtins / STile legacy parser | Preserve legacy notation via foreign profiles; provide typed Simple numeric/tile API and V2 helper for new authors; common IR backend consumers. | Existing program outputs and diagnostics unchanged; compare new typed form to legacy where both express same operations. |
| SIMD and GPU checks | Split ordinary vector type/shape and host mandatory checks from GPU memory-space, synchronization, launch limits, target SIMD ISA facts. | Generic vector code on host validates without optional provider. Non-host target unsupported features fail before codegen; no unconditional target policy imports. |
| `frontend/core/backend_types.spl`, target metadata, driver context | Keep stable enums/identifiers and host capability types that genuinely belong to core; move concrete non-host legality and domain-specific IR fields to owner provider attachments. | Changing an optional backend implementation does not change core AST/HIR/MIR schema or require recompiling the frontend. |
| Existing block/metadata attributes and AOP pointcuts | Keep core grammar and generic macro/weaver invariants; typed selector combinators for new code; qualify legacy token grammar as an optional profile where needed. | Resolved identities, shadowing and ordering respected; no new domain token table in core. |
| SSpec and SHS | Keep required library and shell services in default; uncouple test/SHS command behavior from optional rich CLI, OS UI or kernel dependencies. | Default offline test and script workflows work; tested exact ranges include quoting/exit and failure controls. |

Implement one vertical slice with **no parser plugin** (UI rules plus optional typed helper); one with a **foreign parser and shared verifier** (SQL); one with **helper plus backend** (STile); one that **requires neither parser nor codegen extension** (typed state machine or configuration). This proves independent roles rather than building every domain as a bundle of executable plugins.

## 7. Verification helper design

### 7.1 Required layer and cost policy

Keep ordinary language checks authoritative and always active. In particular core name/type resolution, ownership/borrow, safe indexing, effects, generic constraints, core AST/HIR/MIR structural integrity, and ABI/lifetime correctness cannot be delegated to an optional domain plugin. Domain rules may strengthen these, not bypass them. A domain package marks checks required for its selected operation/entry/target. Optional lints and additional proof depth are separate from correctness.

| Check class | Mechanism | Example | Schedule |
|---|---|---|---|
| C0 | Core typed constraints / generic bound | Matrix type, non-null, valid enum | Always |
| C1 | Bounded declarative verification | UI required fields, shape, attribute rules, allowed values | Required when resolved attachment matches |
| C2 | Typed verification helper | Dimension algebra, graph acyclicity, typed capture/effects, target feature requirement | Required when specified; affected scopes only, both profiles |
| C3 | Domain-specific analysis or solver | Whole-domain liveness, selected proof obligations, difficult target checks | Required subset always; optional expanded analyses on diagnostic profile |
| C4 | Deep formal or expensive interprocedural search | TLA+/Lean proofs, translation validation, broad architecture audits | Explicit, proof-required release policy, scheduled/risk-selected diagnostics; true timeout/unknown never equals proof |

Prefer types/generic constraints first; add SDN rule data instead of a compiled artifact where expressiveness suffices. Only use typed callbacks for non-declarative facts; the helper can be part of the domain's analysis role, a trusted Simple compile-time library, selected SMF/native module or specialized static provider. No artificial "verification DLL per DSL."

### 7.2 Data-rule schema and typed attachment

Illustrative manifest/rules record (proposed; extend existing passive SDN format and SDK):

```sdn
schema: "simple.domain-verification/v1"
id: "simple.ui.rules.v1"
grammar: "simple"
attachments:
    - phase: "typed"
      kind: "resolved_call"
      symbol: "std.ui.element"
      required: true
rules:
    - id: "UI-TAG-001"
      argument: "tag"
      predicate: "declared_constant_tag"
    - id: "UI-PROP-002"
      argument: "properties"
      predicate: "typed_named_fields"
    - id: "UI-EVENT-003"
      argument: "handler"
      predicate: "declared_callback_contract"
```

Bounded rule algebra: required/optional fields, typed constants, enumerated values, count/multiplicity limits, presence/absence, schema/reference identity, finite set membership, format checks, type relation, effect/capability predicates and nested shape constraints. Apply to resolved symbol or attribute identities, not a spelling in text. Reject unknown operations, malformed rule type, invalid version and unavailable mandatory helper. Bounds protect parser/rule memory and runtime; deterministic order and stable diagnostic IDs. Rule data never executes arbitrary code, accesses network, invokes shell or touches resources.

A library macro may do additional compile-time structural transformations before typing; record macro/query dependencies and provenance. A verifier runs against immutable parse or typed views after the phase prerequisites, without rewriting unowned AST. For symbolic domain capture, use an explicit typed boundary and allowed subset. Normal Simple semantics remain normal; a library cannot secretly reinterpret arbitrary expressions.

### 7.3 Typed helper API and lifecycle

Proposed versioned logical operations (names subject to existing SDK reconciliation):

```text
describe() -> ProviderDescriptor
open_session(host_abi, snapshot, policy, declared_facts) -> SessionHandle
verify_batch(session, phase, attachment_views, fact_query) -> VerificationResult
lower_domain(session, typed_view, contract_id) -> DomainResult
language_service(session, operation, source_view, cancellation) -> ServiceResult
close_session(session) -> Status
```

Only declare the roles the artifact implements. Grammar-specific parse/framing operations are absent from V1/V2-only helpers. Data-only verification has no executable ABI. Preserve existing `BlockDefinition` parse/validate/outline/completion hooks as adapters into these contracts instead of making a second registry. Extend with explicit versioned wire operations only where needed.

Typed input includes snapshot ID, attachment identities, source spans, core type IDs, symbol bindings, effect/ownership facts, declared dependencies, target capability summary, configuration and policy. Typed output includes stable diagnostic IDs, primary/related spans, severity, fix proposals, validation status, optional normalized domain IR handle, queried facts/dependencies and evidence. No raw shared object pointer across incompatible host ABI; pass versioned buffers/IDs, explicit allocator ownership and result destruction. Batches reduce callback overhead. Support cancellation, bounded memory/time, persistent session reuse, and release of generation-specific objects.

Trust: install/resolve provider package through the existing package/admission model, validate actual descriptor and artifact identity, require explicit authority for native provider code; untrusted provider code must not run implicitly on project open. In LSP run admitted analysis helpers against editor snapshots, never execute authored runtime callbacks, shell programs, queries, arbitrary initialization or backend code merely to show completion. For compile-time evaluation, use existing qualified sandbox/capability policy; distinguish trusted code from passive rules. Required validation unavailable = compilation refuses; optional timed-out work gives incomplete/unknown status and reason.

### 7.4 Compilation stage ordering

```mermaid
flowchart TD
    A["Select profile and entry"] --> B["Parse with selected grammar"]
    B --> C["Generic macro and name resolution"]
    C --> D["Mandatory core type/effect/safety"]
    D --> E["Selected domain rule/helper batch"]
    E --> F["Core IR or versioned domain IR"]
    F --> G["Selected backend preflight and legality"]
    G --> H["Code / data / proof artifact"]
    H --> I["Validate output and bind receipt"]
```

Some attachment checks belong to parse/expansion or pre-typing, and constraints may cooperate with type inference through bounded interfaces. The diagram is the default conceptual ordering; explicit stage dependencies and cycle detection govern actual implementation. Domain IR needs its own structural verification; host IR is still verified after any lowering. For formal verification, record assumptions, obligation identities, tool/model versions, checked bounds and status; do not treat exporter success or bounded model checking as an unrestricted proof of implementation behavior. TLA+ support remains a provider, not a Java/tool requirement of bootstrap. Lean remains a proof backend with explicit result classification.

## 8. Provider packaging, frontend/backend pairing and installation

### 8.1 Package is a logical role set, not one DLL per DSL

Reuse existing Simple package format, package manager/registry and lockfile; extend only provider-specific descriptors and artifact inventory. Public API source or SMF, trusted declarative rules, optional semantic helper, optional parser and optional backend roles have independent demand and build identity. The same source/version may expose multiple roles in one analysis artifact to reduce loader overhead. A backend and analysis artifact can be shipped in the same release package, but not loaded together unless required. An analysis-only installation must not pull heavy GPU/runtime/codegen libraries merely to provide completion.

| Pack type | Contents | Load behavior |
|---|---|---|
| Library-only | Typed Simple API, macros, metadata | Ordinary import; no provider executable |
| Library + verification rules | API, bounded SDN rules, descriptors | Load metadata/rules on resolved activation |
| Domain analysis | API, rules, optional typed V2 helper and service hooks | Load selected helper lazily; parser omitted for compatible grammar |
| Foreign language | Grammar/framing, normalized result, validator, optional shared service | Load only when profile selected |
| Domain + backend pair | Domain API/analysis/IR schema and one or more backend/artifact adapters | Load analysis for validation; load only chosen compatible backend on emit/prove |
| Backend-only | Target capability/query, legality, codegen, link/output provider | Load on selected target; no DSL syntax necessary |

A single logical provider package can depend on separate shared IR/schema packages. Runtime libraries used by emitted applications are distinct from host compiler-plugin artifacts. Avoid accidental distribution of an entire compiler or driver with each plugin: share stable ABI support and use required minimal dependencies.

### 8.2 Logical manifest example: typed tile package

```sdn
schema: "simple.provider-package/v1"
id: "domain.stile"
version: "1.0.0"
profiles:
    - id: "simple.domain.stile"
      grammar: "simple"
      entries: ["expression", "suite"]
      block_alias: "stile"
      file_extensions: [".stile.spl"]
      output_contract: "stile.tile-ir/v1"
api:
    module: "stile"
    macros: "stile.macros"
verification:
    rules: "rules/stile.sdn"
    helper: "stile-analysis"
    required_checks: ["shape", "effects", "tile_legality"]
analysis:
    artifact_role: "domain-analysis"
    services: ["diagnostics", "outline", "completion"]
    # No grammar artifact needed for new Simple-compatible tile source.
outputs:
    - role: "tile-code"
      ir_contract: "stile.tile-ir/v1"
      requires: ["tile_codegen"]
backend_candidates:
    - package: "backend.cuda"
      role: "tile-code"
    - package: "backend.vulkan"
      role: "tile-code"
    - package: "backend.cpu_tile"
      role: "tile-code"
```

The fields are a proposed mapping into existing manifest/SDK, not new syntax proven in the repository. The user's Simple/Stile source does not choose CUDA or Vulkan. Project/command build configuration selects backend/target; the profile declares required capabilities and acceptable output contract. Optional vendor operations are imported explicit library features, not hidden switches: target negotiation must reject unsupported requirements or use a specified, semantically equivalent fallback.

For native SQL, use grammar kind `provider`, add parser ID, grammar version and framing/entry contract, use query result IR and DB adapter without forcing machine-code backend. For UI, grammar `simple`, ordinary widget imports, rules-only or V2 helper, UI runtime/emitter separate. For TLA+/Lean, Simple-derived model IR verifier/exporter is distinct from optional native grammar tooling; user-approved proof policy decides required checker.

### 8.3 Artifact layout and host/target dimensions

Proposed logical contents within existing Simple pack and deployment conventions (not a new archive format):

```text
<domain-package>/
  package.sdn                  # existing manifest expanded with provider roles
  provider.lib.sdn             # use/reuse existing provider descriptor as appropriate
  api/                         # .spl and/or packaged interface/SMF
  rules/                       # passive .sdn, schemas
  profiles/                    # grammar/entry/extension metadata
  ir/                          # versioned public domain IR schema if necessary
  artifacts/<host>/<abi>/<profile>/
    analysis.<platform-module> # optional
    parser.<platform-module>   # optional, may share analysis artifact
    backend.<platform-module>  # optional, or references separate backend pack
  fixtures/
  qualification/               # artifact identities and receipt references
```

Use existing Simple package packing/compression/unpacking and index (no alternate installer). Platforms select Mach-O dylib, ELF so, Windows dll/qualified ABI, or SimpleOS SMF role-2 provider where available. Static specialized packages are selected into generated registration/entry tables from the same metadata. Host triple (where the provider runs), host ABI/runtime/toolchain compatibility, output target triple and required target features are separate. Release and Debug/Spy builds have matching semantic descriptor IDs and different artifact hashes, mode flags, required instrument runtime and qualified target rows; separate cache and install namespaces. Package content includes digest per artifact, dependencies, exact interface and version, target capabilities, profile/IR schema identities; release install chosen artifacts atomically, with rollback and the trusted installed index. Never embed arbitrary path from source extension as an executable loader route. When target is bare metal, the host can still load ordinary host plugin code to emit firmware; lack of dynamic loading on the output CPU is different from lack on the compiler host.

### 8.4 Pairing contract

Retain `BackendPortV1` and `simple_backend_plugin_v1`; add missing frontend/retained-domain-IR operations with explicit version. Reuse `src/compiler/00.common/backend_plugin/{model,pairing,abi_wire,receipt,kpf_adapter}.spl` and extension SDK `target_preflight`. Complete actual descriptor transport/admission (M6 was partial; native descriptor path opt-in at reviewed state). Do not use manifest names or a synthetic local projection as proof of executable capability.

```mermaid
flowchart TD
    P["Select source profile"] --> A["Admit analysis roles"]
    A --> I["Verify / produce typed IR"]
    I --> R["Required output role and capabilities"]
    C["Build target policy"] --> R
    R --> B["Resolve matching backend descriptor"]
    B --> D{"Actual ABI and IR match?"}
    D -->|Yes| E["Target legality and emission"]
    D -->|No| F["Typed refusal"]
    E --> V["Artifact and receipt"]
```

Checks:
1. Resolve selected domain language profile and library API, rule identities, grammar/entry and output contract.
2. Use typed result and target policy to request output role, versioned IR/wire, operations, target triple/features, mandatory checks and available host ABI.
3. Resolve installed candidate descriptors without executing every backend. Open only selected artifact; verify real descriptor matches required supported capabilities and actual host ABI/target. Resolve alternatives explicitly according to policy.
4. Confirm matching IR contract/version and required operations, buffer/lifecycle ownership and provider compatibility. Reject wrong pair before code generation; recheck required target legality at concrete emission.
5. Emit and validate output, bind actual frontend/verifier/backend identities, dependencies and relevant options to receipt. Cache only correct equivalent artifacts.
6. Assert no heavy backend load in LSP/outline when analysis-only; install new qualified dynamic provider without changing `simple` checksum. A specialized static composition may relink.

For current host composition, K1 selects LLVM+Cranelift+interpreter on many hosts. "One host CPU backend" means one selected **host architecture/target composition**, not automatically eliminating the JIT engine that core execution needs. Measure actual required LLVM AOT/JIT/Cranelift capabilities; choose a single engine or move alternate engine optional only after interpreter, AOT, JIT/hotspot, loader, test and self-host parity. P6 can compare alternate host codegen. Avoid replacing required static host operations with an unavailable plugin in default mode.

### 8.5 Backend-specific checks: split by selected target, not by grammar

| Backend family | Additional frontend parser needed for Simple source? | Verification and target provider ownership |
|---|---|---|
| Host native, LLVM, Cranelift | No | Always-on generic type/safety/ABI; host target facts and machine legality; select necessary host AOT/JIT lanes statically, compare alternative P6. |
| Cross-CPU / alternate OS or freestanding | No | Layout, pointer size, calling convention, target ISA, relocation/runtime ABI and target-specific restrictions via selected provider. |
| C emitter | No | Well-defined translated ABI, layout, supported C representation and emitted-source validation. Native C input (if supported) is a different explicit foreign profile. |
| Wasm | No | Memory model, value types, imports/exports, permitted operations, runtime/engine features and emitted-module validation. WAT parser only for explicit native WAT input. |
| Lua | No | Translation subset, value/runtime boundaries and emitted output. Native Lua source uses an optional distinct grammar where required. |
| CUDA / HIP | No for typed kernels or Stile | Generic GPU and tile helper + actual selected device/target capabilities, memory/synchronization/resource and supported operations; vendor native syntax separately opted in. |
| Vulkan / OpenCL / Metal | No for typed portable kernel | Same shared kernel/tile rules and target-specific resource, memory-space, device and output legality. Native shader/kernel language parser is optional and belongs to its own profile. |
| VHDL / HDL | No for typed RTL | RTL helper plus selected width/clock/reset/synthesis/output legality, domain IR, HDL emission and validation. Native HDL parsing is independent. |
| Lean / TLA+ | No for typed Simple model | Domain obligations, proof/model binding, target tool-supported subset and actual proof/model-check result. Native formal-language importer is an independent optional grammar. |

Move backend-specific policies even if the backend remains capable of accepting ordinary Simple MIR: model them as selected target preflight/verification functions, not an extra grammar. Generic backend descriptors and target facts are small core contracts. Common rules across multiple GPU backends belong to the shared domain analysis role; backend-specific checks are applied by the selected target package. Do not duplicate either check set into every frontend plugin.

## 9. Shared compiler, LSP, interpreter, JIT and cache performance

### 9.1 Ordinary Simple fast path

If the source contains no selected hidden extension attachment, ordinary Simple does not scan installed DSL implementations, invoke domain callbacks, construct foreign parsers or load optional backends. Keep the catalog as a small session-scoped lookup from explicit aliases/resolved identities/extensions. Read a compact installed metadata index only when needed; stable built-in profile IDs are available with no package search. Use a fast empty-attachment branch and batch only selected declarations. Generic attribute dispatch and macros are not replaced by per-domain lexer branches. Costs must be proportional to changed source/selected facts, not total installed provider count.

Compiler/import resolution, source interpreter, JIT and LSP share the canonical grammar/diagnostic logic (optimized parser engines can coexist only with semantic parity). For SHS, unify hosted `src/app/shs/main.spl` and shell service in `src/os/apps/shell/shell_script.spl` through narrow SOSIX/host process and file contracts so a hosted shell does not pull in the whole SimpleOS UI or kernel. The inline shell profile and external shell runner share lexer, AST/evaluator, quoting and effects. For SDN use the existing passive parser and explicit data/schema evaluator, never the arbitrary Simple evaluator by default.

### 9.2 LSP and tool cooperation

Existing source-view, session catalog, outline lexer/TreeSitter hooks and LSP service facade are common services; LSP owns snapshots, interactive scheduling, editor protocol, generation/position encoding and cancellation. Do not create a separate weaker checker or duplicate DSL grammars. Incremental editor state may parse incomplete input; mark incomplete facts as such, do not present them as successful compile verification. Use source ranges and UTF-8 byte identity internally, convert UTF-16/UTF-8 negotiated LSP position encoding only at protocol edges. Stable diagnostic IDs, source maps and semantic identity are shared. Most LSP operations need only metadata and analysis provider; do not load target codegen merely for hover. MCP and test tools can use same analysis through selected library service; their server implementation stays out of default compiler unless a selected core route explicitly requires a narrow helper.

### 9.3 Cache identity, invalidation and worker reuse

Extend existing source/HIR/MIR/object/reverse-reference receipt infrastructure rather than inventing an independent cache:

| Cache layer | Identity dependencies |
|---|---|
| Parse/framing | Source digest, profile/grammar version, entry, capture contract, normalized relevant options, import/catalog snapshot |
| Core semantic | AST/decl identities, imported signature/interface and macro versions, compiler core version, effects/type rules |
| Domain verification | Selected attachment IDs, typed facts actually read, relevant schema/rules digests, actual helper identity, check policy, target facts when applicable |
| Domain IR | Normalized source/typed identity + lowering/verification contract and domain IR version |
| Backend/object/link | Domain or MIR digest, concrete actual backend and target/capabilities, optimization/Spy/profile, runtime/toolchain, link input/initializer identity |
| LSP | Snapshot generation, partial-vs-complete result, selected service, analysis cache identity and source map; invalidate only affected regions and dependent facts |

Provider artifacts, manifests, rule files and dependencies are frozen for a build/session. Treat metadata-only changes that affect actual selection/checks as invalidating. Do not invalidate unrelated core modules for changing an unused optional provider. Read only needed provider info; keep negative dependency facts where required for correct resolution. When a required verifier changes, no unverified cached IR/object can pass; semantic result reuse occurs only if complete relevant facts match. Cache and diagnostic record identity not file mtime alone.

Cooperate with Dec 2 per-file unit performance fixes: publish validated HIR sidecars for fallback dependencies, use interface-only dependency HIR when admitted, avoid repeatedly saving/rebuilding whole reverse-reference maps in a 12-unit batch, avoid recursive queue scan for cache budget, deduplicate roots and avoid rereading known source. Retain source authority and locking. Latest observed #13666 adds attributed native file worker timing; use `scripts/perf/rank_native_file_receipts.spl` and `src/app/compiler_perf/native_file_receipt_rank.spl` rather than treating progress batch deltas as per-file times. Report isolated intervals vs overlapping worker/shard spans. Prefer constant no-domain overhead and shared immutable results. Heavy debug/diagnostic passes belong to relevant profiles and do not inflate ordinary builds by default.

## 10. SHS bootstrap and Phase 3 / Phase 4 redesign

### 10.1 Current versus planned phase semantics

Current canonical `scripts/bootstrap/build-phase3-phase4.shs` is a protected POSIX-compatible SHS script with thin `.sh` and `.bat` forwarding wrappers. Current defaults are one-binary P3/P4 link mode, **shard** P3 compile mode (`SIMPLE_P3_COMPILE_MODE`), K1 overlay, `backends_host_only`, `core-c-bootstrap` and `--entry-closure`. P3a/P3b compile `src/app/cli/bootstrap_main.spl`; P4a/b compile `src/app/cli/main.spl`. Current P3 producer is compiler-only; it is not already the full CLI. Older portions of the shared build guide describe dynlib/shard defaults, but its Nov 29 update and current script indicate one-binary host composition. Use the code and actual receipts to establish effective policy, not historical comments.

The December 1 seven-phase redesign document is explicitly plan-only at the review snapshot. Do not introduce another incompatible phase system. Integrate this slim-core change into that plan. Distinguish legacy stage numbering and trusted receipt names from the upcoming public phase numbering.

| New phase | Required operation and artifact |
|---|---|
| P1 | Existing seed/runtime build or admitted existing seed; maintain toolchain/source and receipt policy. |
| P2 | Stage-2 trust root, frozen source packet, existing sanity and compiler tests. At the tail, keep the provenance-bound Stage-3 self-host check and `//bootstrap:stage3` typed receipt. Existing `bootstrap_main.spl` remains transitional compiler-only producer. |
| P3 | Thin wrapper calling P4 with `--debug-only`; builds **complete core Debug/Spy** product (or explicit plain debug on unsupported hosts) with static host backend; include selected debug provider artifacts separately according to requested package profiles. |
| P4a | Debug/Spy complete core + requested optional debug role artifacts; exact smoke/negative/closure/link/ABI/runtime gates before release. Reuse a content-bound admitted debug result only if current source/composition/target/producer/runtime/provider policy matches. |
| P4b | Complete core Release and selected release provider artifacts; same semantic composition as debug, optimized and no Spy; gated on current compatible P4a admission. Produce the managed `//bootstrap:stage4` receipt. Basic lint/self-test and built-in test route remain available. |
| P5 | Separate essential tools/apps: `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, DevHub, Caret suite, postgres mimic server and Simple web server as already planned. These do not enter the default core. Preserve P5 verified deployment/status and required external-app reasons. |
| P6 | Optional alternate host engine build (e.g. Cranelift), byte/behavior/performance comparison; explicit unsupported/skip until prerequisites admitted. |
| P7 | Optional internal pure-Simple linker comparison on retained P4 objects, advisory until real target-format path qualified. Do not claim missing backend/linker route is passing; existing pure-Simple ELF linker code is not itself proof that P7's actual default link route works. |

Full bootstrap remains P1→P5, default P4→P5 with admitted existing trust root, P3 wrapper is debug-only. Preserve existing receipt reason allow-list, source/provenance identities and `--bootstrap-receipt` validation. Current `build-phase3-phase4.shs` becomes the authoritative body/wrapper per the seven-phase migration; do not add new copy-and-paste implementation. Keep current stage script behavior during in-flight bootstrap; change on the next new build. No modification of protected scripts as part of this document.

### 10.2 Shared composition manifest and preflight

Use one canonical manifest selected from current `stage3-native-host-link-policy.sdn/.shs` and existing build/config registry. Proposed information model:

```sdn
schema: "simple.product-composition/v1"
id: "core-host-v1"
entry: "src/app/cli/main.spl"
required_services:
    - simple
    - passive_sdn
    - shs
    - compiler_aot
    - interpreter
    - jit_hotspot
    - smf_loader
    - native_linker
    - sspec
    - provider_admission
host_backend:
    selection: "native_host_match"
    placement: "static"
optional_domains:
    placement: "external"
optional_backends:
    placement: "external"
tool_dispatch:
    placement: "installed_route"
runtime_bundle: "core-c-bootstrap"
compile_mode: "file"
link_mode: "one-binary"
source_budget: 1000
```

The manifest describes **one product closure**, not the full search roots or a list of filenames that bypasses dependency analysis. Source authority resolves overlays and required declarations. Select host kernel/target/provider, static registration tables, core entry, required runtime bundle and actual source candidates once, pass immutable resolved composition identity to coordinator, native driver, strict capsule and workers. Source/preflight verifies `native_host_match`, target CPU/OS/ABI and profile features before compiling, and detects optional implementation edges. Postlink verifies actual code retention. Use policy digest in cache, closure and release receipts. Both profiles differ only through explicit debug/Spy, optimization and debug metadata policy; optional package role sets remain independently specified.

**Concrete existing hazard:** `bootstrap_focused_native_build.spl` currently limits source roots to six; P4 script can assemble seven with K1/CUDA-disabled/host-only/compiler/app/lib/os. Its exact strict Stage4 route accepts limited canonical entry names; `bootstrap_focused_native_build_args.spl` can use a sealed effective root route rather than command's explicit roots. This is a source-level integration risk, not a reproduced failure. Before adding new source overlays or switching entry names, reconcile driver/capsule/worker resolution under one bound composition, keep `src/app/cli/main.spl` canonical thin entry, qualify strict source packet admission and cache path. Do not simply raise an arbitrary root count or bypass the capsule's validation. Preserve host resolver visibility for mandatory OS/SMF leaves.

### 10.3 Proposed command and SHS policy updates

Current release command lane continues to use the protected wrapper:

```sh
# Existing public invocation shape; use file mode explicitly during migration.
sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3 --compile-mode=file
sh scripts/bootstrap/build-phase3-phase4.shs --phase=p4 --compile-mode=file
```

New seven-phase public interface, **after** implementation and qualification:

```sh
sh scripts/bootstrap/bootstrap.shs --from=3 --to=3 --build-mode=file
sh scripts/bootstrap/bootstrap.shs --from=4 --to=5 --build-mode=file
sh scripts/bootstrap/bootstrap.shs --full --build-mode=file
# Diagnostic/compatibility alternative:
sh scripts/bootstrap/bootstrap.shs --from=4 --to=4 --build-mode=phased
```

Managed receipt flags must be supplied when required by existing admission; examples show phase/mode selection, not a waiver of the receipt. Preserve `--compile-mode=shard|file` compatibility in old wrapper; map shard to new phased, file to file. Default file-based compiler workers / library-based unit outputs with validated cache and link receipts; HIR/MIR shard mode explicitly selected and measured. Phase 5 separate product tools should use the same engine receipts, not rely on a broad full CLI static import. Allow dry-run and path-check to display actual entry/flags, composition/target, expected optional roles, phase and proof status. A path check is not a build PASS.

Proposed option extension: `--needed-providers=auto|none|all|<ids>` selects parser/verification/domain/tool-package roles, composed with existing `--needed-backends=auto|all|none|csv`. Default `auto` is the qualified platform's selected release/essentials policy; `none` is the core-only proof lane (still all required core functions). User selection of required provider is explicit; missing artifact is failure or typed unsupported according to qualification policy, not silently skipped. Do not let optional role build set change the static product closure. Manifest-driven scheduling replaces hardcoded backend-only glob lists after parity. A package with only API/SDN rules incurs no native plugin compilation.

The existing P4 backend auto lists should be maintained as initial catalog policy, not assumptions of functionality:

| Compiler host | Existing planned auto backend names (excluding static host baseline) |
|---|---|
| macOS | c, wasm, vulkan, opencl, metal, lean, lua, vhdl |
| Linux / Windows | c, wasm, vulkan, cuda, hip, opencl, lean, lua, vhdl |
| BSD | c, wasm, vulkan, opencl, lean, lua, vhdl |
| SimpleOS | c, wasm, vulkan, lean, lua, vhdl |

The inspected provider-entry glob sees c/cuda/hip/lean/lua/opencl/vhdl/vulkan/wasm but not a Metal provider entry despite the auto list. Verify each real provider descriptor/artifact; distinguish not-built, missing tool dependency, unsupported host/ABI, failed test and PASS. Add TLA and optional domain packages into admitted index only when their contracts exist, not by extrapolating names.

### 10.4 Debug/Spy versus Release

| Property | Debug / Spy | Release |
|---|---|---|
| Core required service closure | Complete, static host | Same |
| Parser/domain verification contracts | Same mandatory checks | Same mandatory checks |
| Optimization | Dev/debug settings | Prod release optimization |
| Instrumentation | Spy/XRay only when qualified host/engine | Off |
| Symbols | Full or separately packaged | Stripped or separately packaged |
| Optional providers | Debug artifact namespace and matching ABI/Spy policy | Release artifact namespace |
| Cache | Bound to mode/target/toolchain/producer; share only proven phase-equivalent data | Same policy, distinct codegen/object identities |
| Promotion | Debug core + selected provider sanity and artifact-bound receipt | Require compatible successful P4a, own release tests and receipt |

Current Spy support check is restricted to LLVM-selected lanes on supported Darwin x86_64/aarch64, Linux non-musl x86_64/aarch64 and Windows x86_64. Other hosts may use plain Debug; do not label them Spy qualified. Validate instrumentation actually executes in a host and selected dynamic provider, and unload/reload lifetime if supported. Preserve no-Spy release parity while excluding runtime/instrumentation not required by release; compare actual retained source/symbol delta.

P4a currently uses status/version/Hello sanity and has environment bypass paths for the gate. Replace a bare status/environment override with artifact-bound admission for **qualified promotion**: source/entry/composition, selected host/kernel/runtime/toolchain, source authority/producer, semantic feature set, debug instrumentation policy, optional provider graph/ABI and actual artifact digests, mandatory feature/negative tests, link/closure receipts. An override can remain only for visibly unqualified diagnostics, never for release signing, publication or proof. Debug-only P3 uses same P4a gate. Release-only P4b may reuse a previously admitted exact semantic input key, not any old PASS file. P4b proves its own output and release provider compatibility before atomic deploy; retain rollback artifacts.

### 10.5 Use SHS to bootstrap SHS, without a circular dependency

Keep the external POSIX shell for seed stages until a self-contained SHS-enabled compiler is admitted. Existing .shs scripts use portable shell syntax and `#!/bin/sh`; support existing command behavior, not a second bespoke script language. Add a corpus of the real portable subset used by P3/P4 (args, environment, conditionals, loops, functions, quoting, redirection, pipelines, status, signal/cleanup, filesystem, process operations). Compare external shell and admitted native SHS under controlled deterministic inputs. Enable native SHS orchestration only after feature/output parity and host process/IO behavior verified; preserve external shell recovery route while migration is ongoing. Ensure Windows launcher quoting and POSIX shell compatibility are explicit; native SHS cannot assume Linux process semantics.

Use one portable host helper library, currently `scripts/lib/host-executable.shs`, then `scripts/lib/host.shs` when existing Batch 0 lands. P3/P4 must not each redefine host/triple/toolchain policy. Keep locks, process-tree cleanup, memory admission, timeouts and phase receipts intact. No CI fake evidence or zero-byte stub as result of failure.

Protected bootstrap rules: obtain required owner authorization and label/guard before script-edit PR; retain protected banners, seal/digest metadata, `fast-verify-bootstrap-scripts.shs`, `check-protected-bootstrap-user-permission.shs`, path matrix and contract checks. Extend protected set to new critical phase scripts; permission and reseal required. Migrate old wrappers/callers gradually (Dec 1 plan counted 144 script references; rerun count). Remove old wrappers only after zero callers, actual Linux and Windows end-to-end parity and successful admission/deploy. Never disrupt an already-running bootstrap.

## 11. Platform, distribution and package manager integration

### 11.1 Native platform coverage

| Host target families | Required work |
|---|---|
| Linux x86_64/aarch64/riscv64, glibc/musl | ELF static host composition, actual dynamic loader/ABI, pure-Simple/LLD parity where supported, direct startup/memory measurement; Spy only qualified lanes. |
| macOS arm64/x86_64 | Mach-O host target and dylib admission, dyld/signing, detached symbols and XRay provider registration; native versus translated runs distinguished. |
| Windows x64/arm64 (supported other CPU rows separate) | PE/COFF native code/runtime, MinGW versus MSVC ABI, correct command-line and SHS process/IO, DLL ABI/ownership, XRay only qualified x64. |
| FreeBSD/OpenBSD/NetBSD (actual supported host/CPU rows) | ELF/loader/SHS and host linker support verified independently; plain Debug where no Spy. |
| SimpleOS | Static core + admitted SMF role-2 provider/dynload support; resident vs mapped loader semantics; no claim of POSIX dynamic module support without qualification. |
| Freestanding/bare metal | Compiler host still supports dynamic frontend/backend if applicable; emitted firmware uses exact target runtime/link closure. Compiler running without loader selects static provider manifests, explicit nondefault composition. |

Feature unsupported due to actual platform limitation stays visible in support matrix; do not count a plain debug host as Spy or architecture merely because an overlay exists. Initial promotion target requires real native Linux and Windows; then macOS, BSD, SimpleOS and all relevant CPUs through actual artifact qualification, not only simulated path checks. No universal host-size guarantee for unqualified rows. Keep build profile source cap measured per qualified host.

### 11.2 Use current Simple Registry and release packaging

The existing registry design at `doc/05_design/infra/simple_registry_package_distribution.md` specifies `.spk` distribution archives, tar+gzip with canonical SDN metadata and a pure-Simple pack implementation; native loader SPK1 is a distinct executable/module format that can be carried as an archive payload. Package format epoch is not a new archive magic. Reuse `simple-spk-archive/1`, `simple-package/1` and existing registry admission/index/manifest adapters; canonical archive metadata begins with `metadata/package.sdn`, followed by integrity metadata and sorted entries. §8.3 is logical payload layout, not a replacement for canonical archive metadata.

Ship core Debug/Spy/Release and optional language/backend role combinations using existing package manager target variants. A portable API/rules-only package needs no per-host binary. Native analysis/backend artifacts are host ABI-specific and have an output capability matrix. Reuse registry lock/immutable digests, actual dependency and format validation, distribution receipts and atomic install/rollback. Separate core compiler, required runtime, installed optional packages and debug-symbol packages. Package manager updates should not change existing core executable identity unless the core itself is updated; independently published compatible providers can be installed without rebuilding it.

Phase 4 creates qualified core and provider artifacts; P5 creates distinct tools; package/release stage assembles chosen artifacts and receipt metadata, validates exact content and variant closure, signs/publishes through existing authorized release procedure. Never publish from a diagnostic-only or failed build; this is a plan, not authorization to modify/publish a release.

---

## 12. Implementation roadmap and gates

### 12.1 PR sequence (small, reversible slices)

The previous DSL plan's M0–M8 references remain authoritative; add submilestones and closure gates rather than restart work.

| Wave / prior milestone | Implementation task | Exit evidence |
|---|---|---|
| R0 / M0 | Freeze comparable host baseline for Debug/Spy/plain and Release. Extend closure/link attribution and file-worker profile tooling. Enumerate 29 existing profiles plus additional DSL usage/fixtures; record exact current API and package roles. | Full source/IR/object/link/init/load/deployment receipt; current feature and timing matrix; no guessed 1,700 count. |
| R1 / M1–M2 | Finish session source-profile, source-view and admission contracts; three built-ins; isolate lightweight descriptors, generic region parser and bounded rules. Shared source authority for all compile routes. | Domain-free Simple/SDN/SHS works without optional installed providers; valid/malformed generic region, alias and source view tests. |
| R2 / M4 | One UI typed library/rules-only + optional V2 verification vertical slice using existing Simple parser. | Normal library vs region/file equivalence, typed tag/child/event checks, same compiler/LSP diagnostics, no dedicated UI parser required. |
| R3 / M3 | Native SQL foreign parser + same query IR/checks as typed query builder. Keep actual DB adapter runtime separate. | Inline/file SQL equivalence, parameter/schema negative cases, zero analysis-time DB access, grammar artifact demanded only by native profile. |
| R4 / M5–M6 | Real provider descriptor and frontend/backend pair admission, shared LSP service; STile typed API and target checks with CPU reference and selected GPU optional backend. | Real emitted/run result, wrong-version/target/IR/control tests, no backend load from editor. V1 compatibility. |
| R5 / M7 | Extract concrete optional default registries, domain semantic implementations and target-specific checks; migrate each §6 row with compatibility package and source-profile tests. | Zero optional domain implementation edges in core; each legacy syntax still works with qualified selected pack; uninstalled profile refusal. |
| R6 / M8 | Core CLI route/facade splits; optional command providers and separate applications, narrow SHS/SSpec/runtime leaves; host backend/linker selection and AOT driver/context splits. | Core functional matrix; real CLI parity; rank and achieve initial 1,200 cap or owner-approved explicit ratchet. |
| R7 / M8 | Finish source/object and retained section pruning, cache/incremental fixes, initializer analysis; optimize measured top units not arbitrary file count. | 1,000 target on admitted core profiles, no optional static or eager load; compare binary/runtime/startup/time and no semantic regression. |
| R8 / integration | Update protected unified SHS bootstrap and seven-phase transition; initially implement manifest/receipt integration in existing driver and old runner; move approved script bodies/wrappers per Dec 1 plan. | P2 admitted + self-host, P3/P4 Debug/Release, P5 tools, actual Linux/Windows, exact receipt gates, no false override; path checks and compatibility. |
| R9 / ship | Qualify each target; use current registry .spk and variant publication paths; update all docs, diagrams, help and support matrix. | Artifact identity and checksummed package receipt, independent provider install, verified rollback, no unresolved required row. |

R1, R2/R3, and initial CLI narrow-route preparation may proceed independently if ownership does not conflict; pair/ABI and source authority owners coordinate. R8 shell preflight/design can be developed early in parallel, but release promotion is gated on real core feature completeness and protected-script approval. Preserve other active build sessions, avoid broad concurrent driver edits, use existing SCV worktree/source authority. If 1,000 cannot initially be reached without losing mandatory features, publish measured causes, next removals and temporary budget; do not falsify proof.

### 12.2 Core acceptance fixtures (both Debug and Release)

Run with optional provider packages absent, then installed but unused, and with one selected provider. Verify real CLI process and artifacts (exact exit/stdout/stderr and identity); test the default executable, not a warm source-fallback stub, not a separate tool pretending to be the core.

| ID | Gate |
|---|---|
| CORE-01 | `--help`, `--version`, script, REPL, argv with spaces/Unicode, missing/bad option, no unintended provider or application init. |
| CORE-02 | Ordinary Simple grammar/type/macro/trait/generic/DI/AOP/safety corpus; valid and invalid inputs preserve required diagnostics across profiles. |
| CORE-03 | Native host AOT compile, execute a real produced app, exact output, ordinary project imports, modules, multiple files, incremental change and unchanged cache. |
| CORE-04 | Source interpretation and JIT/hotspot (real compiled code/tier evidence, not fallback), common algorithm checksums; parity with AOT. |
| CORE-05 | Produce/load a real SMF, native/link/runtime functions; correct loading, imports and missing/invalid dependencies refused; compare actual artifact outputs. |
| CORE-06 | Passive SDN parse/import/validation/serialization; malformed schema/data and bounds; data never executes as source by accident. |
| CORE-07 | Native SHS file and inline script common entry, pipes/redirection/quoting/args/env/status/error and cleanup; compare portable bootstrap corpus; compiled SHS route qualified separately if offered. |
| CORE-08 | SSpec discovery, assertions, pass/fail/skip semantics, filters, isolation and cleanup, error reporting; actual nonzero failing test. |
| CORE-09 | Host backend static/no optional runtime provider required; optional backend route demands installed provider/target and gives deterministic refusal when unavailable. |
| CORE-10 | New independent library/rules-only domain installs and uses ordinary Simple without changing executable. Required verifier cannot be bypassed through interpreter/JIT/release or stale cache. |
| CORE-11 | Provider with separate parser and verification/helper; inline/file parity and selected parse; invalid source/pair/ABI produce diagnostic before valid emit, no unrelated loaded provider. |
| CORE-12 | Debug/Spy real instrumentation/metadata on supported hosts; plain debug where unsupported; Release no Spy, same mandatory semantic outcomes. |
| CORE-13 | Self-hosted compiler produces correct next compiler with bound source/runtime/producer receipt; next compiler executes normal language and self-host probes. Warn on unfinished stage rather than declare success. |
| CORE-14 | P3/P4 same normalized semantic composition; P4a proof gate cannot be satisfied by stale status/override, tampered source/ABI or a different package artifact. |
| CORE-15 | Optional application command installed/uninstalled routes preserve args/stdout/exit and do not statically retain it; core commands still work in no-pack distribution. |

### 12.3 Per-domain and plugin acceptance

Apply to every profile in §6, with a source fixture inventory and explicit statuses (implemented/qualified/legacy/unsupported/proposed). No domain becomes “migrated” solely because a metadata row exists.

- **DSL-01**: actual Simple parser accepts compatible library/callback/macro form; no foreign parser artifact for L0/L1/V1/V2; ordinary and region form share host semantics.
- **DSL-02**: block and external file equivalence for declared common entry; same normalized AST/IR, mandatory diagnostics, explicit bindings, output or validated data; round-trip tooling exercised.
- **DSL-03**: lexical boundary controls for nested braces, strings, comments, interpolation, raw text, shell heredoc, UTF-8/CRLF, invalid captures and partial editor input; no accidental parsing of surrounding source.
- **DSL-04**: alias/shadowing/local same-name calls and qualified resolved symbol rules; unrelated code unaffected; malformed/unknown schema or missing mandatory helper refuse.
- **DSL-05**: positive and negative domain correctness examples (UI missing props, SQL bad binds, tile mismatch, RTL widths/drivers, model invalid transitions); no weakening to runtime-only checks when compilation requires validation.
- **DSL-06**: compiler, LSP and source execution use same parser/verification contract; editor incomplete status explicit, user runtime code not executed by semantic highlighting.
- **DSL-07**: actual descriptor, host ABI, target and domain IR versions match. Wrong or missing capabilities refuse before output. Static/dynamic admitted variants give equivalent semantic results. Backend-independent source builds with selected compatible target.
- **DSL-08**: manifest install, corrupt/missing artifact fail safely, version/content cache invalidation, selected session provider lifecycle/cancellation, no executable checksum change on compatible dynamic installation.
- **DSL-09**: legacy profile is retained until migration corpus proves syntax/meaning equivalence; generated source maps and meaningful diagnostics survive extraction/inlining.
- **DSL-10**: no optional domain load for domain-free input; frontend-only/editor operation does not load heavy artifact backend; explicit core trace and actual loaded library evidence.

### 12.4 Closure/performance metrics and CI ratchet

| Metric | Initial | Final hard/conditional target |
|---|---|---|
| Unique compiled core .spl incl generated and mandatory components | Measured baseline, then 1,200 | ≤1,000 per qualified host/profile, temporary documented Spy delta until converged |
| Core selected-source closure | Measure all selected sources and reason paths | No unexplained optional roots; shrink alongside code-bearing count |
| Non-host backend implementation retained | 0 | 0 (excluding small generic contracts; host selection explained) |
| Optional DSL implementation retained | 0 in domain-free core | 0, except required SHS/SDN service and generic contracts |
| Optional unrelated application implementation retained | 0 | 0 |
| Optional domain/backend loads during core run/build without selected optional domain | 0 verified | 0 |
| Mandatory feature and known regression corpus | All required tests | PASS, with explicit unsupported host rows |
| Debug/Release parity | Same core semantic feature set | Required, distinct actual instrumentation/optimization |
| Core artifact/deployment size | Record measured bytes | Ratchet down; targets §2.4, no required-sidecar gaming |
| Cold/warm/one-file edit build | Direct measurement, equal conditions | No unexplained regression; material reduction against comparable baseline |
| Startup p50/p95, RSS/private/committed and peak metrics | Record actual host metrics | No material unexplained regression; report per mode, provider first demand separately |
| Worker and provider lifecycle | Timeout, crash/error and cleanup cases | No unbounded retained buffers/children, no silent retry pass |

Reuse `scripts/check/check-startup-size-performance-audit.shs`, `check-startup-perf-budget.shs`, `check-cross-language-perf.shs`, existing native link attribution and compiler perf evidence harnesses. Fix known timing/metric limitations: execute child directly with monotonic clocks; unavailable values are unavailable, not zero; enough repeated interleaved samples for useful p95; distinguish true OS cold, fresh path vs warm cache; distinguish compiler process, application runtime, provider load and steady JIT. Include previous minimal app M00/M10/M20/M30 and common algorithms; do not compare their bytes to compiler itself. Record target/triple, source and producer/toolchain digests, runtime/loader flags, exact output/status, cache state, direct process timing and independent artifact verification.

Only closure counting and mandatory feature checks in ordinary build fast path; expensive reason graph, A/B cuts, full attribution, link map/symbol inspection, formal diagnostics and performance calibration in diagnostic/CI outputs. Required preflight checks remain active always. Ratchet new static edges via existing architecture lint/MDSOC/CI; use explicit exceptions with owner, why, affected files, measured size/cost, test IDs and expiry. Prefer machine-enforced architecture constraints over stale comments. Comments on limits explain **why**, units and boundary failure behavior, and reference executable tests/evidence; update when limits change. No unused blanket allow or arbitrary count inflation.

### 12.5 Defect prevention and docs

When a closure, linker, plugin compatibility or bootstrap regression is found, reproduce with exact revision/artifact/input, record a bug ID and affected owner, preserve minimal positive and failing case, add SSpec or focused integration/architecture regression, fix root cause rather than disable guard, add traceability binding to the existing bug database and EADR/architecture check, then verify and close. For timeout/leak/worker errors record actual exit/status, process cleanup, bounded logs and memory receipts with provenance; retain no false PASS. Update comments on nonobvious limits (source roots, ABI buffers, cache admission, parse depth, callback time/memory) along with executable checks.

Repository documents to update under existing owners:

- DSL prior plan/TLDR and .spipe status; per-domain migration inventory and package roles, feature map, source extension reference and compiler/LSP shared service spec.
- Existing minimal binary/startup optimization plan, closure and release performance receipt/schema docs; document 1,000-file target and evidence boundaries.
- Existing domain backend DSL/TLA+/Lean verification plan, target contracts, mandatory-vs-optional verification and Stile docs; preserve robust/debug policies.
- Existing bootstrap seven-phase design, shared Phase 3/4 build guide, bootstrap options, verification docs, actual platform coverage, protected script labels/seals and legacy mappings.
- Package registry, provider SDK manifest ABI and package format docs; no extra archive/registry hierarchy.
- CLI help and main README: default built-in Simple/SDN/SHS/compiler/interpreter/JIT/loader/test, how to install optional providers, tool routing, debug/release artifacts and support matrix. Generated docs follow actual manifest/receipts, not aspirational claims.

## 13. Definition of done

Deliver a default Simple core with the required complete function set and host backend static, Debug/Spy and Release qualified by actual artifacts. Default product code-bearing source count targets 1,000, with closure and retained bytes explained. Ordinary code requires no optional domain implementation. Every DSL has a documented classification in the matrix, prefers existing syntax/parser and typed library/macros/rules, uses helper only when needed and selects a foreign grammar only for actual incompatible syntax. Declared block/file common entries work equivalently. Package roles are independent; paired emission uses actual compatible providers. Shared LSP analysis does not duplicate semantics or load backend for normal editor operations. Current protected SHS P3/P4 flow migrates to agreed seven phases without breaking proof chain, static host composition or deployment. User-facing results report unsupported/unmeasured rows honestly. All acceptance gates and regression tests bind actual source, compiler, artifact and runtime identities.

**Result expected:** a complete, smaller and faster Simple language engine; extensibility no longer means every DSL, backend or ecosystem tool is linked into every default compiler.

---

## 14. Evidence and reference index

### 14.1 Prior consolidated plans

- [Simple DSL, Frontend, LSP, and Backend Plugin Architecture (Dec 1)](https://chatgpt.com/library?file_id=libfile_fde3_f-9afcf47448a08191a0463b0a44c76f99_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — D01–D14, E0–E4, M0–M8, parser/verification/entry/container contracts.
- [Simple optimization plan (Dec 1)](https://chatgpt.com/library?file_id=libfile_fde3_f-2c4aed62a0d881919b8c450ae1eef71b_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — product versus app-size metrics, runtime closure, startup path, native/platform parity.
- [Simple domain backend DSL extension & deterministic verification plan](https://chatgpt.com/library?file_id=libfile_fde3_f-0e804781fde08191ae05c6871beaa18b_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — mandatory checks, C0–C4, TLA+/Lean, EADR/MDSOC and shared verification.

### 14.2 Pinned source and reports

All below at inspected commit `c8546cb04bd272aed0719d058b2072114ac8fb9a` unless noted.

1. [Release commit](https://github.com/ormastes/simple/commit/c8546cb04bd272aed0719d058b2072114ac8fb9a)
2. [DSL frontend/backend plan](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md), [implementation state](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/.spipe/dsl-frontend-backend-plugin/state.md)
3. [M7 profile inventory](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/01_research/compiler/dsl_plugin/m7_migration_inventory_2026-12-02.md), [M2 source views](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/01_research/compiler/dsl_plugin/m2_source_view_inventory_2026-12-02.md), [M3 SQL](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/01_research/compiler/dsl_plugin/m3_sql_inventory_2026-12-02.md)
4. [Profile catalog](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl), [default block composition](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/compiler/15.blocks/blocks/default_composition.spl)
5. [CLI main/help imports](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/app/cli/_CliMain/main_and_help.spl), [bootstrap main](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/app/cli/bootstrap_main.spl)
6. [Host-only overlay](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/compositions/backends_host_only/plugins/backend_registry/full_static_backend_registry.spl), [entry closure](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/compiler/80.driver/driver_entry_closure_core.spl)
7. [Existing SHS phase runner](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/scripts/bootstrap/build-phase3-phase4.shs), [native host link policy](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/scripts/bootstrap/stage3-native-host-link-policy.sdn), [seven-phase redesign](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/03_plan/infra/bootstrap/bootstrap_7phase_redesign_2026-12-01.md)
8. [Shared Phase 3/4 guide](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/07_guide/tooling/phase3_phase4_shared_build.md), [backend dynamic build groups](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/05_design/compiler/backend_dynamic_plugin_build_groups.md)
9. [SHS shell implementation](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/os/apps/shell/shell_script.spl), [hosted SHS entry](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/app/shs/main.spl), [Stile legacy domain](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/lib/common/tile/stile_domain.spl)
10. [Dec 2 bootstrap unit/cache performance report](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/08_tracking/bug/bootstrap_unit_slowdown_cache_explosion_2026-12-02.md), [Debug/Spy & Release performance](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/08_tracking/bug/bootstrap_debug_spy_and_release_perf_2026-12-02.md)
11. [Native link attribution producer](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/scripts/check/produce-native-link-attribution.shs), [ELF section GC](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/src/compiler/70.backend/linker/elf/section_gc.spl)
12. [Registry/package distribution](https://github.com/ormastes/simple/blob/c8546cb04bd272aed0719d058b2072114ac8fb9a/doc/05_design/infra/simple_registry_package_distribution.md)
13. [Latest observed merge #13666](https://github.com/ormastes/simple/commit/769c0425d5b94db495241a12543ab2516dde833e), [native file receipt ranking](https://github.com/ormastes/simple/blob/769c0425d5b94db495241a12543ab2516dde833e/src/app/compiler_perf/native_file_receipt_rank.spl).

### 14.3 External design precedents

These are architecture references, not new dependencies or evidence that Simple already implements them:

- [MLIR DialectRegistry](https://mlir.llvm.org/doxygen/classmlir_1_1DialectRegistry.html): separates registration/discovery from loaded dialect instances; use as precedent for keeping a tiny descriptor catalog separate from provider code.
- [Rust compiler incremental queries](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation-in-detail.html): records explicit computation dependencies and reuses unchanged results; apply the principle to existing Simple revision/HIR/provider/rule receipts rather than importing the Rust compiler.
- [LLD 14 release notes](https://releases.llvm.org/14.0.0/tools/lld/docs/ReleaseNotes.html): ELF archive/lazy member extraction reason and link map/cross-reference diagnostics; integrate into actual platform-specific link attribution when supported.
