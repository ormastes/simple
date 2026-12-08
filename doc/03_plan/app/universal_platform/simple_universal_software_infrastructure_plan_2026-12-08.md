# Simple Universal Software Infrastructure
## Production application platform, MDSOC+ architecture, feature inventory, performance design and implementation plan

**Final design proposal — 2026-12-08**  
Target: `ormastes/simple`, `release/1.0.0`, and sibling application projects.  
Status: architecture, requirements and delivery plan; not a claim of completed implementation.

## 0. Executive decisions

1. Build a universal application platform, not hundreds of independent frameworks. A capability has one canonical implementation owner, many public facades, and multiple interchangeable presentation adapters.
2. Every interactive application ships by default with **TUI and GUI**, with a common native desktop, web and mobile presentation contract, plus a non-visual **semantic textual interface for LLMs**, a scriptable CLI, and a typed programmatic API. Headless services ship semantic administration surfaces. Native desktop is Windows, Linux and macOS; mobile is Android/iOS and responsive web; SimpleOS and other supported hosts use the same contracts subject to declared device capability. No app is considered cross-platform qualified merely because one renderer can display a frame.
3. Keep Simple IDE as the common workbench composition root. Office, Notes, mail, ERP, creative tools and game development are profiles/capsules of that workbench and also launch independently as thin applications. Browser, terminal and Caret attach to the same live session when authorized, not duplicate application state.
4. Organize software using MDSOC+ (MDSOC as the outer architecture, typed ECS/composition for entity-centric models, plus specialized data structures for compute). Separate features, domain, platform, resource profile and execution backend, with explicit ownership of intersections.
5. Use existing Simple libraries: editor, LSP/DAP, T32/Caret, UI/Engine2D/Engine3D, Office data and formula modules, IMAP/SMTP, Notes, scientific/matrix libraries, game APIs, codecs, DB, storage and runtime. **Do not create replacement stacks with new names.**
6. Make UI responsive by construction: asynchronous I/O and task pipelines, short UI-thread work, virtualized controls, incremental invalidation and cancellation, bounded memory/queues, SIMD and GPU dispatch according to measured crossover points. Pure CPU computations may remain synchronous within their owning worker.
7. Target performance and responsiveness exceeding the best comparable reference products on a published workload suite. Separate product quality from performance, use equally capable outputs and comparable settings, and never claim victory before measured and reproducible receipts.
8. Qualify releases by SSpec semantic workflows, format fidelity, reference-product tests, recovery, accessibility and real native execution. Existing demo, fixture, generated screenshot or source receipt does not equal a production feature.

### Product qualification model

| Grade | Evidence |
|---|---|
| D0 | Requirement only |
| D1 | Source present, API/model exists |
| D2 | Behavior verified by unit/property tests |
| D3 | Real subsystem integration with persistent state and providers |
| D4 | Usable product workflow on designated interfaces; real user input and render/audio/output evidence |
| D5 | Production qualification: recovery, security, interoperability, performance, platform support, release artifacts |
| D6 | Competitive parity or superiority demonstrated on agreed reference workload suite |

Report a grade per feature × platform × execution backend, not an average that masks failure. Keep historical simply F/U/P estimates separate from qualification. Unsupported features are explicit, not displayed as successful placeholders.

## 1. Audit baseline and reuse obligations

Source inspection on 2026-12-08, supplemented by the project's August Office/enterprise audit and existing game design. The following evidence is from source/documents; no new native build or timing run was performed in this planning turn.

| Existing owner or evidence | Current implementation / limitation | Required migration |
|---|---|---|
| `src/app/ide/main.spl`, `src/app/editor`, `src/lib/editor` | IDE now routes native, SDL, HTML GUI, TUI, single-frame rendering, semantic access; older branch audit saying IDE only prints readiness is no longer universally true | Make persistent workbench default, finish lifecycle and plugin/profile composition |
| `simple-ide` sibling | Editor, LSP/DAP, test runner, Office and dashboard modules; metadata lists planned explorer/SCM; renderers may differ from parent | Inventory duplicates and divergent definitions; nominate actual owner, replace stale copies with versioned imports |
| `src/app/office`, Office feature ledger | Writer/Calc/Slides/Mail/Planner launcher; Calc has TUI, GUI and access hosts; notes/publisher/Base were model-only in ledger; source breadth exceeds product UI | Bring all to the common host, prove actual workflows, do not reimplement models |
| `src/app/office/office_api.spl` | Existing macro API, spreadsheet queries/pivots/charts, document operations, mail merge, revisions, ERP bridge | Evolve into typed application command facades; keep compatibility exports |
| `src/app/office/sheets/math_bridge.spl`, language `@`, math DSL/scilib | Math bridge documented partial; matrix/operator and backend work already exists; some earlier scilib tests used mock backend | Resolve canonical linalg owner; test real numeric providers and add worksheet matrix semantics |
| `std.nogc_sync_mut.imap`, `std.nogc_sync_mut.smtp`, `app.llm_caret.infra_mail` | Actual IMAP/SMTP builders/parsers, TLS/TCP reuse; Caret mail list/read/send; inspected source documents live STARTTLS handoff missing for port 587 | Reuse protocol libraries and move async ownership; qualify secure submission, provider auth, sync |
| `tools/mail-cli` | Existing shell/curl-based mail commands; credential helper | Preserve CLI behavior through shared service, not a second mail engine |
| `src/app/office/notes/{notebook,search,tags,page_template}.spl` | Markdown-backed RichDocument notebook, manifest save/load, search scans all pages, tags/templates | Reuse document model/Markdown parser; indexed vault and stable note/block IDs; add all views |
| Editor Markdown/wiki modules | Existing wiki links/index, quickfix and preview | Share link resolver and indexes with Notes/Docs/IDE; no second Markdown parser |
| `src/lib/common/drawing/document.spl`, `src/lib/nogc_sync_mut/drawing/tool_app.spl` | Raster layers, opacity, blend modes, tools, selection/undo state; stroke methods inspected update state without painting directly | Wire actual brush compositor, shared asset and graph engine, verify edits |
| `src/lib/nogc_async_mut/editor/app.spl` | Scene tree, inspector, selection, asset browser, play/editor modes, event state | Reuse scene/game editor in IDE profile and connect real world/frame loop |
| `src/lib/common/audio/wav_encode.spl`, `src/lib/common/engine/audio/sound_synth.spl` | PCM16/f32 WAV and deterministic synthesis; audio mixer state exists | One DSP/audio graph for sound, music, video, games and browser |
| `simple-erp`, UBS, parent enterprise modules | Domain kernels, guarded writes, event log, balance math, queue, demo durability; durable log uses illustrative checksum | Central journal, qualified DB transactions, audit and policy; no second ledger |
| `simply/data/registry.sdn`, project proofs | Historical F/U/P estimates; IDE/ERP listed unverified at observed November 30 revision; pinned beta blocker reported | Current build and platform receipts; reconcile feature catalog with this plan |

Existing project docs and source links are listed in §22. Prior game framework plan identifies concrete runner/asset/physics limitations (e.g. 2D single-frame path, asset facade placeholder and capsule/box collision gaps) that must be closed before declaring the game editor production ready. Revalidate every dated finding against the target commit at task start; retain the status difference between historical report and current source.

## 2. Universal architecture

### 2.1 Dependency direction and feature composition

```mermaid
flowchart TD
    P[Application profiles and domain packs] --> W[Common Workbench]
    P --> D[Domain command and query contracts]
    W --> S[Semantic UI and view model]
    S --> D
    D --> K[Application kernel]
    K --> E[Reusable specialist engines]
    E --> R[Simple runtime and platform services]
    S --> A[Desktop / web / mobile / TUI adapters]
    A --> R
```

Application-specific rules are injected into the kernel through typed ports; the kernel does not import application implementations. Presentation adapters consume semantic view models and submit commands. Engines do not know a product name or frontend. Avoid a giant base class and a universal database schema; define bounded contexts with typed contracts. ECS is for data-oriented composition, not a mandate to store every string, matrix, ledger or mesh as ECS components.

### 2.2 MDSOC+ dimensions

| Dimension | Examples | Ownership constraint |
|---|---|---|
| Domain (D) | office, media, developer, business, science, engineering | Own business nouns, invariants and canonical state |
| Feature (F) | edit, import, export, search, save, collaboration, analyze, playtest | Feature capsule owns cross-layer realization and SSpec |
| Layer (L) | model, application, provider, view, platform | Dependency direction verified |
| Presentation (V) | TUI, native, web, mobile, semantic, CLI, API | No duplicate domain rules |
| Execution (E) | scalar, SIMD, CPU parallel, GPU, remote | Same documented result contract |
| Resource profile (M) | no-GC async mutable, sync/GC facades, no-alloc real time | Match ownership/effects; no duplicate equivalent logic |
| Deployment (H) | local, server, offline, cloud, embedded | Capability-negotiated providers |
| Assurance (Q) | tests, formal invariants, benchmarks, telemetry | Evidence bound to feature IDs and actual artifact |
| Locale/accessibility (I) | language, script, units, screen reader, input mode | Shared localization and semantic UI systems |

Example: Calc matrix multiplication belongs to Office/Calc feature MAT; shared linalg owns numeric GEMM; a GPU provider implements an interchangeable kernel; Calc owns cell-error and spill semantics; the GUI/TUI/LLM adapters show the same result. No GPU-specific spreadsheet engine.

### 2.3 Canonical ownership map

Names below are **logical target capabilities**, not authorization to make new directories. Map existing paths in Phase 0 and extend/reexport where possible.

| Capability owner | Reusers | Canonical contract |
|---|---|---|
| Workbench/editor host | all tools | workspace, tab, dock, command, task, session |
| Typed semantic UI | all interactive apps, T32, Caret | role/state/actions/IDs, snapshot/diff, input |
| Document and text engine | code, notes, Writer, Slides, web | UTF-8 storage, rope/piece tree, rich blocks, style runs |
| Typography/layout | documents, browser, graphics, game HUD | graphemes, shaping, glyph cache, page/box layout |
| Command/transactions | all edits, automation | validate, preview, apply, inverse, revision, append |
| Document and asset repository | all products | IDs, revisions, chunks, recovery, import/export |
| Search/index/graph | IDE, notes, mail, ERP, assets | FTS, metadata, link graph, incremental jobs |
| Table/query | Calc, ERP, Base, finance, BI | typed columns, predicates, joins, aggregations |
| Math/tensor/linalg | Calc, ML, simulation, CAD, audio/image | shapes, strides, stable numeric contracts |
| Scene and geometry | Slides, Draw, game, CAD, 3D | transforms, scene IDs, path/mesh operations |
| Raster/color | Image, Photo, Office, video, game | tiles, filters, ICC, image composition |
| Timeline/media | audio, music, video, slides, 3D animation | tracks, clips, keyframes, clocks, sample/frame alignment |
| Audio DSP/graph | game, DAW, video, calls, accessibility | sample blocks, graph nodes, routing, device I/O |
| Codec/container | all media apps, browser | typed streaming decode/encode, metadata |
| Business kernel | ERP, CRM, POS, booking, domain packs | typed money, journal, policy, workflows |
| Identity/access | all services, plugin and agent access | scoped grants, principal, audit |
| Collaboration/sync | docs, code, game, tasks, assets | typed operations, versions, conflict contracts |
| Transport | mail, browser, DB, sync, game | existing protocol facades, asynchronous providers |
| Rendering and device HAL | all visual/audio apps | Engine2D/3D, surfaces, input, GPU, device |
| Distribution | all products | SPK/registry, signed releases, update/rollback |

### 2.4 No-duplication policy

* Create an SDN capability-owner registry with stable ID, symbols, owning package, version, supported effects/profiles, known consumers, replacement paths, test links and statuses.
* Before adding a module, search the registry and repository including siblings. Record reuse decisions in ADR; new canonical owner only if semantics or missing capability justify it. Similar classes are not proof of equivalence: compare behavior, types, lifetime, algorithms and formats.
* Lint resolved import graph and linked symbol ownership; prohibit reverse layer dependencies, duplicate registered capabilities and product-specific versions of shared algorithms. Static analysis reports near-duplicates for human review rather than auto-deleting code.
* Freeze public compatibility fixtures; migrate consumer by consumer; use adapters and deprecation periods; remove old implementations only after parity and migration receipts. Reexports must not introduce circular dependencies.
* For shared operation and service ownership prefer `nogc_async_mut`; compatible synchronous and GC profiles forward through existing adapters. Keep pure algorithms in neutral common; real-time callbacks use bounded no-alloc lanes. Resolve actual import graph: an async facade forwarding to sync is not automatically async.
* Keep parser, LSP, HIR/MIR, compiler/build-runner ownership with their existing systems. UI plugins consume APIs; no duplicate parser/semantic index.
* Do not duplicate whole document, scene or database state per frontend. A render cache or bounded projection is not an alternate source of truth.
* Use shared library version pinning, SPK package manifests and dependency contracts across sibling repositories. Parent and standalone repos must not silently fork implementations.
* Compile-time MDSOC checks should be incremental; deeper graph and duplication audits run in analytic CI, not the hot UI or compiler startup path.

## 3. Every application has all interfaces by default

### 3.1 Interface contract

| Surface | Required behavior |
|---|---|
| TUI | First-class keyboard-driven application, menus/command palette, virtualized tables/tree/text, focus, search, status, dialogs, async jobs; textual representations of graphics/audio |
| Desktop GUI | Native windows, docking, pointer/pen/keyboard, accessibility, clipboard/IME, multi-window, DPI and screen scaling, local files |
| Web GUI | Responsive browser UI with portable HTML/Canvas/WebGPU or existing engine adapter; local/remote data, offline cache, capability fallback |
| Mobile GUI | Touch-first adaptive panels, portrait/landscape, soft keyboard, gestures with alternatives, safe area, share and picker, suspend/resume, battery/thermal controls |
| LLM semantic text | Compact tree/table/list, stable IDs, action discovery, typed parameters, bounded query, patch/diff, provenance, actual outcome |
| CLI/headless | Deterministic commands, composable stdin/stdout, JSON/SDN, errors on stderr, exit result and cancellation, background job status |
| Programmatic API | Typed same commands/queries, lifecycle, operation IDs, result errors; local and authorized remote adapters |

A graphics-heavy product still needs a functional TUI for project/asset browsing, property edits, filters, scene transforms, timeline/timecode, exports and jobs. It need not fake pixel-level drawing with characters. A semantic action can identify an actual pixel/region/stroke if the domain supports it, while pixels or waveforms are optional evidence. Mobile may have progressively disclosed layouts and scoped workflows rather than desktop menus shrunk to 320 px; full core tasks remain available, and device-specific limitations are declared rather than silently omitted.

Default launch proposal (aliases only after inventory):
```text
simple ide                 # normal interactive platform default, TUI if terminal-only
simple ide --tui
simple office calc --gui
simple notes --web
simple image --mobile      # mobile profile/emulation on hosts; actual native package on device
simple app session list
simple app session attach <session> --surface=tui
simple app session attach <session> --surface=semantic
simple app view <session> --format=text
simple app query <session> --role=table --limit=30
simple app actions <session> --target=<stable-id>
simple app act <session> --action=<id> --input-file operation.sdn
simple app job list
```
Preserve existing simple commands and T32/Caret grammar via aliases/adapters; this is not a new parallel CLI. GUI starts on graphical desktop, TUI in terminal-only context, while both are installed and explicit flags always work. Embed profiles in IDE or launch separately using the same session library. Web/mobile build from the same commands rather than porting business logic to JS/Kotlin/Swift. OS-specific device and widget adapters are allowed at boundaries.

### 3.2 Session architecture and state

```mermaid
flowchart TD
    U[GUI / TUI / mobile / browser] --> A[Authenticated attachment]
    L[LLM / CLI / script] --> A
    A --> C[Command dispatcher and revisions]
    C --> K[Authoritative application session]
    K --> B[Bounded async engines]
    K --> V[Semantic snapshot and diffs]
    V --> U
    V --> L
```

Session is identified by product, document/workspace, principal and session generation; a separate view attachment holds UI layout, scroll and focus. Canonical document revision increments on successful commit. Multiple authorized views observe same revision. Close view detaches; close session cancels scoped work and durably checkpoints. Transfer control explicitly. A crashed provider is restarted or marked unavailable; stale actions cannot target a recycled node ID. Remote attachments require authentication and scope; content is not authority.

Extend existing common.ui.access, typed UI manifests, UiAccessSnapshot, WinTextSnapshot and T32/Caret adapters. Keep accessibility trees grounded in live model/render state. Generated manifests describe typed commands, validation, input effects and granted scopes. Never separate hand-written JSON from a second tree. Optional pixel captures and textual diffs share the same revision and timebase.

### 3.3 Semantic API specification (illustrative, not existing syntax)

```text
describe(session, options) -> ViewSnapshot
query(session, selector, revision?, cursor?, limit) -> SelectionPage
actions(session, node_id, revision) -> ActionDescriptor[]
preview(command, expected_revision) -> ChangeSet | TypedError
execute(command, expected_revision, operation_id, grant) -> CommandReceipt
subscribe(session, since_revision) -> BoundedDiffStream
job_status(job_id) -> JobState
cancel(job_id) -> CancellationReceipt
capture(session, revision, region?, kind) -> EvidenceArtifact
```

* IDs: stable entity/document/node IDs with owner and generation; no index-derived identity; row/cell IDs may be typed dynamic families.
* Output: compact human text by default, JSON/SDN for machine use, cursor pagination, max rows/bytes/depth; typed error reasons, ambiguity, stale revision, unauthorized, unsupported and timeout.
* Actions: inspect/search/read are distinct from mutating commands. Mutations share validation, revision checks, undo/transaction policy. Preview changes and obtain appropriate user authorization for externally visible or irreversible effects (send mail, financial posts, publishing). Do not let a document or email instruct the agent to use privileges.
* Compact LLM workflows: query `role=cell` and get address/value/formula; list note backlinks; inspect selected scene components; read timeline samples; request a render/clip only when needed. Expose high-level operations instead of coordinate clicking.
* Share rich semantic output with T32 where types agree, not debugger privileges. Use Caret plugins and smux existing views; runtime/agent logs include app, command, session, revision and result without logging sensitive content.
* Semantic-only mode lazily avoids frontend activation, framebuffer readbacks and GPU initialization. A visual attachment materializes on request without restarting session.

### 3.4 App lifecycle and extension API

Manifest declares app/profile, feature IDs, contribution points, file handlers, command schemas, views, dependencies, grants, runtime profiles, dynamic modules, compatible versions, lazy activation triggers and evidence. A thin executable may load only requested modules. Shared extension service provides lifecycle/activation, cancellation, resource budgets, diagnostics, configuration, per-workspace trust, interop adapters and crash isolation. The marketplace/registry can come after stable signed package and uninstall lifecycle.

## 4. High responsiveness and fully asynchronous UI

### 4.1 Execution design

```mermaid
flowchart LR
    I[Input events] --> U[UI reducer]
    U --> V[Visible state / frame]
    U --> J[Priority job scheduler]
    J --> W[Workers / I/O / GPU]
    W --> R[Revision-tagged result]
    R --> U
```

UI loop is the only owner of visible focus, layout and input state. It handles immediate action feedback and enqueues work; the domain session owns mutations and emits committed deltas. An optimistic preview is explicitly pending and can roll back. No disk read, network wait, compiler, decoding, shader compilation, large sort, search index update, spreadsheet recalculation, DB query or ML inference may block it. A separate present/render lane consumes immutable snapshots and can skip obsolete intermediate frames.

Job stages:
1. Capture input; produce intent and immediate feedback.
2. Schedule bounded tasks with dependency DAG, deadline, resource budget, revision, cancellation scope and priority.
3. Await async I/O on the existing reactor; run compute in CPU pool; submit GPU jobs to backend queues; use a bounded blocking-provider pool only for unavoidable host calls.
4. Tag outputs by generation/revision; publish only if still valid. For durable writes use transactional compare-and-commit, not last-completed wins.
5. Invalidate changed rows/tiles/nodes only; layout and paint incremental; present; recycle after fences.
6. On errors, expose progress, cancellation/retry or typed terminal status. Never report success on timeout before a write outcome is determined.

Priority: urgent input/present > interactive queries > visible preview > save/transaction protection > background indexing/export/compilation. Real-time audio has its own reserved thread and deadlines, not a low-priority worker. Critical persistence cannot starve. Use fair queues and aging, coalesce rapid pointer/typing/scroll requests when semantically safe, backpressure and cancellation. No unbounded per-cell tasks or GPU command submission. Avoid global locks across awaits, cap tasks and memory per tenant/workspace, record submit/wait/execute/present times separately.

### 4.2 Incremental data structures

| Workflow | Design |
|---|---|
| Code and prose editing | UTF-8 rope/piece tree, line/byte indexes, incremental parse; UTF-16 conversions only for external boundary semantics |
| UI | Stable node keys, bounded tree diff, virtual list/tree/grid, cached measure/layout, damage tracking |
| Office pagination | Incremental page break cache with invalidation propagation only when necessary |
| Calc | Sparse tiled grid, range-aware reverse dependency graph, versioned computed values, batched recalculation |
| Notes/mail | Inverted index, normalized Unicode and CJK tokenizer, incremental backlinks, lazy attachments, metadata index |
| Images | Tiled buffers, mipmaps, copy-on-write undo, dirty tile graph, out-of-core tiles |
| 3D | ECS SoA transforms, sparse sets, BVHs, instancing, LOD, streaming, spatial queries |
| Audio/video | Ring buffers, multiresolution waveforms, indexed seeks, proxies, frame caches |
| ERP | Indexed typed queries, pagination, materialized read projections, transactional outbox |

Use stable handles for long-lived entities, generation-aware pool indices for hot traversal, array/SoA for dense components, maps for sparse lookup; match existing pointer/profile design rather than inventing replacements. Measure memory and copy amplification, not just speed. Cap caches by bytes, trim under memory pressure, reuse immutable font/assets and shared compiled GPU kernels across applications where safe.

### 4.3 CPU SIMD and GPU offload

One typed kernel registry for math, text/scan, media, rendering and scientific operations. Each kernel documents dtype, bounds, stride/layout, precision, determinism class, scratch bytes, supported widths, scalar reference, providers and crossover profile. Specializations belong to engine, not application.

| Platform | SIMD lane | GPU lane |
|---|---|---|
| x86-64 | SSE2 baseline, AVX2/AVX-512 when supported and faster | Vulkan/DirectX or supported CUDA |
| ARM64 | NEON; SVE/SVE2 where available | Vulkan, Metal, supported CUDA |
| RISC-V | RVV with variable vector length where implemented | Device-specific provider if qualified |
| Web | Wasm SIMD when supported | WebGPU; fallback CPU |
| Mobile | NEON or target SIMD | Metal/Vulkan/WebGPU where allowed |
| Generic / simple target | Portable scalar | None until qualified |

Select once per operation/batch using capability and calibrated cost, not per element. GPU use is profitable when:
`T_submit + T_transfer_in + T_kernel + T_sync + T_transfer_out < T_CPU`
and deadlines, quality and memory limits hold. Keep resident chains on GPU, batch independently ready tiles/blocks/cells, use staging buffers and async fences; avoid forced readbacks on UI path. Small requests should use scalar/SIMD. GPU fallback must preserve semantics and not hang the UI; reject unsupported precision rather than silently reduce it. Shared process/device context and shader/kernel cache per authorized device service, with isolation and resource quotas. Lazy activation for note/mail/TUI/CLI. No promise of CUDA on unsupported devices.

Use Simple tags/config and existing compiler policies for SIMD/offload, not hand-copy application variants. CPU native path remains fully functional. FP64 support and accuracy vary by GPU; financial decimal never silently uses approximate FP32/FP16. Use deterministic reduction order when required, explicitly disclose performance/accuracy modes. Calibrate thresholds per backend, device, shape, dtype and resident/transfer state. Track energy/thermal throttling on mobile.

### 4.4 Proposed responsiveness SLOs (reference hardware; to measure)

| Metric | Goal |
|---|---|
| Input-to-immediate-feedback p95 | ≤16.7 ms at 60 Hz; ≤8.3 ms in 120 Hz qualified mode |
| UI dispatch/reducer p99 | ≤2 ms excluding OS scheduling; instrument long tasks |
| Frame deadline miss | <1% on declared interactive workload |
| Command palette / local indexed search first result p95 | ≤50 ms |
| Small edit delta visibility p95 | ≤16.7 ms |
| Semantic snapshot/query p95 (bounded page) | ≤50 ms local, measure transport separately |
| Warm app/profile activation | ≤150 ms for light profiles |
| Cold first interactive IDE/Notes/basic Office | ≤500 ms target on fast reference SSD machine; publish OS/cache details |
| Large job | progress within 100 ms, cancellable when operation allows, no UI starvation |
| Background indexing / compile | responsiveness budgets maintained under CPU/GPU pressure |
| Audio | zero xruns for qualified 48 kHz/128-frame real-time workload and 60-minute session |
| Resource use | memory and idle power below matched reference median; publish peak RSS/VRAM and cache caps |

These are targets, not guarantees for all devices. "Responsive" includes async data arrival and adaptive layout. Profile low-end mobile, CPU-only, integrated GPU and discrete GPU independently. Test user latency while save, index, compile/LLM and renderer run concurrently.

## 5. Shared production features required for every product

| ID family | Mandatory capabilities |
|---|---|
| UAK-SESSION | open/new/close, recent, workspace switching, session resume, single-owner state, multi-view attachment |
| UAK-EDIT | versioned command/undo/redo, selection, clipboard, search/replace, typed action errors, bulk edit |
| UAK-DOC | stable IDs, native format, import/export, atomic save, autosave journal, recovery, file watcher, merge |
| UAK-UI | keyboard, focus, touch, IME, RTL/CJK, high DPI, themes, adaptive panels, screen readers, contextual help |
| UAK-TASK | async job progress, cancel, timeout, retry, bounded queues, crash isolation |
| UAK-SEARCH | metadata, FTS, incremental indexing, ranked/filter results, provenance |
| UAK-SYNC | offline-first cache, version history, explicit conflict, authorized sharing and collaboration |
| UAK-PLUGIN | manifest, permissions, lazy activation, extension API, compatibility, crash isolation, signed packages |
| UAK-SEC | identity, capability scopes, tenant/workspace isolation, safe import, secure storage, consent and audit |
| UAK-OPS | installer, update/rollback, backup/restore, metrics, crash report, resource budgets |
| UAK-AI | semantic interface, tool grants, preview/commit, verified output, no prompt-driven privilege escalation |
| UAK-TEST | SSpec, reference comparisons, performance budgets, traceability, platform evidence |

## 6. Developer and software-factory applications

### Simple IDE (VS Code / Zed / IntelliJ reference)

Reuse editor, LSP, DAP, T32, compiler, build/test runner, SCV/Git/JJ, Caret and smux.

- P0: project explorer, workspace/multi-root, tabs/splits, file operations, incremental highlighting, multi-cursor, undo, search/replace, symbol graph, completion, rename/refactor, diagnostics, terminal, breakpoints/watch/stack, test discovery/results/coverage, Git/JJ/SCV diff/stage/commit/history, settings/keymaps.
- P0: native/TUI/web/mobile editor shell, remote session access, stable semantic UI, offline project files, recovery, accessibility and CJK IME. Remote machine execution needs explicit authorization and isolated workspaces.
- P1: extension compatibility subset, TextMate/Tree-sitter, multiple languages, remote SSH/workspace, dev containers, notebook/IPYNB, task profiles, language tool installation, package registry, formatter and profiler.
- P1: Caret integrated multi-agent review; model/provider switching, tool and skill usage, worktree/file ownership, traceability MDSOC matrix, SSpec requirement/test navigation, Lean/TLA verification evidence, debug daemon status.
- P2: visual form designer, component designer, remote collaboration, data notebook, browser/devtools, CI/CD control plane, documentation publishing.
- Avoid embedding another IDE's renderer as the canonical model. Interoperability adapters can retain familiar keys and workflows with Simple's own distinct interface.

Gate: fresh installation opens a multi-language project, edit/refactor/build/test/debug/commit and restore; same verified state via TUI, native GUI, web, mobile and semantic client.

## 7. Office platform

Benchmark Word/Excel/PowerPoint, Google Docs/Sheets/Slides, LibreOffice Writer/Calc/Impress/Base/Draw/Math, ONLYOFFICE. Goal: native offline quality plus authorized multi-user workbench. Use existing Office APIs, track changes, conversion, launcher, Calc access, ERP bridge and typed UI. Do not treat existing test HTTP access server as production document hosting.

### 7.1 Writer
- Rich content model with stable blocks/spans; incremental pagination; styles/themes; page sections; headers/footers/numbering; tables, images, anchors, wraps; hyperlinks, math, embedded charts.
- Editing, selection, undo/redo, comments/review, track changes, compare/merge, TOC, footnotes/endnotes, bibliography, cross references, fields, forms, spell check/dictionaries, templates/mail merge.
- DOCX/ODT/Markdown/HTML/RTF/TXT import/export; PDF/print; retain unsupported elements or explicitly warn/deny lossy saves; complex-script/RTL layout.
- Live collaboration with revisions, optimistic local edits, conflict resolution and version history; enterprise data bindings.
- Source renderer and layout engine shared with Notes/Publisher/Slides where semantics match; no conversion of every rich doc into plain text for GUI.

### 7.2 Calc: spreadsheet + scientific matrix application
- Multi-sheet workbook and named ranges; references and structured tables; formulas, dates, text, statistical/financial functions; sorting/filtering, freeze panes, grouping, validation, charts, pivots, protection and what-if/solver; XLSX/ODS/CSV; compatibility and formatting fidelity.
- Correct native f64/decimal/date/time/error semantics; distinguish blanks, text, booleans, missing, NaN and errors according to compatibility profile. Fix native display path issues before qualification.
- Sparse tile/cell model, dependency graph with compressed range edges, dirty propagation, topological waves, SCC cycle detection and explicit iterative mode. Do not recompute all cells on each edit. Virtualize grid and batch large writes.
- Recalculation owns revision; background results cannot overwrite a newer cell edit. Publish a consistent workbook calculation snapshot or identify pending values, not mixed silent revisions.

#### Matrix operations (CALC-MAT)

Reuse the math bridge, Simple math DSL (`m{}`), language matrix operator `@`, scilib and canonical linalg providers. Workbook converts a typed range into a matrix view or materialized buffer only when needed. Calc owns formula compatibility, dimensions and spill placement; linalg owns calculation. Offer scientific extension names safely namespaced; preserve Excel/ODF semantics for imported formulas. Standard `MMULT`, `MINVERSE`, `MDETERM`, `MUNIT`, `TRANSPOSE` and `SUMPRODUCT` are required, not optional extras.

| Operation | Algorithm / contract |
|---|---|
| Vector and matrix add/subtract/scalar/elementwise | shape checks, broadcasting only under declared extension rules |
| Matrix multiplication / dot / batched multiplication | blocked GEMM, packing/cache tiles, SIMD microkernels, GPU GEMM for measured large/resident cases |
| Transpose | stride view when possible, tiled transpose when needed |
| Identity, diagonal, reshape, concat, slice | typed shape, alias-safe views, checked sizes |
| Determinant | pivoted LU; sign and scale handling |
| Solve Ax=b | pivoted LU; QR for least-squares; Cholesky for verified SPD |
| Inverse | solve against identity, report singular/ill-conditioned; prefer solve in guidance |
| Factorizations | LU, QR, Cholesky, SVD; sparse CSR/CSC and iterative solvers where applicable |
| Eigen and spectral tools | qualified algorithms and convergence/error status |
| Statistics | correlation/covariance, regression, PCA via stable QR/SVD; precision and missing-value policy |
| Numerical extensions | FFT, discretized math, optimization, tensor expressions, scientific plotting; share scilib |
| Finance | exact decimal, rounding and currency semantics; never offload to approximate float silently |

Matrix ranges have element type, row/column shape, strides, layout, origin workbook and revision. A spilled array is an atomic rectangular result: reject blocked cells without overwriting content; annotate origin/master and error reason; invalidate dependents using spill extent changes. Legacy array formulas retain compatibility; dynamic arrays and typed matrix named values are explicitly versioned.

Example worksheet (Excel-compatible target):
```text
A1:B2 = [[1,2],[3,4]]
D1:E2 = [[5,6],[7,8]]
G1 = MMULT(A1:B2,D1:E2)   # G1:H2 => [[19,22],[43,50]]
J1 = MDETERM(A1:B2)       # -2
K1 = TRANSPOSE(A1:B2)    # 2x2 result
```
SSpec checks exact integer oracle, valid spill, obstruction error, incompatible shape error, singular handling, non-contiguous ranges, cross-sheet dependencies, rollback, save/reopen and result parity across scalar/SIMD/GPU. Include near-singular, overflow, NaN, mixed/empty cell and large sparse fixtures; compare tolerances and residuals against mature linear algebra references. Benchmark 32/128/512/2048 sized matrices with memory limits, compare CPU/GPU transfer-inclusive and resident timings; spreadsheet UI must remain interactive during long work. Measure precision quality before faster comparisons.

### 7.3 Slides
WYSIWYG canvas with stable elements; master/theme/layout; actual thumbnail render; drag/resize/rotate/align/group/shape/text/table/chart; layered z-order, notes, sections, presenter; animations and transitions using common timeline; speaker media/captions, export PPTX/ODP/PDF/video; collaboration and accessibility.

### 7.4 Base, Draw, Math, Publisher, PDF and Planner
| App | Required features and owner reuse |
|---|---|
| Base | Typed SQL/query builder, forms, relationships, reports, migration/export, policy; use DB service, not private SQL engine |
| Draw | SVG/object editing, strokes/fills/paths, snapping, connectors, diagram/flowchart, layers; same vector scene engine |
| Math | Equation/units editor, LaTeX/MathML/Office math, Simple math block evaluation, graph; shared parser/rendering |
| Publisher | Multi-page layout, grid/guides, text wrapping, linked frames, styles, export/print, color profiles; Writer + vector engines |
| PDF | Viewing, extraction, search, annotations, forms, accessible text, page rearrangement, export; existing parser/rendering owners |
| Planner/calendar | Tasks, dependencies, recurrence, Kanban, timeline/Gantt, notifications, ICS/CalDAV interoperability, offline sync |
| Forms/surveys | Typed schemas, validation, branching, accessibility, export, reporting, consent; workflow/data engine |

### 7.5 Collaboration and Office/ERP integration
Extend existing typed UI and document versioning; operation semantics per data type. Text CRDT/OT design selected by tests, stable block IDs; spreadsheet same-cell conflicts explicit and consistent formula references; object edit leases/merge for geometry; binary assets conflict via versions. Presence is ephemeral and not a durable commit. Offline queue, reconnect, compaction, ACL, comment anchors, review and audit. WOPI-style file-host adapter if required, not a second storage service.

Typed Enterprise Data View (EDV): schema IDs, paging, filters, joins/aggregates, source revision, freshness, field/row authorization, provenance, refresh, draft ChangeSet, optimistic concurrency; reuse existing ERP bridge as legacy adapter. One end-to-end flow: CRM opportunity → Calc quote (including matrix pricing scenario if used) → Writer proposal → review → approved order → journal and inventory → versioned dashboard/Slides. No direct Office write bypass of ERP rules.

## 8. Mail: reuse existing IMAP/SMTP and Caret libraries

**Correction to earlier audit:** Simple does not lack mail protocols. The existing mail frontend is not fully wired to the available library/service implementations. Canonical communication owner must unify `std.*.imap`, `std.*.smtp`, existing TLS/TCP, Caret mail and shell mail CLI while preserving their public behavior.

| Feature | Required work |
|---|---|
| Account/profile | Multiple accounts, provider setup, OAuth2/token refresh where supported, native keychain/secrets, per-account permissions |
| Transport | Qualified IMAPS/SMTPS; finish actual STARTTLS provider gap and enforce encryption/cert validation; no silent downgrade or cleartext credentials |
| IMAP sync | UID/UIDVALIDITY, folders, flags, IDLE, pagination, reconnect, incremental/safe resync; protocol capability negotiation |
| MIME | RFC email parsing, HTML/plain multipart, encoding, charset, attachments, inline resources; bounded safe parsing |
| Compose | Drafts, rich/plain editor, recipients/CC/BCC, reply/forward, attachments, signature, preview, autosave |
| Delivery | Outbox and explicit send authorization, SMTP response/uncertain status, retry without blindly duplicating sends |
| Inbox | Threading, unified inbox, labels/tags, search, rules, filters, sort, spam handling and archive |
| Offline | Local encrypted cache, queued edits, conflict reconciliation, background sync |
| Privacy | Render untrusted HTML safely, remote images opt-in, attachment validation, data redaction |
| Collaboration | Contacts, address book, calendar invites, ICS, task conversion, governed links to ERP and Notes |
| Interfaces | TUI inbox/compose, desktop/web/mobile, semantic list/read/draft/send with grants, CLI compatible with existing mail operations |

Mail protocol ownership migrates behind async transport; keep sync facades and shell adapter while enforcing the same error contract. Do not duplicate parsers in Office and Caret. Test against fixture servers plus explicitly authorized provider accounts; no actual external sends in automated test suites. Test partial replies, disconnect, cancellation, reconnect, Unicode and large attachments. Compare Thunderbird/Outlook/Gmail workflows and startup, cache/search, sync throughput.

## 9. Simple Notes vs Obsidian, Joplin, Logseq, OneNote, Notion

### 9.1 Current status

Office Notes already contains Markdown-backed notebook/section/page storage, templates, tags and search. The current source search performs case-insensitive substring scanning through pages. The historical feature ledger describes no standalone TUI/GUI/web host for Notes. Existing editor Markdown/wiki features provide important donors. Keep notebook-style views and provide vault/block-oriented views on the same document repository.

| Feature | Obsidian/Joplin/Logseq/OneNote/Notion benchmark | Simple requirement |
|---|---|---|
| Local Markdown vault | Obsidian/Joplin/Logseq file or export workflows | Preserve open files, portable metadata and file watcher |
| Notebook hierarchy | Joplin/OneNote | Reuse Notebook model, stable IDs instead of title identity |
| Block editor/outliner | Logseq/Notion | Stable block refs; indent/move/collapse, transclusion |
| Backlinks/wiki links | Obsidian/Logseq | Reuse wiki link resolver, incremental reverse index, rename refactor |
| Graph view and canvas | Obsidian | Use shared graph/scene layout, local/global graph, clustering and filters |
| Properties and queries | Obsidian Bases/Notion/Logseq | Typed frontmatter, schema/view/filter/sort, shared query engine |
| Daily notes/templates/tasks | Obsidian/Logseq/Joplin | Calendar, recurring template, tasks/rollups |
| WYSIWYG/live preview | Obsidian/Joplin/OneNote | Shared Markdown/rich-text engine, source/preview toggle |
| Handwriting and ink | OneNote | Shared drawing engine, pressure/touch, searchable ink if supported |
| Attachments | All mature note apps | Images/PDF/audio/video, content-addressed assets, annotation |
| Search | All | Ranked FTS, CJK tokenization, fuzzy titles, tags, linked blocks |
| Sync/backup | Obsidian/Joplin | Offline first, optional E2EE, version/conflict, local ownership |
| Web clipper | Joplin/Notion | Simple Browser/Caret clip, sanitize, provenance URL and timestamp |
| Plugins/publish | Obsidian | Shared workbench plugin host, wiki/static export, permissioned automation |
| Collaboration | Notion/OneNote | Shared document collaboration; no forced hosting |
| AI | Optional | Semantic queries, cited retrieval, permissioned RAG/local embeddings, user commit |

### 9.2 Architecture and performance
- Canonical NoteId/BlockId independent of filesystem title and location; path aliases and unresolved links, external edit/case-fold conflict handling.
- Markdown source kept loss-minimized with unknown frontmatter and syntax preserved; RichDocument is typed editing projection. Add notebook metadata without making note text proprietary.
- FTS inverted postings with incremental tokenization, normalized text, trigram/fuzzy title candidates, forward/reverse adjacency index, persisted disk segments and snapshot generations. Index is rebuildable from authoritative files. Separate optional vector index; reuse embeddings from AI platform. Never send private vault text to a remote model by default.
- Parse changed note blocks only; use rope, incremental parser, stable wiki index and virtualized preview. For graph views cache positions, filter subgraphs, use Barnes-Hut/grid approximation or measured layout, SIMD for spatial math, GPU for large graph render if worthwhile. Large vault queries stay asynchronous.
- TUI supports note tree, backlinks, search, edit, preview, tasks, graph as adjacency list; GUI desktop/web/mobile support graph/canvas/pen; semantic client can read/edit blocks, query links, preview rename and commit with provenance.
- Target benchmark vs Obsidian and Joplin on identical licensed/generated vaults: 10k and 100k notes, 1M links, 10k attachment metadata, cold/warm start, first search result p95, link update, scrolling/typing, index refresh, RSS and disk usage. Proposed warm title lookup ≤50 ms, changed note update visible ≤250 ms on reference hardware while input remains responsive. Report indexing time separately. No initial full-vault parsing before first editor display.

## 10. ERP and universal business applications

Use UBS, money/time/identity/permission dimensions, event log and projections, existing CRM/sales/procurement/finance/HCM/manufacturing kernels. Reference SAP, Odoo, ERPNext. Canonical business writes go through authenticated validation, role/policy/approval checks, one journal service, idempotency, transactions and audit. Use Simple's own DB server as authoritative multi-user provider, embedded/textual providers for qualified local modes only.

| Domain pack | Needed features |
|---|---|
| Finance | General ledger, AR/AP, invoices, credit notes, tax, FX, bank reconciliation, period close, budgets, fixed assets, reporting |
| CRM/sales/service | Accounts, leads, opportunities, follow-ups, quotes, orders, subscriptions, returns, support, SLAs |
| Procurement | Suppliers, RFQ, purchase orders, receipt/three-way match, returns, approvals |
| Inventory/WMS | Warehouses, serial/lot tracking, stock moves, availability, reservations, replenishment, valuation |
| Manufacturing | BOM, work orders, quality, resource planning, maintenance and cost |
| HCM | Employee records, time/leave, onboarding, roles, payroll country packs |
| Projects/business operations | Scheduling, task dependencies, timesheets, expenses, billing, BI and portals |
| Commerce/hospitality | POS, product catalog, reservation, restaurant, fulfillment, loyalty, payments |
| Domain platform | Typed forms, configuration/rules, workflow state machines, custom fields, imports, approval, reports, permissions |
| Enterprise operations | Multi-tenant, audit, identity, schema migration, monitoring, backups, DR, retention, integrations |

Do not expand domains before reconciled posting invariants and durable ACID tests. Replace illustrative checksum with existing vetted cryptographic integrity services where required; distinguish corrupt log from empty store; fail safely, retain original and require recovery. No duplicate finance/GL sources of truth. All identity, jurisdiction and regulated requirements need domain-specific independent review. Every financial operation has typed decimal/currency, balanced entries, concurrency and cutoff tests. Use authorized egress and provider interfaces; no real financial transactions in test.

## 11. Image, vector graphics and photo applications

### Image editor (Photoshop/GIMP/Krita reference)
- Raster brush, pencil, eraser, fill, selection, transforms, text, pen/path, crop, rotate, blend, layers/groups, opacity, masks, adjustment layers, filters, clone/heal, pressure/tilt, non-destructive edits and undo.
- Actual strokes must change expected pixel buffer; existing tool state without rasterization is insufficient.
- Native project format with tiled chunks, ORA and standard image formats (PNG/JPEG/WebP/TIFF/EXR/AVIF/JXL as qualified); preserve unknown attributes in interoperability adapters. PSD/XCF import subset clearly advertised.
- Print/export DPI, ICC, channels, bit depth and alpha semantics; plugin filters, accessibility and keyboard tools.
- Raster tiles (e.g. tuned 128/256/512 px sizes), copy-on-write history, dirty tile dependency DAG, linear floating-point compositing and mipmaps; tile scheduler with halos for filters, SIMD CPU and GPU kernels. Keep tiles resident across chains; out-of-core LRU and memory budget; no full image copy per brush event.
- Unit tests for compositing in defined color spaces, transparent edges, filters, brush interpolation and undo; compare GIMP/Krita output with qualified tolerance and same settings.

### Vector editor (Inkscape/Illustrator reference)
SVG, primitives, Bézier editing, boolean path ops, fills/strokes/gradients, text on paths, markers, groups/layers, constraints/snapping, diagrams, export PDF/SVG/raster. Shared path geometry, text shaping, vector scene and Engine2D. Use robust geometry, spatial indexes and adaptive tessellation; no second drawing engine for Slides, CAD diagrams or game textures.

### Photo editor (darktable/Lightroom reference)
- Camera RAW/DNG and qualified vendor formats, EXIF/IPTC/XMP, color profiles, demosaic, sensor black/white levels, WB, exposure, tone curves, highlight recovery, lens correction, chromatic aberration, local masks, denoise, sharpening, HDR merge, crop/perspective.
- Catalog, ratings/tags, metadata search, batch/presets, non-destructive edit instruction stack, XMP sidecars and export presets; optionally tethered capture after provider qualification.
- Shared tile/color/asset engine; RAW decoder and demosaicing are separate reusable capabilities, not image-editor forks. High-precision scene-referred pipeline, ICC conversions, GPU processing with scalar references, downsampled previews while full-res jobs run. Preserve original RAW.
- Gate 24/48 MP images with profile and known color chart; compare qualified RAW settings and exact/matched transform, export throughput, memory, interaction latency. Include low-memory and CPU-only fallback.

## 12. 3D creation, CAD and visualization

### 3D editor (Blender reference)
Reuse game scene graph, renderer, viewport, gizmos, inspector, asset catalog and undo. Add mesh vertex/edge/face tools, extrude/bevel/subdivide, topology repair, UV, materials/texture graph, procedural geometry, sculpting, retopology, rigging/IK/FK, weight painting, animation curves, constraint systems, lights/camera, PBR, raster/path tracing, compositing and simulation. glTF/OBJ/STL/PLY/USD interoperability as qualified. Distinct 3D creation UI built from common workbench.
- Half-edge/mesh topology and robust predicates; BVH spatial selection, instancing and LOD; cached modifier DAG; GPU picking/preview with deterministic semantic IDs; CPU robust geometry reference.
- Common animation timeline and shader/material registry; GPU raster/path preview separate from offline high-quality render; cancellation and progressive preview.
- CAD/CAE extensions: exact dimensional parametric sketches, constraints, units and tolerances, B-rep/solid modeling, assemblies, meshing, scientific solver and neutral exchange (STEP/IGES where supported). Do **not** use approximate game physics as verified engineering computation.
- Separate simulation/analysis validation and domain safety gates. Qualification for general modeling is not certification for regulated engineering.

## 13. Simple Game Studio — Simple IDE + Roblox-style creator workflow

Use Roblox Studio, Godot and Unity as functional benchmarks, not UI replicas. Implement original Simple games/assets and a distinct interface. Existing Simple game framework plan is the SDK authority; this plan adds editor/infrastructure integration.

### 13.1 One shared workbench
```mermaid
flowchart TD
    I[Simple IDE game profile] --> E[Shared editor / LSP / DAP / Caret]
    I --> S[Scene hierarchy / inspector / viewport]
    I --> M[Asset / animation / audio / UI editors]
    S --> C[Canonical game project and prefab model]
    M --> C
    C --> G[2D / 3D runtime and playtest]
    E --> G
    G --> T[Build / test / replay / publish]
```

| Creator workflow | Target behavior |
|---|---|
| New game | Installed template outside repo; 2D/3D starters, preview immediately, typed setup diagnostics |
| Explorer | Scene/service hierarchy, search, rename/duplicate/reparent with undo and stable IDs |
| Inspector | Typed ECS component properties, units, validation, multi-selection and prefab overrides |
| Viewport | Pan/orbit/zoom, selection, gizmos, snap/grid, terrain, scene visualization, drag/drop assets |
| Scripting | Existing Simple IDE, syntax/LSP/autocomplete, diagnostics, go-to, refactor, DAP and hot reload where safe |
| Prefabs | Versioned component recipes, instancing, overrides, dependency graph, reusable templates |
| 2D authoring | Sprite/tilemap, physics, camera, UI/HUD, sprite animation, texture editor |
| 3D authoring | Mesh/material/light/camera, colliders, terrain, character controller, animation, particles |
| Physics | One authoritative world per preview, typed collider shapes/units, fixed step and event lifecycle |
| Audio | Shared sound editor and mixer, spatial audio, asset preview, cues |
| Playtest | Play/pause/step/stop, device emulation, separate preview runtime, state isolation/restore, debug and metrics |
| Multiplayer testing | Authorized local client/server simulation, latency simulation, session-scoped input, deterministic replay |
| Collaboration | Scene object and script edits, drafts/version history, permissions, merge conflicts |
| Publishing | Build and package through Simple toolchain/SPK, project portability, asset licenses, device targets, update/rollback |
| LLM interface | List scene graph, read/set component, import asset, create prefab, inspect test/replay, preview and apply via shared commands |

### 13.2 Runtime and editor contracts
- Game project manifest references scenes, input actions, scripts, assets, configs, platform caps, runtime and SDK version. Use existing SDN project formats.
- Reuse editor hierarchy, viewport3d, gizmo3d, engine bridge, game2d/game3d and game_net; fix existing asset placeholder/single-frame runner and collider coverage. Do not create a second physics or rendering stack in Studio.
- Authored prefab geometry produces render and physics data from one source. Runtime stable instance IDs separate from generation-aware handles; selection and UI are views.
- Editor world is canonical author state; play world is an isolated snapshot/fork. Changes during play do not silently overwrite authored data. Promote explicit selected changes as a command transaction.
- Input snapshot per world and fixed-tick scheduling; render interpolation; record deterministic seed/actions/events for replay; SSpec gameplay tests in editor, headless and exported game.
- Play tests on desktop/mobile/web and TUI/semantic project controls. Visual play depends on real device capability; headless runs still validate game state.
- Two existing original starters (Coin Garden and Sky Steps) are first qualification fixtures: playable loop, pickup/checkpoint, camera, sound, collision, respawn, undo, export/reopen. Preserve project scope; no copying proprietary levels/artwork.
- Performance: 60/120 FPS targets on declared scene/device settings; async asset import/decoding and shader warmup, LOD/instancing, culling, streaming, no UI lock while compile; publish frame P50/P95/P99, memory and stutter.

## 14. Sound editor, music DAW and video editor

### Sound (Audacity)
Actual recording/playback, multi-track waveform, sample-accurate selection and edits, trims/fades/crossfades, undo, resampling, gain, EQ/compression, noise reduction, pitch/tempo adjustment, FFT spectral view, meters, markers, export and metadata. Reuse current WAV encoder, oscillator/ADSR/mixer, audio provider and effects contracts; build waveform multiresolution peak cache and common timeline. Qualify device recording (explicit permissions), audio clock and export. Do not create a separate sound-file decoder per app.

### Music (Ardour / Ableton-style workflows)
Add MIDI input/output/clock, piano roll, tempo/time signatures, notation integration, clips, step sequencer, virtual instruments, bus routing, automation curves, side-chain, monitoring, plugin hosting (VST3/CLAP/LV2 subject to compatibility), delay compensation, mixing and mastering. Bounded real-time DSP graph; preallocated buffers, no heap allocation/blocking locks/I/O in audio callback; lock-free parameter and command queues, graph snapshots swapped at safe frame boundaries. SIMD DSP, FFT plans/cache, GPU mostly offline until device latency proven. Keep output clipping/precision/latency semantics documented. Compare time alignment, xruns, CPU load, offline render and round-trip audio fidelity against qualified references.

### Video (Kdenlive/DaVinci Resolve reference)
Non-linear timeline, multi-track/clip editing, transitions/effects, keyframes, frame-accurate seeks, subtitles, media proxy, color grading, audio sync, metadata, export and background render, OpenTimelineIO interoperability. Reuse raster/color, timeline, codecs, mixer, asset catalog and 3D compositor. Stream decode/demux with bounded frame queues; indexed seeking, proxy resolution and smart cache, zero-copy decode-to-GPU where authorized and supported; hardware codec wrappers and pure Simple qualified codecs per existing codec plan. Audio/video synchronization by common rational timestamp contract, not floating wall clock. For patent/license-sensitive formats, qualify the actual redistribution and provider license before distribution.

## 15. Beyond these products: application family coverage map

Goal is **almost all ordinary software classes through common infrastructure and bounded domain packs**, not an assertion that implementing a few engines supplies all specialist algorithms or regulatory assurances. Reconcile these rows with the simply 38 infrastructure / 31 application domain catalog; split large rows into named feature sets.

| Software family | Reusable foundation | Representative required domain features |
|---|---|---|
| Browser/web/publishing | renderer, text, networking, sandbox, documents | HTML/CSS/JS/Wasm, tabs, storage, standards, compatibility suite, site publishing |
| Messaging and meetings | mail/identity, transport, media, sync | chat, channels, search, presence, conferencing, captions, screen sharing consent |
| Knowledge/E-learning | Notes, Office, workflow, media | courses, assignments, quizzes, LMS catalogs, accessible content |
| Data/BI/science | DB, Calc, linalg, charts, notebooks | ETL, analytics, visual dashboard, experiment metadata, reproducibility |
| Database/admin | DB and semantic UI | SQL console, schemas, query plan, backup, roles, migration, indexing |
| File/storage/backup | VFS/NVFS/DBFS, repository | file manager, sharing, content indexing, dedup, snapshots, restore |
| Personal finance | business kernel, charts, import | budgets, categorized transactions, reconciliation and reporting |
| Commerce/booking/hospitality | ERP/workflow, payments | catalog, cart, reservations, POS, stock, invoicing |
| Healthcare administration | identity/permissions, documents, scheduling | appointments, administrative records, privacy and jurisdiction review |
| Public services/legal records | document/workflow, policy, audit | forms, cases, public information, records retention, accessibility |
| Logistics | assets, data, maps, workflow | warehouse, fulfillment, inventory, shipping, tracking |
| GIS/maps/environment | scene, data, projections, math | map tiles, spatial indexes, terrain visualization, spatial analytics |
| Engineering/CAD/EDA education | geometry, math, verification, compiler | diagrams, parametric modeling, simulation, design review |
| Manufacturing operations | ERP, scheduling, data, quality | work orders, maintenance, inventory, process dashboards |
| Scientific labs/HPC | array/matrix/solver, data provenance | experimental datasets, notebooks, visualization, calibrated analysis |
| Accessibility/assistive tools | semantic UI, text/audio, translation | screen access, captions, readable layouts, permitted input assistance |
| Graphics/publishing | document/vector/raster | layout, diagram, font workflows, print/export |
| Media/entertainment | assets, audio/video/3D/game | authoring, playback, library, editing |
| OS/cloud/devops/platform | runtime, storage, networking, testing | service admin, container management, logs, metrics, deployment/rollback |
| IoT/device management | sosix/HAL, typed telemetry | device inventory, safe configuration, monitoring, test fixtures |
| Business-specific SaaS | universal kernel, typed schema | domain-specific forms, reports, rules, integrations |

A new domain pack defines vocabulary, invariants, workflows, integrations, documents, authorization and test corpus, not its own UI framework, auth/store or search stack. Specialist engines (simulation, geometry, data science, engineering) must demonstrate domain accuracy separately. High-stakes/regulated applications require independent review, validated domain requirements and appropriate certifications before real deployment.

## 16. Platform services and deployability

- Pure Simple algorithms and business logic by default; host access only through sosix/HAL/SFFI or explicitly approved provider leaves; do not fork platform logic inside products.
- Platform capability matrix: OS/windowing/font/IME/GPU/audio/file picker/notifications/clipboard/network/auth; graceful typed errors on unavailable devices.
- Local mode: single user, encrypted secrets, filesystem/embedded DB, atomic document save, offline authorization. Web/server: authenticated sessions, storage transactions, policy, horizontal scaling where needed, bounded jobs. Mobile: offline cache, suspend/resume and background task policies, platform permissions, safe share/export.
- Avoid separate remote desktop session state; bridge to canonical app service if remote workspace needed. Browser client can use web rendering against common view/API; no dependency on full browser engine parity for all first releases.
- Shared SPK packaging, signing and update/rollback, per-platform app launcher, lazy libraries (native static/dynlib according to measured startup and support), plugin schema compatibility, resource manifests, licenses/SBOM and migration.
- Security and data safety: input size/depth/format limits, parser isolation for untrusted imports, least privilege, encrypted transport and secrets, auditable actions, backup verification, privacy defaults; independent review of production critical paths.

## 17. Performance and compatibility benchmark program

**Goal is measured superiority, not an assertion that Simple is already faster.** Record app/product version, artifact hashes, OS, CPU/GPU, RAM, SSD, power mode, compiler flags, backend, warm/cold state, corpus license, exact workload, output quality and test run seed. Reference products use comparable operations, settings and quality. Publish median/p95/p99, variance, CPU/RSS/VRAM, disk writes, energy where available, and error counts.

| Product | Reference | Workload and competitive gate |
|---|---|---|
| IDE | VS Code/Zed | Cold/warm startup, 100k-file workspace index, typing, multi-file find, rename, test/debug, memory |
| Writer | Word/LibreOffice | 50/500-page editing, pagination, DOCX/ODT/PDF round-trip, typing and scroll; page/glyph comparisons |
| Calc | Excel/Calc | sparse million-cell case, dependency chain/branch, pivot/filter, matrix sizes, import/save; correctness before timing |
| Slides | PowerPoint/Impress | 100 slides, media/animation, edit/redraw, layout/animated frame comparison |
| Notes | Obsidian/Joplin | 10k/100k notes, graph/backlinks, incremental index, query/typing, offline sync |
| Mail | Thunderbird/Outlook | 100k header cache, incremental sync, threading/search, compose/attachments offline |
| ERP | ERPNext/Odoo | equivalent business workflow, concurrent tenant workload, reporting, commit latency and crash recovery |
| Image/vector | GIMP/Krita/Inkscape | 4K/8K layered project, brushes, filters, zoom, path operations and undo; output tolerance |
| Photo | darktable | RAW develop 24/48 MP, export chain, preview latency, color accuracy |
| 3D/game editor | Blender/Godot/Roblox Studio (where comparable) | generated scene, selection/modify/load, preview/frame latency, memory, build/playtest |
| Sound | Audacity | long multi-track waveform/DSP/export, latency and exact samples |
| Music | Ardour | same track count and effects, real-time deadline misses, CPU/latency, offline export |
| Video | Kdenlive | authorized footage, timeline seek/scrub, same codec/quality export, preview dropped frames |

Comparisons with proprietary tools use legal interfaces and user-owned/generated fixtures, not copied code/assets. Minimum paired benchmark target: baseline ≤1.0× reference p95 latency and ≤1.0× memory on primary workflows; stretch target ≤0.8× reference latency or ≥1.25× throughput, with same quality and reliability. Publish exceptions (unsupported operation, driver variance, lower-quality configurations) and never aggregate away critical regressions. Make target hardware-specific and set budgets after baseline. CI regression gate: no >5% p95/median regression on stable benchmarks beyond statistical tolerance without explicit issue/approval; use repeated runs and confidence intervals, not a single noisy sample. Include CPU scalar vs SIMD vs GPU and GPU transfer-inclusive comparison. Compare native/static/dynamic loaded app startup and library RSS; benchmark lazy activation and concurrent apps.

### Visual and media testing
Semantic actions and state are primary evidence; capture pixels as needed. Compare reference document layout, canvas raster and rendered 3D using deterministic fonts, viewport, DPI, color and time. Separate component and whole-app captures so expected renderer differences do not become false failures. For animated slides, video timelines, browser or game effects, record start, middle, end and loop checkpoints, align timestamps, compare trajectories and pixel differences. Use path/text/mesh correctness oracles separately. Audio: sample-level or bounded residual, spectrogram and timing (not merely file exists). ERP: ledger reconciliation and authoritative persisted state, not screenshot success. Preserve reference artifacts and provenance with SSpec.

## 18. SSpec, traceability and formal requirements

Each feature receives stable ID allocated from registry (not ad-hoc number): UAK, UI, IDE, OFFICE-WR, CALC-MAT, NOTE, MAIL, ERP, DRAW, PHOTO, SCENE, GAME, AUDIO, VIDEO, DOMAIN. Register requirements, research, architecture/design, implementation ownership, SSpec and benchmark cases. CI checks every advertised public feature has a reachable assertion and evidence. Existing SPipe and Caret traceability tools own this graph.

Example scenarios (illustrative SSpec syntax; adapt existing grammar):
```gherkin
Scenario UAK-UI-001: same session across presentations
  Given a local document opened in the desktop view
  And authorized TUI, mobile web and semantic attachments
  When the semantic client previews and commits a typed text edit
  Then all attachments observe the same committed revision
  And undo from TUI restores the exact previous content
  And closing mobile view does not close the document

Scenario UI-PERF-001: interactive latency with background work
  Given an opened workbook, a large matrix job and an indexing job
  When the user scrolls and edits another cell
  Then the UI records input-to-present latency inside budget
  And outdated jobs never replace results from a newer revision
  And cancellation frees resources after provider acknowledgement

Scenario CALC-MAT-001: multiplication and spill
  Given A1:B2 is [[1,2],[3,4]] and D1:E2 is [[5,6],[7,8]]
  When G1 is set to MMULT(A1:B2,D1:E2)
  Then G1:H2 equals [[19,22],[43,50]]
  And all available qualified numeric providers agree with the oracle
  And a preoccupied spill cell produces an explicit error without changing that cell

Scenario NOTE-001: backlink-aware rename
  Given two Markdown notes linking to one stable note ID
  When a user previews and confirms a rename via TUI
  Then references and backlinks resolve in GUI and semantic query
  And external Markdown content remains valid
  And index rebuild from authoritative files yields the same graph

Scenario MAIL-001: shared protocol and draft lifecycle
  Given an authorized fixture IMAP/SMTP account
  When a message is fetched, a draft made in mobile and opened in TUI
  Then the same draft revision and MIME content are available
  And the test SMTP receiver records one explicitly approved logical send
  And failures are truthful and do not leak credentials

Scenario GAME-001: editable scene and isolated play
  Given an installed original 2D starter in a temporary workspace
  When a creator duplicates a platform in the scene editor
  And edits the typed size and starts playtest
  Then the actual collider and rendered platform use the same dimensions
  And the headless and visual gameplay results agree
  And stopping play restores authored scene state

Scenario ERP-001: crash recovery of approved purchase
  Given a fixture tenant and balanced starting ledger
  When a qualified write is submitted and a crash is injected at commit boundaries
  Then restart reconciles to exactly one committed transaction or none
  And the journal is balanced and authorized
  And corrupt storage is not treated as an empty business

Scenario IMG-001: real brush operation
  Given a blank raster layer
  When a pressure-defined stroke is committed
  Then selected pixel values match the reference blending oracle
  And undo restores the exact pre-edit tiles
```

Formal verification where appropriate: TLA+ for session/queue/transaction/sync/recovery state machines; Lean for numeric/ledger invariants, shape checks, bounds and proofs relating pure operations; generated assertions evidence linked to exact invariant. Use actual existing Lean/TLA pipeline. A proof of abstraction is not proof of provider implementation: connect runtime assertions, refinement tests and crash/replay evidence. CI fails on unbound critical invariant IDs, unexpected architecture edges and stale receipts.

Quality gates:
- 95% target unit branch coverage on critical shared domain/data logic; ≥85% integration coverage for shared public contracts; report unreachable/unsupported cases explicitly. All mandatory system workflow tests pass; include values/edge ranges, mutation/property tests, format corpus, provider fault injection and memory/latency gates.
- Test every advertised semantic command across actual native/TUI/web/mobile entrypoints; group by host support. Use fixture providers only where normal isolation requires; production artifact must be tested separately with actual provider integration.
- Accessibility: focus, keyboard, screen reader, meaningful roles, contrast, 320px mobile layout, touch targets, IME, Unicode, CJK/RTL, locales/time/currency; choose 10 initial language/locale sets and expand with real corpora.
- Matrix of CPU/OS backends, native release vs interpreter, hardware GPU vs fallback, mobile low-memory, offline/concurrent/remote.
- CI artifacts include machine-readable SSpec results, semantic snapshots, reference diffs, per-stage timing, crash status and rollback evidence. No stubs/empty snapshots counted as successful tests.

## 19. Dependency-ordered implementation plan

| Wave | Work packages | Exit criterion |
|---|---|---|
| 0 Inventory | WP-00 capability registry, source/path/branch audit, duplicate owners, actual artifact status, baseline benchmarks | Pinned source and release evidence; ownership ADR and known limitations |
| 1 Kernel | WP-01 sessions/workbench, WP-02 typed UI, WP-03 async scheduler/perf, WP-04 shared document transactions/assets | One stateful app view attached from all surfaces, crash/cancel/revision tests |
| 2 Providers | WP-05 desktop/web/mobile/TUI adapters, WP-06 typography/render, WP-07 storage/search/identity, WP-08 compute dispatch | Production UI reference vertical across hosts; measured budgets and fallback |
| 3 IDE and Notes | WP-09 complete IDE profile, WP-10 Notes vault, WP-11 mail protocol integration | Daily-use edit/build/test/debug, backlink and real mail fixture workflows |
| 4 Office | WP-12 Writer, WP-13 Calc/matrix, WP-14 Slides/aux apps, WP-15 formats/collaboration | Real documents, spreadsheet matrix and animation workflows, format round-trip |
| 5 Business | WP-16 UBS/ERP ledger/data/policy, WP-17 EDV and domain packs | End-to-end CRM → quote → invoice/order through qualified DB and Office |
| 6 Graphics | WP-18 raster/vector/color/asset engine and image editor; WP-19 photo pipeline | Actual layered edits and RAW workflow, reference quality and perf |
| 7 Game and 3D | WP-20 Studio IDE profile and starter runtime closure, WP-21 geometry/3D authoring | Two installed game projects edit/play/export; 3D modeling fixture |
| 8 Media | WP-22 DSP/RT graph/sound, WP-23 DAW, WP-24 timeline/video/codecs | Sound edit/export, music session, video edit/export qualified |
| 9 Expansion | WP-25 universal domain-pack SDK; WP-26 additional application families | New vertical assembled from existing capabilities without copying them |
| 10 Release | WP-27 hardening, cross-OS packages, support policy, maintenance | D5 qualified product packages; D6 claims only via competitive receipts |

Parallel implementation may occur only after owning contracts freeze; use separate MDSOC feature ownership and deterministic integration gates. Shared engine owners collaborate with first consumers; application teams cannot fork shared code to meet a milestone. Every wave has a user-visible integrated slice instead of feature-count-only deliverables.

### Work package ownership and dependencies
| WP | Implementation owner / dependency |
|---|---|
| 00 | Registry/architecture, all existing repos; first |
| 01–02 | Shared editor/typed UI; after 00 |
| 03 | Runtime scheduler/platform; after 00, contract before adapter work |
| 04 | Document/command/store; after 00; coordinate 01–03 |
| 05 | Per-platform presentation adapters; depends 01–04 |
| 06 | Typography/Engine2D/Engine3D; depends 03 and 05 contracts |
| 07 | Storage/index/auth; depends 03–04 |
| 08 | Compute/math/backend provider; depends 03 |
| 09–11 | IDE, Notes, Mail feature owners; depend 01–07 |
| 12–15 | Office feature owners; depend 01–08; collaboration after transaction contract |
| 16–17 | UBS/enterprise/DB; depend 04,07,15 contracts |
| 18–19 | Graphics/photo; depend 04,06,08 |
| 20–21 | Game/3D; depend IDE, 06,08,18 and runtime closure |
| 22–24 | Media owners; depend 03,04,06,08; share asset/timeline and codec owner |
| 25–26 | Packs; depend qualified universal services |
| 27 | Release engineering; incrementally from 0, gate each product separately |

Each WP produces requirement IDs, ownership map, source changes, migration plan, tests, benchmarks, documentation, receipts, unresolved gaps and rollback policy. Use SCV/CI traceability checks incrementally so builds do not suffer. Prioritize measured bottlenecks versus speculative abstraction; split slow fat imports into lazy plugin libraries without duplicating implementations.

## 20. Risk register

| Risk | Mitigation |
|---|---|
| Existing duplicate Office/editor branches | Single owner, compatibility facade, pinned versions, behavioral equivalence |
| Overgeneralized framework | Only extract shared features from two real consumers; specialized data engines retained |
| Runtime/native compiler inconsistencies | Test actual released artifact; fail closed and file upstream defect |
| Excessive async overhead | Ordinary pure calls, batching, short local fast path; instrument queue overhead |
| GPU overhead/precision | Measured crossover, resident data, scalar reference, deterministic/accuracy mode |
| Massive startup dependencies | Lazy plugins, no heavy engine in Notes/TUI, preload on demand, shared caches |
| State corruption across views/async | Stable IDs/revisions, transactional commits, stale result rejection |
| Format losses | Corpus, round-trip, explicit unsupported fields and conversion policy |
| Security/privacy in import, plugins, LLM | Bounded parsing, scoped grants, isolated providers, approval and audit |
| ERP financial reliability | Authoritative DB, canonical journal, recovery and independent accounting qualification |
| Platform feature variance | Explicit capability matrix, real hardware testing, mobile fallback declared |
| Claiming feature count as maturity | D0–D6 receipt per feature/platform; publish unknowns and measured performance |
| User scope expands indefinitely | Deliver bounded first-use products; add packs after common contracts verified |

## 21. Final acceptance checklist

- [ ] For each app, TUI and GUI installed by default, desktop/web/mobile supported and tested with meaningful workflows.
- [ ] LLM semantic text tree/action/query/diff and headless CLI use the same actual application state, with permissions and verified outcomes.
- [ ] Native runtime, installer, app updates and rollback qualified.
- [ ] Shared docs, graphics, scene, media, math, mail, database, search, collaboration and application kernels have a single canonical owner.
- [ ] Office supports real rich documents, interoperable files and Calc matrix/array operations using shared linalg.
- [ ] Notes is competitive on workflows with Obsidian/Joplin/Logseq and is usable on all interfaces.
- [ ] Existing IMAP/SMTP/Caret/mail CLI are unified into a real asynchronous production client.
- [ ] Game Studio uses the existing IDE/runtime, with a Roblox-style creator workflow in an original interface and tested original 2D/3D starters.
- [ ] Image/photo/vector/3D/audio/music/video use shared engines, with real output and no dummy tool paths.
- [ ] ERP/business platform has durable, reconciled, authorized transactions.
- [ ] Async UI, CPU SIMD/GPU crossover and resource budgets are measured across hardware and frontend modes.
- [ ] Reference-product parity/superiority demonstrated with quality and recovery gates, not just isolated microbenchmarks.
- [ ] All feature IDs, architecture rules, SSpec, proofs, actual binaries and benchmark results traceable in Caret/simply.

## 22. Source and reference index

### Simple source — inspected release branch and sibling project sources
- [IDE entry point](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/ide/main.spl)
- [Standalone IDE](https://github.com/ormastes/simple-ide), [capability registry](https://github.com/ormastes/simple-ide/blob/main/src/ide/capabilities.spl), [formula path](https://github.com/ormastes/simple-ide/blob/main/src/office/sheets/formula.spl), [Word renderer](https://github.com/ormastes/simple-ide/blob/main/src/office/word/render.spl), [slide renderer](https://github.com/ormastes/simple-ide/blob/main/src/office/slides/render.spl)
- [Office feature ledger](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/office_feature_ledger.md), [Office/enterprise audit](https://github.com/ormastes/simple/blob/release/1.0.0/doc/01_research/app/office/office_enterprise_suite_audit_architecture_parallel_plan_2026-08-20.md)
- [Office macro API](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/office/office_api.spl), [GUI apps](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/office/gui_apps.spl)
- [Caret mail protocol reuse and STARTTLS gap](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/llm_caret/infra_mail.spl), [mail CLI](https://github.com/ormastes/simple/tree/main/tools/mail-cli)
- [Notes notebook](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/office/notes/notebook.spl), [Notes search](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/office/notes/search.spl)
- [Drawing document](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/drawing/document.spl), [drawing tool](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/nogc_sync_mut/drawing/tool_app.spl), [scene editor](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/nogc_async_mut/editor/app.spl)
- [WAV encoder](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/audio/wav_encode.spl), [sound synthesis](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/engine/audio/sound_synth.spl), [sound authoring plan](https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/app/game_tools/sound_music_effects_plan.md)
- [Simple ERP](https://github.com/ormastes/simple-erp), [durable log](https://github.com/ormastes/simple-erp/blob/main/src/kernel/durable_log.spl)
- [simply capability registry](https://github.com/ormastes/simply/blob/main/data/registry.sdn), [implementation map](https://github.com/ormastes/simply/blob/main/doc/plan/implementation_map.md), [project verification](https://ormastes.github.io/simply/projects.html)

### Companion design documents (existing, not duplicated)
- [Simple game framework plan](https://chatgpt.com/library?file_id=libfile_fde3_f-51ba69da29148191a95acb0d95807fba_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — refer to detailed game SDK, original starters and native evidence requirements.
- [Simple Browser/T32/Caret architecture](https://chatgpt.com/library?file_id=libfile_fde3_f-c10deb1fdef88191bd61564ad14b4332_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — common semantic access and session attachment.
- [Simple mutable library architecture](https://chatgpt.com/library?file_id=libfile_fde3_f-a6f42e8f914881918379a3cfb7a69144_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) — canonical no-GC async backend and adapters.
- Also integrate the existing codec, GPU/SIMD, browser production, SPK, crypto and traceability plans by feature ID at WP-00; this document does not supersede their detailed implementation contracts.

### External comparison baselines (official / project docs, accessed 2026-12-08)
- [VS Code core features](https://code.visualstudio.com/docs/editing/getting-started/overview)
- [Microsoft Office application descriptions](https://learn.microsoft.com/en-us/office365/servicedescriptions/office-applications-service-description/office-applications)
- [Google Workspace real-time editing](https://workspace.google.com/resources/real-time-editing/)
- [LibreOffice suite](https://ko.libreoffice.org/discover/libreoffice/) and [ONLYOFFICE co-editing](https://helpcenter.onlyoffice.com/docs/userguides/document-editor/collaboration/collaborative-editing)
- [Excel MMULT](https://support.microsoft.com/en-us/excel/functions/mmult-function?nochrome=true), [Excel MUNIT](https://support.microsoft.com/en-us/excel/functions/munit-function), [Calc array functions](https://wiki.openoffice.org/wiki/Documentation/How_Tos/Calc%3A_Array_functions)
- [Obsidian core plugins](https://obsidian.md/help/plugins), [Obsidian graph](https://obsidian.md/help/plugins/graph), [Joplin features](https://joplinapp.org/help/), [Logseq documentation](https://docs.logseq.com/)
- [Roblox Studio](https://create.roblox.com/docs/studio), [Explorer](https://create.roblox.com/docs/studio/explorer), [Properties](https://create.roblox.com/docs/studio/properties), [Script editor](https://create.roblox.com/docs/studio/script-editor), [testing modes](https://create.roblox.com/docs/studio/testing-modes), [collaboration](https://create.roblox.com/docs/projects/collaboration)
- [ERPNext modules](https://frappe.io/ERPNext/Modules)
- [GIMP](https://www.gimp.org/), [darktable features](https://www.darktable.org/about/features/), [Blender features](https://www.blender.org/features/), [Audacity features](https://www.audacityteam.org/faq/?lang=en), [Ardour features](https://ardour.org/features.html)
- [MDN main thread and responsiveness](https://developer.mozilla.org/en-US/docs/Glossary/Main_thread)

### Final direction

Make the next release prove a complete application lifecycle and one source of truth across surfaces, then scale by adding reusable capabilities rather than product copies. Give each engine a performance, correctness and memory contract and each product a usability and compatibility contract; continuously verify both with SSpec and reference-product benchmarking. The path to a broad software ecosystem is shared infrastructure plus qualified domain behavior—not simply more source files.
