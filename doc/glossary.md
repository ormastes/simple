# Key words and key points

## Sub-Glossaries
- [Simple Feature Module (SFM)](simple_feature_module_glossary.md) — `.sfm` feature-module format, layers, DI/AOP, security level, profiles, VERSION.md ([tldr](simple_feature_module_glossary_tldr.md)).

## Dual running

Running BOTH implementations of one HAL/runtime operation — the pure-Simple
candidate and its C/asm reference twin — on the same inputs, comparing every
observable result **before** any effect reaches real hardware or real data, and
committing the agreed effect exactly once (mismatch traps or falls back per
policy, always recorded). Full contract, modes (value-compare, shadow-buffer,
shadow-state, record-compare, replay) and the stability bar:
`doc/05_design/os/hal/asm_embedded_hal_and_dual_run.md` Part B.

**Implemented (2026-08-28):** `std.nogc_sync_mut.rt_hal.dual_runner`
(`DualRunner`, typed `DualArgs` transport, `ShadowSet` shadow buffers,
byte/f64/text/struct comparators, `MismatchPolicy` Trap/UseRef/UseCandLog),
`virtual_device` (`VirtualDevice` façade + effect logs for record-compare /
replay) and `dual_run_ledger` (soak ledger + stability-bar predicate).
`scripts/check/check-dual-run-shadow.shs` enumerates pairs from `# @dual_pair:`
annotations and fails on any ledger mismatch. The legacy
`src/lib/common/spec/dual_run.spl` `dual_check_*` helpers remain the
value-compare comparator (mode `value-legacy` for the 13 original pairs). See
`doc/07_guide/infra/c_migration/dual_run_shadow.md`.

Related terms: **shadow buffer** — a per-target copy of an output buffer,
one per provider, initialised from the real target; the real target is written
only by the commit step. **Record-compare** — device-effect mode where both
providers run against the `VirtualDevice` façade and their effect logs are
compared before the agreed log is replayed once. **Replay** — device-effect
mode where the reference ran for real and the candidate runs against that
recording, never touching hardware. **Soak ledger** — SDN rows
(`build/dual_run/dual_run_ledger.sdn`) of `pair, mode, run_id, cases,
mismatches, first_mismatch_repr, binary_identity`; a pair is *stable* at
≥1000 cases / ≥30 runs / ≥2 binary identities / 0 mismatches.

## Simple embedded DB / Simple SQLite

These phrases mean the SQLite-compatible SQL engine rewritten in Simple:
`std.database.pure_sql.PureDatabase`, implemented under
`src/lib/nogc_sync_mut/database/pure_sql/`.

They do **not** mean `app.io.sqlite_sffi` / `std.io.sqlite_sffi` (the C SQLite
wrapper), and they do not mean `SdnDatabase` (the lower-level SDN row store).
For new embedded SQL features, search `PureDatabase`, `pure_sql`, and
`sqlite_counterparts` before selecting a persistence adapter.

**Execution default:** use a cached SMF/LSM library or native executable for
the database hot path even when its caller runs in interpreter mode. Directly
interpreting PureDatabase is reserved for an explicitly selected slow
diagnostic path. A configured artifact path is not evidence that the boundary
is active; confirm the worker/library invocation.

## PostgreSQL mimic

The pure-Simple PostgreSQL-compatible session/query server surface at
`std.database.postgres_mimic`, backed by `PureDatabase`. “Mimic” means bounded
compatibility, not full PostgreSQL parity. Production uses a cached SMF/LSM or
native artifact even when launched from interpreter mode.

## In-Tree Counterpart Rule
**Before recording an "external port" blocker, search for the pure-Simple
counterpart.** Three roadmap blockers turned out to be stale on 2026-07-27
because a working in-tree implementation already existed and nobody had looked:

| "Blocked on…" | What actually exists in-tree |
|---|---|
| a crypto stack | `src/lib/common/crypto/` (25 files, 12,183 lines, zero stub markers) + `src/os/crypto/` (46,404 lines); **Ed25519 passes its RFC 8032 KAT — 15 examples, 0 failures**; 60 crypto spec files |
| an OpenSSH port | `src/os/apps/sshd/` — 27 files, 9,576 lines of pure-Simple SSH **server**, wired to `os.crypto.{ed,sha,curve}*` and a real socket facade, advertising `curve25519-sha256`, `ssh-ed25519`, `chacha20-poly1305@`, `aes*-gcm@`, `hmac-sha2-256/512`. The **client** is the real gap (today it is an SFFI wrapper over libssh2) |
| a C toolchain for SQLite | `src/lib/nogc_sync_mut/database/pure_sql/` — `PureDatabase`, ~4,440 lines of pure-Simple SQL |

The blocker is usually narrower than the row says: it names the *C-linked
wrapper*, not the capability. Check `src/lib/**` and `src/os/**` for a
same-named module first, run its specs, and only then call it blocked.

## SQLite counterparts (pure-Simple SQL)
Simple has its own SQL engine; the C amalgamation is neither required nor usable
in-guest. Full table: [doc/07_guide/lib/database/sqlite_counterparts.md](07_guide/lib/database/sqlite_counterparts.md).

- **SQL engine:** `src/lib/nogc_sync_mut/database/pure_sql/` → `PureDatabase`
  (DDL, DML, `WHERE`, `BEGIN`/`COMMIT`/`ROLLBACK`, `last_insert_rowid`, `changes`)
- **Row store:** `database/core.spl` (`SdnDatabase`/`SdnTable`/`SdnRow`)
- **Durability:** `database/atomic.spl` (`atomic_write` = `FileLock` + `.tmp` +
  `rt_file_sync` + rename), `database/wal.spl`, `database/server/durability.spl`
- **Index / FTS / query:** `database/{index,fts,query}.spl`
- **Server tier:** `database/server/` (sessions, txn scoping, capability, framing)
- **Engine internals:** `src/lib/nogc_async_mut/db/dbfs_engine/` (pager, MVCC,
  B-tree, checkpoint ring, intent log)
- **Genuinely C-blocked:** `src/lib/*/io/sqlite_sffi.spl` and
  `src/app/io/sqlite_ffi.spl` (SFFI over libsqlite3), and the
  `src/os/port/sqlite/sqlite_vfs_contract.spl` surface a ported C SQLite
  would sit on.

Landmines: `use std.X` resolves `nogc_async_mut` **first**, so confirm which
`pure_sql` copy executes before editing; the Rust seed's SQLite shim
(`sffi_db.rs`) implements only CREATE TABLE / INSERT / DELETE, so
`CREATE INDEX IF NOT EXISTS` fails on the seed; and `Some(<i64>)` returns **8×n**
on the JIT, which made every integer column in `core.spl` read back eight times
too large.

## Simple Codebase
Operator shorthand for the production codebase-memory MCP surface. It is not a
separate `simple_codebase` tool today. Use the existing read-only MCP Resource
Manager plus `simple_context` for bounded context packs, local index/query, and
embedded-SQL context query. Supporting lookup tools are `simple_search`,
`simple_workspace_symbols`, `simple_references`, `simple_hover`, `simple_api`,
and `simple_dependencies`.

Key paths:

- **MCP resources:** `src/lib/nogc_async_mut/mcp/resources.spl`
- **MCP context handlers:** `src/app/mcp/main_lazy_query_tools.spl`,
  `src/lib/nogc_async_mut/mcp/main_lazy_query_tools.spl`
- **Operator guide:** `doc/07_guide/app/mcp/mcp.md`
- **Plan trace:** `doc/03_plan/agent_tasks/llm_tooling_context_ponytail_mimic.md`

## Simple Browser
The hosted `app.ui.render`-contract browser app at `src/app/browser/` — same
shared `RenderConfig`/`RenderResult` contract ~20 sibling apps use (terminal,
office, dashboard, ...). `render_browser_html()` renders real browser chrome
(tab strip, address bar, back/forward/reload controls) around the loaded
page's own markup; the default page (`simple://home`) is a genuine Hello
World document, not a placeholder. Consumed by the
[WM Showcase](#wm-showcase)'s "Simple Browser" window, where its HTML output
is fed through the same cascade + layout + paint render path every other
showcase window uses — no pixel shortcut.

Do not confuse with two other "browser" modules in this repo:
`src/os/apps/simple_browser` (baremetal/freestanding-only, boots as a QEMU
kernel directly — cannot run hosted) and `src/app/ui.browser` (a standalone
winit-windowed GUI-widget-tree app with its own event loop, predates this
one). See `doc/00_llm_process/feature_expert/browser/skill.md` for the full
disambiguation.

## WM Showcase
`src/app/wm_showcase/` — a scripted `HostCompositor` session that opens
several real windows (GUI widget tree, Simple Web HTML page, [Simple
Browser](#simple-browser), Simple Terminal, a 2D pixel-surface scene),
captures the composited desktop, and proves each window actually rendered
via a byte-identical rect match against the composite (never a fabricated
handle or hardcoded pixel fill). The taskbar is derived, not built — it
projects from the compositor's own live window list, so closing a window
necessarily changes it.

## Crate
Package and module are used in many different meaning across different languages.
Crate is simple.sdn exist deployment package unit.

## Virtual Crate
In a crate, there are one or many virtual crates.
Virtual crate is a top most dir with __init__.spl. 
It is not crate but have own export rule and configs.

## Linker Wrapper
Linker wrapper is the native link entry point.

- Input can be `.o`, `.smf`, or `.lsm`.
- For native objects it calls platform linker directly (prefer `mold`, then `lld`, then `ld`/`cc` fallback).
- For `.smf`/`.lsm` it asks ObjectProvider for object bytes.
- If object bytes are missing, it falls back to exported code units and assembles temporary `.o` files through shared `object_emitter`.
- `--fixed-be` is the strict validation flag for this path. It aliases to the fixed LLVM backend preference and disables soft fallback for backend-mismatched SMF materialization.
- Then it links all resolved objects into final native binary (or self-contained fallback when needed).

## Smf Getter 
SmfGetter locates and reads requested SMF/LSM modules.

- Supports both direct `.smf` files and indexed `.lsm` libraries.
- Returns raw SMF bytes and, when present, embedded object bytes.
- ObjectProvider composes SmfGetter + ObjTaker and adds cache/shared policy:
- SMF byte cache
- object byte cache
- deferred/template symbol materialization through ObjTaker
- exported code-unit fallback for modules without embedded `.o`

## Smf Loader
Loader runtime path:

1. Resolve module through ObjectProvider.
2. Read exported symbols/code.
3. Allocate executable memory.
4. Copy code into memory, apply relocations, then apply RW->RX protection.
5. Register loaded symbols in global symbol table only after relocation succeeds.
6. JIT/ObjTaker path handles deferred/generic symbols on demand using the shared SMF cache and shared executable mapper.

PIC rule:
- Loader assumes PIC for direct code embedding path.
- Non-PIC modules are rejected for raw-code embedding path.

## Obj mapper (Loader + JIT shared)
Compact research result for sharing SMF loader mapper and JIT mapper.

Current state:
- Loader path already maps bytes with native mmap helpers (`native_alloc_exec_memory`, `native_write_exec_memory`, `native_make_executable`) and tracks symbols in loader table.
- JIT path still has local exec-memory stubs (`alloc_exec_memory`, `write_exec_memory`, `flush_icache`) and a separate `jit_cache` + `symbol_table`.
- This duplicates symbol/address ownership logic and can diverge on lifecycle rules.

Option A: one mapper + mode config
- One `ObjectMapper` type with `mode: Loader | Jit`.
- Pros: minimal type surface.
- Cons: quickly grows conditionals for very different lifecycles (module unload vs symbol replace/re-JIT).

Option B: shared mapper core + thin wrappers (recommended)
- Build one low-level shared core: `SharedExecMapper`.
- Build two policy wrappers:
  - `LoaderMapper` (module ownership, bulk unload by module path)
  - `JitMapper` (symbol ownership, replace-on-recompile, JIT cache binding)
- Pros: shared alloc/write/protect/free path and stats, but lifecycle policy stays clean.
- Cons: small wrapper layer to maintain.

Option C: keep separate mappers, share allocator only
- Lowest refactor risk.
- Still leaves duplicate symbol table + ownership code.

Recommended architecture (Option B):
- Shared core responsibilities:
  - Allocate RW memory, copy bytes, switch to RX, optional icache flush.
  - Track mapped records: `{owner_id, symbol, address, size, generation}`.
  - Support `lookup(symbol)`, `unmap_owner(owner_id)`, `replace(symbol)`, `stats()`.
- Loader wrapper config:
  - `owner_id = module_path`
  - disallow `replace(symbol)` unless hot-reload enabled
  - unload by module path on reload/unload
- JIT wrapper config:
  - `owner_id = "__jit__"` or per-template bucket
  - allow `replace(symbol)` for re-instantiation
  - bind to JIT metadata cache

Security/performance rules:
- Prefer W^X flow: RW allocate -> write -> RX protect (not long-lived RWX).
- Keep icache flush hook in shared core (no-op on x86_64, required on ARM/RISC-V).
- Page-align arena chunks and keep per-owner free lists to reduce mmap churn.

Implementation order:
1. Add `src/compiler_shared/loader/object_mapper.spl` as shared core + config structs.
2. Replace loader local helper (`moduleloader_allocate_exec`) to call shared mapper.
3. Replace JIT exec stubs to call shared mapper; keep JIT compile logic unchanged.
4. Add tests:
   - loader + JIT both map via shared mapper
   - module unload frees owner allocations
   - JIT replace updates symbol address safely

Current gaps found and better way:
- Keep shared core (`SharedExecMapper`) but split policy into two facades:
  - `LoaderMapper`: strict module ownership + unload cleanup
  - `JitMapper`: replace-friendly JIT policy + cache integration
- Avoid global JIT owner for module-linked instantiations:
  - Prefer `owner_id = smf_path` for JIT-compiled symbols originating from a module.
  - This lets module unload/hot-reload reclaim JIT mappings correctly.
- Unload should remove all global symbol-table entries by owner path, not only base exported symbols.
  - Generic/JIT-added symbols can otherwise leave stale entries after memory unmap.
- Keep one source of truth for executable mapping lifecycle:
  - no direct mmap/write/protect calls outside shared mapper
  - no per-component free logic outside mapper API

Decision:
- Best tradeoff is **shared core + Loader/JIT policy wrappers**.
- One mapper with only config flags is workable but tends to grow mode conditionals and weak ownership rules.

## Region (init capability)

For `E_INIT_CAPABILITY_ESCAPE` (immutable async init): the async producer of a
late-initialised immutable field (`async_init(...)`) is outside the constructing
scope's mutation region, so it may only receive IMMUTABLE input. A `var`
binding, `mut T`/`&mut` parameter, `me`-method `self`, borrow/view-typed binding or
closure capturing mutable state, anywhere in the argument, is rejected; `val`
bindings, immutable parameters and literals are accepted. Assignment to an
immutable binding (`val x = counter`) is the gate. Owner decision 2026-11-15,
`doc/08_tracking/bug/immutable_async_open_questions_2026-11-15.md` section 4.

## Remote interpreter
Remote interpreter executes same frontend/lowering contract but targets remote memory.

- Generates JIT/native code units.
- Requests exec allocation from remote mapper.
- Uses memory copier bridge (gdb/trace32/etc.) to place bytes remotely.
- Keeps local/remote behavior identical except memory transport backend.

## Remote Smf Loader
Not fully enabled yet.
Design is the same as local loader + remote memory copier backend.

## Memory copyer
Memory copier abstracts byte transfer.

- Local: plain memcpy/no-op abstraction layer.
- Remote baremetal: host -> target transfer via debugger/transport.

## Switchable backend
Simple uses two codegen backends:

- LLVM: release/native-focused builds.
- Cranelift: fast debug/dev path.

## STile (Simple Tile)

Formerly 'Simple Tile DSL'.
The backend-independent tile-programming surface of Simple: ordinary `@simd`
functions, calls, and named arguments over typed tensor views; no tile-specific
keyword, no backend name in `.spl` source. Design:
`doc/05_design/compiler/simple_tile_dsl_2026-11-29.md`; plan:
`doc/03_plan/compiler/tile_dsl/simple_tile_dsl_implementation_plan_2026-11-30.md`.
Terms (2026-11-30):

- **STile tile** — one logical rectangle of an output (or operand) view that a
  cooperative worker group owns during an iteration of a tile domain. Its
  *nominal* extent is the configured tile shape; its *valid* extent is clipped to
  the view (tails).
- **Tile domain** — the compiler-recognized cooperative iteration space formed
  by `for t in gpu.tiles(rows, cols, tile_rows, tile_cols)`. Not a scalar loop: one iteration is
  executed by a worker group with uniform control flow, and the compiler owns
  the mapping of tiles to groups.
- **Fragment** — `Fragment<T>` in `std.gc_async_mut.gpu.tile`: a logical local
  accumulator or value (`values: [T]`, `rows`, `cols`, `len()`), not a promise of
  register residency. Built as a plain struct literal; there is no
  `gpu.fragment<T>(shape, fill: ...)` constructor in source. MMA and epilogues
  produce/consume fragments; a *store* writes only its valid extent.
- **TileDomain** — the `gpu.tiles(rows, cols, tile_rows: 64, tile_cols: 64)`
  value; `tile_count()` counts a tail as one clipped tile and is 0 for any
  non-positive extent or tile size. Implements the *Tile domain* above.
- **PipelineRange** — the `gpu.pipeline(start, end, step: 32, stages: 2)` value
  (`PipelineRange`); `iterations()` is `ceil((end - start) / step)`, 0 for an
  empty or non-advancing range. Its `stages` is the *Pipeline slot* count.
- **PendingCopy** — the token for one asynchronous copy (`resource`, `slot`,
  `generation`); a concrete *Pending operation*. Consume/drain enforcement
  arrives with the pipeline verifier; the struct alone does not enforce it.
- **Tile contracts** — plain-data tail, alias, access and numeric contracts in
  `std.common.processing.tile_contracts`: `TileTailRule` (`total` cut into
  `tile`-sized tiles; `tile_tail_valid_extent`, `tile_tail_owns`), `TileSpan`
  (half-open `[start, end)` of one allocation with a `TILE_ACCESS_*` mode;
  `tile_alias_validate` requires a writable output that overlaps no input) and
  `TileNumericPolicy` (`TILE_NUMERIC_STANDARD|STRICT|APPROXIMATE`; approximate
  requires an `accuracy`; `tile_numeric_policy_satisfies` lets a backend only
  strengthen a policy).
- **One intent, target decides** — `@simd` is a single data-parallel intent
  (owner decision 2026-11-30, design §2.2): inside a `gpu.tiles` domain it has
  cooperative GPU (SIMT) semantics, elsewhere CPU SIMD vectorization. Same
  annotation; the iteration domain resolves it.
- **Arrow update** — `acc->mma(...)` means exactly `acc = acc.mma(...)`. The
  seed accepts it on a value-returning method but silently drops the result
  (no diagnostic): `doc/08_tracking/bug/arrow_update_seed_silent_noop_2026-12-01.md`.
- **Pending operation** — a typed handle for device work that has been issued
  but whose completion/visibility is not yet established (async copy, MMA in
  flight). It lives under one submitted operation and never becomes a host
  completion handle.
- **Pipeline slot** — one rotating buffer stage of `gpu.pipeline(range, step,
  stages: n)`. A slot is *ready* after its copy completes, *held* while a
  consumer reads it, and may be reused only after consumer completion; the
  canonical verifier rejects read-before-ready and stale-slot reuse.
- **Producer API vs device API** — a *producer* turns tile IR into an artifact
  (native Simple lowering, TileLang, CUTLASS AOT, CuTe); a *device API* runs an
  artifact (CUDA, Vulkan, Metal, HIP provider). Selection of both is
  configuration (`config/var.sdn` `processing.*`), never source.
- **Tile IR** — the versioned, backend-neutral descriptor family under
  `std.common.processing` (`tile_ir.spl`: views, GEMM descriptor, output
  region; planned: regions, masks, effects) with a CPU reference oracle.
- **Capability row** — a provider's declared support for one (operation, dtype,
  layout, numeric policy) tuple with a level (reference / native / native +
  optional acceleration / unsupported); a *required* row missing fails before
  submission, a *preferred* one is recorded as provenance.
- **Device-origin evidence** — readback proven to come from the selected device
  (`ProcessingBackendOrigin`), as distinct from compile evidence or a host
  fallback; compile and readback are separate gates.

## ExecTarget (Compute Target Mode)
The config/env-selectable execution-target policy for the GPU/CPU stdlib. Modeled on SYCL
`device_type` (tag the **device class**, runtime picks the backend) — NOT on backend-API-named
tags.

### Two backend DOMAINS (independent, each auto-selected)
GPU work splits into two separate backend domains; each resolves its own best backend
independently (you can draw on Metal while computing on CUDA):

- **Drawing backend** — GPU *rendering* (engine2d/3d, web renderer, GUI). The
  `GraphicsSession` / `SIMPLE_2D_BACKEND` world: `cuda · vulkan · metal · webgpu · cpu_simd`.
- **Processing backend** — GPU *compute* for the container/algorithm stdlib
  (`std.compute`, `src/lib/nogc_async_mut/compute/`): `cuda · vulkan(compute) · metal(compute)
  · opencl · hip · pure-simple`.

**Auto-selection = best performer available** for that domain on the machine, unless config
constrains it (below).

### Level 1 — device class (what you tag / configure)

| Mode | Meaning | SYCL analogue |
|------|---------|---------------|
| `default` | auto-pick best available (honors landed preference order) | `default_selector` / `device_type::automatic` |
| `cpu` | scalar CPU | `cpu_selector` / `device_type::cpu` |
| `simd_cpu` | vectorized CPU (NEON/SVE2/RVV lanes) | `device_type::cpu` + sub-group/`vec` |
| `gpu` | any GPU | `gpu_selector` / `device_type::gpu` |
| `fpga` | FPGA (VHDL/RTL lane) | `accelerator_selector` / `device_type::accelerator` |
| `simd` | **umbrella**: portable data-parallel that lowers to whichever of gpu / fpga / simd_cpu is present (the SYCL *sub-group* idea promoted to a selectable target) | sub-group exec model |

### Level 2 — concrete backend (auto-resolved, never tagged directly)
`cuda · hip · opencl · vulkan · metal · webgpu` (for `gpu`), `vhdl` (for `fpga`),
`neon · sve2 · rvv` (for `simd_cpu`), `scalar` (for `cpu`). Resolution unifies the prior
selectors (`SIMPLE_2D_BACKEND` env, `gpu_target_metadata` default order,
`@gpu_kernel(target:)`).

### Config enforcement — `suggest` vs `require`
A config selection (device class and/or concrete backend, per domain) carries an enforcement
mode:

- **`suggest`** (soft) — preference/hint. Use it if available and viable; otherwise fall back
  to the auto-selected best. Never errors. (SYCL: a positive selector score that loses to a
  better device.)
- **`require`** (hard / "must meet") — constraint. If the requested class/backend is
  unavailable, **fail-closed** (`rt_exit 70`) — never silently downgrade. (SYCL: required
  `aspect_selector` that throws when unmet.)

**Rule:** no enum value may mix a device class with a backend-API name (the earlier
`{Cpu, CpuPar, Cuda, Vulkan, Metal}` draft conflated the two axes — rejected). Selectable per
domain via env (`SIMPLE_COMPUTE_TARGET` / `SIMPLE_2D_BACKEND`) or `simple.sdn` config, each with
a `suggest`/`require` mode; `default` honors `vulkan,metal,cuda,hip,opencl → cpu`. See
`doc/03_plan/lib/gpu_containers_unified/` and the SYCL comparison in
`doc/01_research/language/gpu_fpga/`.

## Graphics Session
A `GraphicsSession` is the persistent backend lifetime object for rendering and
GPU/CPU acceleration. It owns or references backend state such as a CPU raster
context, CUDA context/interop state, Vulkan device and queues, Metal device and
command queue, WebGPU device and queue, allocators, command pools, caches,
capability records, and performance counters.

The session model applies across:

- 2D engine
- 2D game engine
- 3D engine
- 3D game engine
- web renderer
- GUI library
- window manager

Public APIs should be Pure Simple first. Native GPU calls should cross a stable
C ABI shim where the platform API requires native binding. A Rust runtime library
must not be the required graphics backend boundary.

## Legacy No-Session Graphics Mode
`LegacyNoSession` preserves old constructors and smoke-test APIs that do not ask
the caller to pass a session. Implementations may create short-lived resources
internally, but must not silently join managed shared caches or perf-exclusive
benchmark state.

Use it for compatibility and one-shot tests. Do not use it as the preferred API
for multi-window apps, games, web rendering, or benchmarking.

## Managed Shared Graphics Mode
`ManagedShared` is the normal app/game/UI mode. A managed session may retain and
share expensive resources across frames and related surfaces: device handles,
queues, allocators, shader and pipeline caches, immutable capability records, and
optimization provider facts.

Managed state is valid only inside the same session generation and compatible
policy hash. Device loss, backend switch, policy change, or target-feature change
must invalidate affected handles and provider facts.

## Perf Exclusive Graphics Mode
`PerfExclusive` is the benchmark/profiler mode. It isolates queues, allocators,
command pools, mutable pipeline caches, warmup state, and timing counters from
managed sessions so measurements are not polluted by app-managed state.

Perf mode may read immutable capability tables, but must reject mutable resource
sharing with `ManagedShared`. Cross-mode sharing errors should be typed and
visible in tests.

## Graphics Optimization Provider
A graphics optimization provider is a Simple Optimization Plugin provider used
by rendering and backend code. It can persist facts such as shader variant keys,
pipeline layout compatibility, SIMD width, memory alignment, backend feature
flags, CUDA kernel specialization choices, or WebGPU bind layout facts.

Provider state must be keyed by provider id, backend kind, target triple, session
mode, and policy hash. `ManagedShared` and `PerfExclusive` providers must not
share mutable state.

## Qualcomm Vulkan Graphics Profile
Qualcomm graphics support is modeled as an Adreno profile over Vulkan, not as a
Metal backend. Current profile keys:

- `qualcomm-adreno:vulkan:arm64`
- `qualcomm-adreno:vulkan:arm32`
- `qualcomm-adreno:vulkan:arm32+arm64`

ARM32 and mixed ARM32/ARM64 entries are preparation profiles. Runtime support
still depends on OS, driver, loader, and executable-memory/JIT availability.

## ARM Mixed JIT
ARM mixed JIT is a facade over explicit ARM64 (`aarch64`) and ARM32 (`arm32`)
JIT handles. It provides width-dispatched compile, call, and query helpers while
keeping architecture-specific code generation, executable mapping, and icache
flush rules separate.

Policy:
- Release/native link path should prefer LLVM-compatible object generation.
- Debug/dev can keep Cranelift path.
- SMF metadata/flags must carry enough backend/PIC info so loader/linker can enforce compatibility.
- `ObjectProvider.prefer_backend` is enforced behavior, not advisory config.
- `--fixed-be` maps to the LLVM-fixed validation path used by builds and linker tests.

## Simple Optimization Plugin
Simple Optimization Plugin is the named extension point for reusable compiler and interpreter optimizations.

- It packages a semantics-preserving optimization provider so similar Simple programs can gain performance without per-application ad hoc rewrites.
- It applies before or around backend lowering: syntax normalization, HIR, MIR, pattern idioms, interpreter dispatch, and backend-independent metadata.
- It is not the same thing as an LLVM pass plugin. A Simple Optimization Plugin may improve LLVM IR quality, but LLVM still owns the standard IR optimizer and CPU backends.
- Hot and bootstrap-critical providers should be built into the compiler/interpreter.
- Optional, experimental, or out-of-tree providers may load dynamically only through a stable manifest and ABI.
- Providers must declare facts they require and facts they produce; they must not lie about overflow, aliasing, non-nullness, or target layout.
- All three optimizer subsystems — MIR optimizer (`60.mir_opt`), source-level optimizer (`90.tools/perf`), and hotspot optimizer (`95.interp/execution`) — share the unified `OptimizerPlugin` trait. Plugins declare their `scope` (Mir/Source/Both) and `apply_mode` (Static/Dynamic/Both) to participate in compile-time pipelines and/or runtime JIT planning through the same registry.

See:
- `doc/07_guide/compiler/optimization/compiler_optimization_plugin.md`
- `doc/04_architecture/compiler/perf/simple_optimization_plugin.md`
- `doc/06_spec/app/compiler/feature/simple_optimization_plugin_spec.md`
- `doc/02_requirements/feature/unified_optimizer_plugin.md`

## Must-check tiers

The mandatory release-safety split between a lightweight interactive push
consumer and an expensive bootstrap evidence producer. The push tier validates
committed tree structure plus a source-fresh textual SDN ledger, with bounded
ref count and evidence hashing. The bootstrap tier runs compiler phases,
full/exhaustive checks, Sdoctest, Caret, platform, and performance producers,
then atomically promotes only explicit PASS evidence. TODO remains visible debt,
never an implicit pass.

## MIR Optimizer
The compile-time static optimization pass pipeline in `src/compiler/60.mir_opt/`. Runs deterministic passes (DCE, const-fold, inline, CSE, GVN, copy propagation, loop optimization, auto-vectorization, bounds-check elimination, tail-call optimization, strength reduction, string-builder optimization) on MIR before backend codegen. Passes implement `trait MirPass` and register via `DynamicPassRegistry` / `OptimizerManifest`. Controlled by `OptLevel` (nil/Size/Speed/Aggressive).

## Source-Level Optimizer
The developer-facing analysis tool in `src/compiler/90.tools/perf/optimizer.spl`. Detects source-level anti-patterns (string concatenation in loops, nested loops, missing memoization, dict lookup in tight loops) and emits human-readable suggestions. Currently a standalone CLI tool (`bin/simple perf/optimizer.spl <file>`). Planned: refactor patterns into `OptimizerPlugin` with `scope: Source` so the hotspot optimizer can reuse them at runtime.

## Hotspot Optimizer
Runtime profile-guided optimization in `src/compiler/95.interp/execution/tiered_jit.spl`. Monitors function execution counts via the tiered JIT (tier1/tier2 thresholds), detects hot functions, and triggers recompilation at `OptLevel.Aggressive` via the MIR optimizer pipeline. Uses `CLibParityRule` pattern rules and `OptimizationRuleProvider` from `60.mir_opt`. Currently also contains inline source-level heuristics (`jit_hotspot_source_has_*`) that duplicate `90.tools/perf` patterns — planned for unification via the `OptimizerPlugin` trait.

## Fully shared frontend
Frontend must be one shared implementation: Lexer -> Treesitter -> Parser.
No duplicated parser logic in interpreter, loader, or compiler.

### Shared pipeline
1. Lexer creates normalized tokens (same keyword and trivia rules).
2. Treesitter builds stable concrete syntax tree (CST).
3. Parser converts CST to shared AST/HIR entry model.

### Consumers
- Compiler, loader, local interpreter, and remote interpreter all consume the same AST/HIR contract.
- Feature flags only change backend/runtime behavior, not frontend syntax behavior.

### Where specialization is allowed
- After frontend output: lowering, optimization, codegen, loading, execution.
- Runtime-specific validation can be added after parse step, but must not fork grammar rules.

### Rule for logic sharing
- If logic is syntax/structure related, place it in frontend layer.
- If logic is runtime/link/load related, place it after frontend layer.
- This keeps one language behavior and avoids drift between tools.

### Frontend ownership boundary (must share)
- Keyword table, operator precedence/associativity, and token kinds are single source.
- Indentation/newline/trivia normalization is single source.
- CST node shape and AST/HIR entry conversion rules are single source.
- Parse diagnostics format (file/line/column/message) is single source.

### What must NOT happen
- Interpreter must not have private keyword or grammar branch.
- Loader/linker must not parse custom syntax with duplicated rules.
- Tooling parsers can be lightweight scanners, but they must not redefine language grammar.

### Extension workflow for new syntax
1. Add token/keyword once in shared lexer definitions.
2. Add CST handling once in shared Treesitter layer.
3. Add AST/HIR lowering once in shared parser layer.
4. Add/update shared tests for tokenization, CST, parse output, and diagnostics.
5. Only then add backend/runtime behavior (lowering/codegen/interpreter/load).

### Compatibility and rollout rule
- Old and new frontend versions must both parse existing code during migration window.
- If behavior changes, version the feature gate at frontend boundary, not in runtime.
- Remove temporary forks after migration; keep one final shared path.

### Done checklist (frontend sharing complete)
- Same source text produces same AST/HIR for compiler and interpreter path.
- Same syntax error gives same diagnostic message and location in all consumers.
- No duplicated parser grammar file exists for Simple core language.
- CI includes cross-path parse parity tests.

### Minimal flow contract (reference)
```simple:skip
source -> shared lexer -> shared treesitter(CST) -> shared parser(AST/HIR)
      -> (compiler lower/codegen) OR (interpreter eval) OR (loader/link path)
```

### Current shared entrypoints (2026-02-18)
- Core frontend runner: `src/compiler_core/frontend.spl`
- Full frontend runner: `src/compiler/frontend.spl`
- Core consumers now call shared core frontend entrypoints:
  - `core_frontend_parse_reset`
  - `core_frontend_parse_append`
  - `core_frontend_parse_isolated`
- Full compiler driver now calls `parse_full_frontend` instead of inlining phase 2 logic.


## Bootstrap
The 7-phase pure-Simple self-hosting build chain orchestrated by
`scripts/bootstrap/bootstrap.shs` (with thin platform launchers
`bootstrap.sh`, `bootstrap.ps1`, and `bootstrap.cmd`) over
`scripts/bootstrap/phase1.shs`..`phase7.shs`. Writes `<output>/summary.sdn`
(`simple-bootstrap-summary-v1`). Full bootstrap (`--full`) runs **Phase 1→5**;
the default range runs **Phase 4→5** (reusing an existing compiler); `--from=N`
and `--to=N` select any sub-range (`--with-p6` / `--with-p7` opt into optional
phases). Windows defaults to GNU ABI (`--mingw` / `llvm-mingw` UCRT, never
GCC); `--msvc` (`clang-cl`) is opt-in.

**Stage N → Phase N terminology mapping:**
- **Phase 1** (`phase1.shs`, formerly *Stage 1 / seed*): Builds the Rust seed
  compiler (`src/compiler_rust`) and runtime archives (`phase1-seed.env`),
  receipt-free.
- **Phase 2** (`phase2.shs`, formerly *Stage 2* + *Stage 3* provenance tail):
  Builds and admits the receipt-free Stage-2 trust root from a frozen source
  packet, verifies Stage-2 compiler tests, and optionally runs the P2-tail
  provenance-bound Stage-3 self-host check when `--produce-receipt=<typed-reason>`
  (`//bootstrap:stage3`) is given.
- **Phase 3** (`phase3.shs`, protected): Thin debug-only wrapper invoking
  `phase4.shs --debug-only` with Phase 3 provenance (`SIMPLE_PHASE4_FROM_P3=1`).
- **Phase 4** (`phase4.shs`, protected, formerly *Stage 4*): Runs **P4a**
  (debug compiler `simple-debug`, debug backend dynlibs, `G-P4A-DYN-SPY-SANITY`,
  and the P4a GPU provider dynload registry gate
  `scripts/check/check-gpu-provider-dynload-registry.shs`, skipped on a
  content-keyed cache hit when not invoked from P3) followed by **P4b** (static
  host-CPU `simple` with `--link-mode=one-binary` and
  `src/compositions/backends_host_only`, release backend dynlibs selected by
  `--needed-backends=auto|all|none|csv`, Stage-5 tools including
  `simple_test_runner`, and in-CLI `simple lint` check). Defaults to
  `--build-mode=file` (`--build-mode=phased` maps to sharded HIR/MIR). Validates
  `//bootstrap:stage4` receipts when supplied.
- **Phase 5** (`phase5.shs`, protected, formerly *Stage 5 tools + essential apps*):
  Verifies the 4 mandatory Stage-5 tools (`simple_test_runner`,
  `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`) and
  builds/checks the 4 base essential apps (`devhub`, `caret`,
  `postgres_mimic_server`, `simple_web_server`; `t32`/`spipe`/`obsidian` MCP
  servers excluded), owns the authoritative per-host backend dynlib list
  (`--list-backends`), and writes `<output>/essentials/STATUS`
  (`<name>: ok|failed|not-built: <reason>`).
- **Phase 6** (`phase6.shs`, optional `--with-p6`): Advisory Cranelift backend
  check via `scripts/check/check-cranelift-aot-aggregates.shs`; exits `75` with
  `SKIP: <reason>` when host arch is unsupported or prerequisites are absent.
- **Phase 7** (`phase7.shs`, optional `--with-p7`): Advisory pure-Simple linker
  relink comparison; currently exits `75` with
  `SKIP: pure-Simple linker not implemented (todo 804)`.

**Compatibility status:** `scripts/bootstrap/bootstrap-from-scratch.sh` remains
hash-sealed in `config/check/bootstrap_protected_scripts.sdn` as the
transitional engine delegated to by `phase1.shs`/`phase2.shs` and existing
callers until end-to-end verification and zero-caller retirement.
(Historical note: an earlier C++20/CMake 5-step `seed -> core1/core2 -> full1/full2`
concept was superseded by the Rust-seed to pure-Simple self-hosted chain above.)
See `doc/07_guide/tooling/bootstrap_options.md`,
`doc/07_guide/tooling/phase3_phase4_shared_build.md`, and `.claude/rules/bootstrap.md`.

## SStack
SStack (Superpowers + GSD + GStack) is the unified development pipeline orchestrator.
It combines BDD/TDD spec-first workflow (Superpowers), sub-40% context budget per phase with fresh agents (GSD), and specialized role agents with data flow pipeline and quality gates (GStack).
Runs 8 phases: dev, research, arch, spec, implement, refactor, verify, ship.
State file at `.sstack/<feature>/state.md` is the sole communication channel between phases.
Integrates cooperative workflow: Phases 2-3 delegate to Codex/Gemini when available, fall back to Claude solo with notification when unavailable or quota-exceeded.

## Dev Workflow
Current Codex feature development routes through `/sp_dev`. Legacy `/sstack`
docs remain for historical SStack references, but `/dev` is no longer a
standalone Codex skill.

## SPipe
SPipe is the BDD (Behavior-Driven Development) test framework for Simple.
Uses `describe`/`it`/`expect` blocks with built-in matchers. Integrated into sstack Phase 4 (spec-first, before implementation).
Coverage markers: `# @cover src/path/to/impl.spl <pct>%`.

## Anchored Pattern Class
In typed evidence (`check_full_pattern`), a pattern is a class token (`hex`, `digit`,
`alnum`) plus an exact length or `*` — never a regex and never a substring match. The
whole selected value must consist of that class end-to-end, so a value that merely
*contains* the right shape fails. Prevents a truncated or prefixed identifier from
passing review. See `doc/07_guide/infra/sspec_typed_evidence.md`.

## Canonical Evidence
The parsed, structured form an observation (screenshot, terminal grid, protocol
transcript, bytes, scene graph) is normalized into after a format adapter runs, prior to
oracle comparison. `CanonicalEvidence` is the shared shape both `OracleSpec` selectors and
the comparator operate on. See `src/lib/common/spec/evidence/model.spl`.

## Closed vs Open Oracle
`oracle_spec(...)` is closed by default: any field the oracle never mentions fails the
capture. `oracle_spec_open(...)` must be chosen deliberately to accept unmentioned fields.
Prevents a new protocol/response field from silently entering the accepted contract
because nobody decided to accept it. See `doc/07_guide/infra/sspec_typed_evidence.md`.

## Evidence Manifest
The receipt that makes a generated scenario manual falsifiable: schema, evidence/profile
ids, spec path and SHA-256, provider id and version, run id, environment fingerprint,
artifact SHA-256, and status. `evidence_manifest_is_complete` rejects a manifest missing
its spec hash, provider identity, run id, or artifact hash, since without them a stale
manual can't be told apart from a current one no matter how green its checks are. See
`src/lib/common/spec/evidence/model.spl`.

## Evidence Selector
A path expression into `CanonicalEvidence` naming which part of an observation an
`OracleSpec` check applies to (e.g. `response.headers.request-id`). A selector that
resolves to nothing, or ambiguously to more than the declared cardinality, fails the
capture rather than silently verifying nothing. See
`src/lib/common/spec/evidence/evidence_comparator.spl`.

## Manual Block
A generic, provider-emitted record describing one unit of a generated manual (e.g. a
comparison result rendered for a reader). Runtime code never renders Markdown itself —
`spipe_docgen` is the sole renderer and can always fall back to a generic rendering of an
unknown block, since capture and docgen run in separate processes sharing only files. See
`doc/07_guide/infra/sspec_typed_evidence.md`.

## Oracle Spec
The typed, data-declared set of checks (`check_exact`, `check_full_pattern`,
`check_ignore`, `check_multiset`, `check_ordered`, `check_numeric_tolerance`,
`check_bind`/`check_same_as`, ...) that `compare_evidence` evaluates fail-closed against
`CanonicalEvidence` to produce a `ComparisonResult`. Replaces "attach a capture to the
manual" with an explicit, checkable verdict. See
`src/lib/common/spec/evidence/model.spl`.

## SSpec (Modern SSpec)
An SSpec is an executable specification (`*_spec.spl`) run by SPipe. **Modern
SSpec** means the spec is written manual-first so `spipe-docgen` generates a
professional scenario manual, not a test log: user-voice `"""..."""` docstrings,
outcome-named `it` blocks, imperative `step("...")` calls or named step helpers,
capture evidence (tui_grid, gui_image, protocol_json/binary, bit_table with
8/16/32-bit aligned views, statistics, or user-registered kinds), edge cases
folded via `@manual`, sections via `@manual_section`, and `@req` traceability
links. Quality bar: `doc/07_guide/app/spipe/scenario_manual_example.md` and
`doc/07_guide/app/spipe/manual_examples/`. Anti-patterns:
`doc/07_guide/infra/sspec_antipatterns.md`. Requirements: FR-1..FR-6 in
`doc/02_requirements/feature/sspec_scenario_manual.md`; capture extension
design: `doc/05_design/sspec_capture_extension.md`.

## Typed Evidence
The Modern SSpec model that separates an *observation* (screenshot, terminal grid,
protocol transcript, bytes, scene graph — proof something was captured) from an
*oracle* (a data-declared `OracleSpec` that decides whether the observation was
correct). Pipeline: `EvidenceRequest` → provider → `RawArtifact` → format adapter →
`CanonicalEvidence` → `OracleSpec` + comparator → `ComparisonResult` → `ManualBlock[]`.
Prevents the false green of a capture nobody actually checked. See
`doc/07_guide/infra/sspec_typed_evidence.md`,
`src/lib/common/spec/evidence/model.spl`,
`src/lib/common/spec/evidence/evidence_comparator.spl`.

## Simple Counterparts Compare Test
The program name for the differential/oracle framework that runs the Simple
implementation and an independent open-source counterpart over the SAME input
at a frozen boundary, then compares their outputs under a declared relation,
refusing to report a pass when nothing meaningful was compared. There is
exactly one such program — see `doc/00_llm_process/feature_expert/
counterpart_conformance/skill.md` before starting a second one. Model +
evidence projection: `src/lib/common/spec/evidence/counterpart/`; matrix
compare, relation engine, provider registry, converter graph, artifact store,
and native/process/worker providers: `src/lib/nogc_sync_mut/spec/evidence/
counterpart/`; native ABI: `src/runtime/counterpart_abi_runtime.c`. Design:
`doc/05_design/infra/counterpart/counterpart_conformance_infrastructure_design_2026-08-09.md`;
ADR: `doc/04_architecture/infra/adr/adr_counterpart_conformance_contract_freeze_2026-08-09.md`.

## Counterpart
An independent implementation used as an oracle for the Simple Counterparts
Compare Test — e.g. a real upstream engine, library, or reference binary run
out-of-process, never a hand-authored expected value and never the candidate's
own output relabeled as expected. See `src/lib/common/spec/evidence/
counterpart/model.spl`.

## Boundary (Counterpart)
The frozen comparison point for a Counterpart run, named
`<domain>.<mdsoc-layer>.<stage>@<schema-version>` — e.g.
`vulkan.shader.spirv_binary@1`. The schema version pins the shape being
compared so a later format change is a new boundary, not a silent
reinterpretation of an old one. See `src/lib/common/spec/evidence/
counterpart/model.spl`.

## Independence Group
The unit that actually counts as "one reference" in a Counterpart comparison:
two wrappers over the same upstream engine are ONE independent reference, not
two, regardless of package or binary name. Verified from the host (e.g. all
six Mesa Vulkan ICDs resolve to the single `mesa-vulkan-drivers` package via
`dpkg -S`), not hand-declared — independence groups were unverified
hand-authored labels until this was fixed. See
`doc/00_llm_process/feature_expert/board_vulkan/skill.md` fact 4.

## Relation (Counterpart)
The declared comparison rule a Counterpart run's outputs are judged under —
`byte_exact`, `canonical_exact`, `structural_equal`, `image_exact`,
`cross_decode`, `round_trip`, among others. The relation, not the comparator,
decides how strict the check is; see Conversion Loss for the rule governing
which relations a lossy converter may sit in front of.

## Execution Receipt
The record that a Counterpart's actual reference tool was executed for a given
run — as opposed to its output being fabricated, cached from an unrelated run,
or silently substituted. Kept on a separate plane from the logical artifact
and the provenance receipt; collapsing the three planes is how a GPU-claimed
lane can actually run on CPU. See `doc/00_llm_process/feature_expert/
counterpart_conformance/skill.md`.

## GPU Gate
The check that a Counterpart run claiming GPU execution actually dispatched to
a GPU rather than a CPU fallback path, verified via the Execution Receipt
rather than trusted from a config flag or provider label.

## Vacuity (Counterpart)
A Counterpart run with zero comparisons made, zero counterpart sources
actually executed, or an empty artifact is a **failure**, never a pass — the
same fail-closed discipline as Vacuous Oracle below, applied to the
counterpart-comparison plane. A verdict with `executed=0` is a parse error and
one with `timeout=1` is a harness-budget kill; neither is evidence in either
direction. See `doc/00_llm_process/feature_expert/board_vulkan/skill.md`
fact 7.

## Conversion Loss
No **exact** relation (`byte_exact`, `canonical_exact`, …) may traverse a
lossy converter in the Counterpart converter graph — the rule lives in exactly
one place, `relation_requires_exactness` + `relation_max_permitted_loss_rank`
in `src/lib/nogc_sync_mut/spec/evidence/counterpart/`, and must not be
re-derived elsewhere. Canonicalization for a boundary must be stated as an
explicit, named rule (never a heuristic like reachability filtering or address
masking) — a reachability filter that deleted `OpLabel`/`OpExtInstImport`
let a candidate emitting no basic-block label pass a `byte_exact` SPIR-V
comparison; the same class of bug recurred independently as an address mask
wide enough to erase the operand under test.

## Vacuous Oracle
An `OracleSpec` whose checks assert nothing about the system under test even though it
reports PASS — e.g. every check is `check_ignore`, or every check is pattern-only
(`check_full_pattern`) and resolves against zero actual nodes. `compare_evidence` fails
these closed (all-ignore fails; zero positive resolutions fails) rather than reporting a
clean pass over an empty or unexamined observation. See
`doc/07_guide/infra/sspec_typed_evidence.md` §5.

## Simple RenderDoc

Shorthand for **Simple 2D RenderDoc Backend Equivalence**, the repo-native
counterpart for versioned backend render records, validation, canonical
serialization, field-level diff, exact pixel equivalence, QEMU/board receipts,
and pure-Simple inspection of external RenderDoc captures. It is not a
RenderDoc fork and is not synonymous with the `capture-simple` wrapper.
Capture evidence is byte-bound: the producer records a lowercase SHA-256 and
the Simple gate recomputes it before and after replay inspection.

The record/diff/equivalence and RDC-inspection cores exist. Completion still
requires fresh admitted pure-Simple, QEMU/native-host, and live capture evidence
for the target environment.

- Architecture: `doc/04_architecture/simple_2d_renderdoc_backend_equivalence.md`
- Core: `src/lib/common/renderdoc/backend_render_record.spl`
- Guide: `doc/07_guide/tooling/renderdoc_capture_infra.md`
- SPipe/LLM wiki: `doc/00_llm_process/feature_expert/simple_renderdoc/skill.md`

## Cooperative Workflow
Multi-LLM pipeline integrated into SStack. Phases 2-3 can use Codex (`/research_codex`) and Gemini (`/gemini_ui_design`) for richer output.
Pipeline never blocks on missing providers — every phase is self-sufficient with Claude alone.
Availability detected at runtime; fallback logged in state file as `> [!NOTE]`.

## Deployment Coverage check
"@deplyment_coverage" is tagged testcase.
It run 2 times.
1. all selected deployment coverage testcases are run first.
when it run callback coverage verifier to runner.
actually it is logged as deployment coverage test loading step.
2. when all none deployment coverage test are ran, it run callback coverage verifier.
it will be showed deployment coverage test running step.
will result by coverage verifier.
Test runner to check file coverage which deployment coverage testcase monitoring to gen coverage on different directories.
before to go 2. step, make link files to overall coverage directory and make each depoyment coverage tests directoy and make link on there.
It can specify coverage listen target by file(however it not specify filename self but module path), and threashold by file or class.
```text
# @deplyment_coverage
describe "Parser deplyomeent coverage":
  it "should cover LLVMBackend":
    val parser_test = test_group([test.parser.*])
    parser_test.check_coverage(core.parser.llvm_backend.FILE, 50/*branch coverage*/) # it make coverage check callback and register llvm_backe.spl to generate coverage.
  it "should cover CranliftBackend codegen class":
    val cranlift_backend_test = test_group([test.parser.cranlift_backend.*])
    cranlift_backend_test.check_coverage(core.parser.cranlift_backend.FILE, 50, core.parser.cranlift_backend.Codegen.class) # it check Codegen class coverage.
    creanlift_backend_test.check_coverage(.....)


```

---

## Simple Gui Texture Tree Interface (SGTTI)

Unified read-only interface for inspecting GUI state as a texture/widget tree
hierarchy. SGTTI normalizes surfaces from four sources — TRACE32 text windows,
Simple UI access snapshots, host WM top-level windows, and **SimpleOS compositor
surfaces** — into one `WinTextSnapshot` tree that the `win_text_access` core
exposes through snapshot/query/action operations.

Consumers access SGTTI through the `play_wm_text_*` MCP tools or the
`win_text_*` API in `common.ui.win_text_access`. Each source produces
`UiAccessNode` trees with source-specific props; the shared query/action layer
handles filtering, find, and routing uniformly.

The compositor source (`WIN_TEXT_SOURCE_COMPOSITOR`) bridges `Compositor`
surfaces into access nodes, including in **hidden WM mode** where the compositor
populates its surface tree without rendering to a display backend — enabling
headless GUI testing.

Key paths:

- **Common core:** `src/lib/common/ui/win_text_access.spl`
- **Compositor adapter:** `src/os/compositor/gtti.spl`
- **WM hidden mode:** `src/os/compositor/wm_core.spl` (`WM_MODE_HIDDEN`)
- **MCP tools:** `src/app/mcp/main_lazy_play_tools.spl` (`play_wm_text_*`)
- **Hub re-exports:** `src/lib/common/ui/access.spl`

---

## MDSOC+ (Architecture)

**MDSOC outer + ECS business layer.** Default architecture for SimpleOS userland services and apps since 2026-04-17. The MDSOC capsule boundary (manifest, ports, capabilities, lifecycle) stays unchanged; inside a capsule, mutable domain state is modelled with an ECS `World`. Kernel (`src/os/kernel/`) and drivers (`src/os/drivers/`) stay MDSOC-only and do **not** use ECS. See `mdsoc_architecture_tobe.md#mdsoc-plus-ecs-business-layer`.

## ECS (Entity-Component-System)

The internal business-state model used inside every MDSOC+ capsule. Three elements:

- **Entity** — opaque `u64` identifier with a generational index; stable for its lifetime. Holds no data itself.
- **Component** — POD struct stored in a `ComponentStore<T>` column (struct-of-arrays layout). A process, socket, or window is the *union* of components attached to its entity; there is no "Process class".
- **System** — free function `fn sys_name(world: &mut World, dt: Duration)` that runs typed queries over the world and mutates matching entities.

ECS replaces inheritance-style struct nesting. Composition via components is the whole point (and CLAUDE.md forbids inheritance anyway).

## World (ECS)

The per-capsule container of entities, component stores, and a system schedule. Each userland service owns exactly one `World`. Imports via `use std.ecs`. Defined in `src/lib/nogc_sync_mut/ecs/world.spl` (sync-mutable variant) and `src/lib/gc_async_mut/ecs/world.spl` (GC-friendly variant).

## Query (ECS)

Compile-time typed iterator over entities that carry a given component tuple. Example: `world.query::<(Pid, ExitStatus)>()` yields every process entity that has both `Pid` and `ExitStatus` components. Filters include `With<T>`, `Without<T>`, and change-detection markers `Added<T>`, `Changed<T>`, `Removed<T>`.

## ComponentStore (ECS)

The per-component dense column that backs a `World`. Struct-of-arrays layout for cache efficiency: `ComponentStore<T>` holds a `dense: [T]` array + sparse entity→slot index. Adding a component appends; removing swaps-with-last. Defined in `src/lib/nogc_sync_mut/ecs/component_store.spl`.

## Change Detection (ECS)

`Added<T>`, `Changed<T>`, `Removed<T>` tick flags on components, used by the Reincarnation Server (RS) to snapshot only the modified slice of a capsule's World during state transfer across a restart. Defined in `src/lib/nogc_sync_mut/ecs/change_detection.spl`.

Cross-ref: MDSOC capsules in `src/os/services/**` and `src/os/apps/**` use ECS for internals; kernel capsules in `src/os/kernel/**` and driver capsules in `src/os/drivers/**` do not.

## RenderBackendCore (Engine2D)

The minimum required interface for a 2D rendering backend. Contains 12 methods: lifecycle (`init`, `shutdown`, `present`), identity (`name`, `width`, `height`), readback (`read_pixels`), clipping (`set_clip`, `clear_clip`), and three irreducible drawing primitives (`clear`, `draw_rect_filled`, `draw_image`). Any backend implementing only Core gets full advanced rendering via the stateless emulation layer. Defined in `src/lib/gc_async_mut/gpu/engine2d/backend_core.spl`.

## RenderBackendAdv (Engine2D)

Optimized operations that backends SHOULD implement natively for performance but CAN omit. Contains 23 methods across 7 categories: shapes (`draw_rect`, `draw_line`, `draw_circle`, `draw_circle_filled`, `draw_rounded_rect`, `draw_triangle_filled`, `draw_ellipse`, `draw_ellipse_filled`, `draw_arc`, `draw_bezier`, `draw_polygon_filled`, `draw_polyline`), thick outlines (`draw_rect_thick`, `draw_circle_thick`, `draw_rounded_rect_outline`), gradients (`draw_gradient_rect`, `draw_gradient_rect_h`, `draw_radial_gradient`), text (`draw_text`, `draw_text_bg`), alpha blending (`draw_rect_blend`, `draw_image_blend`), and scaled image (`draw_image_scaled`). Every method is statelessly emulatable from RenderBackendCore. GPU backends implement these as dedicated compute kernels; minimal backends skip them. Defined in `src/lib/gc_async_mut/gpu/engine2d/backend_adv.spl`.

## Stateless Emulation Layer (Engine2D)

A set of standalone `emu_*` functions that implement every RenderBackendAdv operation using only RenderBackendCore methods. **Stateless** means: no mutable module state, no caches, no internal buffers — each function takes the core backend + operation parameters, composes Core calls, and returns. Algorithms: Bresenham (lines), midpoint (circles/ellipses), scanline fill (triangles/polygons), De Casteljau (bezier), row/column lerp (gradients), distance-based lerp (radial gradient), Porter-Duff src-over (alpha blend), nearest-neighbor resample (scaled image), bitmap font iteration (text). Defined in `src/lib/gc_async_mut/gpu/engine2d/backend_emu.spl`.

## GpuFfiMode (Engine2D)

Enum with two variants: `Static` (extern fn resolved at link time against the runtime) and `Dynamic` (DynLib.load via host `dlopen` at runtime). For the pure GUI SMF dynlib release path, raw host `Dynamic` loading is diagnostic/compatibility only: the default GUI artifact is an SMF dynlib package (`loader=smf_dynlib`, `dynload=smf_dynlib`) and hosted macOS/Linux adapters use SFFI only to call the extracted SMF payload (`host_dynload=sffi`). SimpleOS uses the SMF loader path for the same artifact contract; full raw shared-object mapping remains separate from GUI release acceptance. Defined in `src/lib/gc_async_mut/gpu/engine2d/ffi_dispatch.spl`.

## SReplay

Simple Replay Debugger. A deterministic replay and reverse debugging system spanning 6 tracks: QEMU full-system replay, SimpleOS kernel event log, process-level rr, Simple language semantic trace, container checkpoint/replay, and Simple-native VM replay. All tracks share the `ReplayBackend` trait and unified trace format. Guide: `doc/07_guide/sreplay.md`. Core library: `src/lib/nogc_sync_mut/replay/`.

## ReplayBackend (SReplay)

Shared trait implemented by all 6 SReplay tracks. Defines the interface for `start_recording`, `start_replay`, `stop`, `save_checkpoint`, `restore_checkpoint`, `list_checkpoints`, `reverse_step`, `reverse_continue`, and `session_info`. Defined in `src/lib/nogc_sync_mut/replay/backend.spl`.

## ReplayConfig (SReplay)

Configuration struct for replay sessions. Contains target architecture (`Arch`), mode (Record/Replay), kernel path, trace file path, QEMU machine type, memory size, GDB port, QMP socket path, and extra arguments. Defined in `src/lib/nogc_sync_mut/replay/types.spl`.

## Reverse Execution (SReplay)

NOT literal backward instruction execution. SReplay reverse debugging works by: (1) finding the nearest checkpoint before the target, (2) restoring that checkpoint, (3) replaying forward to the target event. Exposed via GDB MI `reverse-step`/`reverse-continue` and DAP `stepBack`/`reverseContinue`.

## Checkpoint (SReplay)

A saved snapshot of execution state (registers, memory, ring buffer position) that enables fast restore during replay. QEMU checkpoints use QMP `savevm`/`loadvm`. Process checkpoints use page-level CoW via `/proc/<pid>/pagemap`. Baremetal checkpoints store cycle count, PC, SP, and ring buffer state.

## Semantic Trace (SReplay)

Compiler-generated debug events injected at MIR level (Track 4). Four instrumentation levels: `none` (production), `functions` (enter/exit), `objects` (+ alloc/drop/move), `full` (+ variable writes, borrows, async). Injected by `src/compiler/50.mir/mir_debug_trace_injection.spl`. Controlled by `--debug-trace` flag.

## Chaos Scheduler (SReplay)

Process-level replay scheduler (Track 3) with 4 strategies: RoundRobin, Random, YieldHeavy, StarvationProbe. Used with `simple record --chaos ./app` to expose concurrency bugs by randomizing thread scheduling. Defined in `src/lib/nogc_sync_mut/replay/process/chaos_scheduler.spl`.

## Divergence Detection (SReplay)

Kernel replay verification (Track 2). Compares recorded events against live execution during replay. Reports mismatches as `DivergenceRecord` with kind (ScheduleMismatch, SyscallResultMismatch, TimerValueDrift, etc.), expected/actual values, and cycle count. Defined in `src/os/kernel/replay/divergence.spl`.

## Event Ring Buffer (SReplay)

Fixed-size pre-allocated ring buffer for recording nondeterministic events. Kernel version uses BSS allocation (64K entries, no heap). Baremetal version stores kind, timestamp, val_a, val_b per entry. FIFO order. Defined in `src/os/kernel/replay/log_buffer.spl` (kernel) and `src/lib/nogc_async_mut_noalloc/replay/bm_replay_core.spl` (baremetal).

## Trace Package (SReplay)

Unified trace format (`.sr/` directory) shared across all 6 tracks. Contains: `manifest.sdn` (metadata), `events/` (compressed event streams), `payloads/` (large binary data), `checkpoints/` (register state + memory deltas), `indexes/` (B-tree indexes for memory writes, source lines, object history, schedule). Defined in `src/lib/nogc_sync_mut/replay/trace_format.spl`.

## Address (SReplay)

Architecture-neutral address representation: `struct Address { bits: i32, value: i64 }`. The `bits` field is 32 or 64; upper bits are zero for 32-bit targets. Never use raw pointers in trace formats. Defined in `src/lib/nogc_sync_mut/replay/types.spl`.

## Simple DB

Two-tier database system written in Simple (formerly codenamed **spostgre**).

**Simple DB Embedded** (stdlib) — lightweight embedded database for compiler metadata and app-level table storage. Ships with every Simple installation. SDN format, atomic file I/O, QueryBuilder, string interning. No server required.

**Simple DB Full** (example) — PostgreSQL-compatible storage engine. Keeps PostgreSQL's conceptual model — 8 KiB pages, MVCC via `xmin`/`xmax`, HOT chains, WAL-first durability, TOAST — but replaces the physicalization layer with append-only NVFS arenas. Architecture follows MDSOC+ (capsule + internal ECS): eight systems (`sys_commit`, `sys_wal_flush`, `sys_checkpoint`, `sys_vacuum`, `sys_buffer_evict`, `sys_pmap_publish`, `sys_blob_gc`, `sys_capability_probe`) over component entities.

**Shared interface** (`simple_db_if`) — trait contracts both tiers implement. Application code targets these traits and can swap between embedded and full backends.

Key paths:

- **Shared traits:** `src/lib/nogc_sync_mut/simple_db_if/`, `src/lib/gc_async_mut/simple_db_if/`
- **Embedded (stdlib):** `src/lib/nogc_sync_mut/database/` — BugDB, TestDB, FeatureDB, QueryBuilder, atomic I/O
- **Full engine (submodule):** `examples/11_advanced/simple_db/` → `https://github.com/ormastes/simple-spostgre.git`
- **DBFS tests:** `test/02_integration/storage/dbfs/` — btree, pager, WAL, checkpoint, intent log, NVMe, capability, recovery
- **Research:** `doc/01_research/simple_db_research.md`
- **Design:** `doc/05_design/simple_db_design.md`, `doc/05_design/nvfs/from_simple_db.md`
- **Accel / SIMD:** `doc/05_design/simple_db_shared_accel_simd.md`
- **Feature requests:** `doc/08_tracking/feature/simple_db_requests.md`
- **Guide:** `doc/07_guide/simple_db.md`

## DBFS (Database Filesystem)

A filesystem that uses database techniques (B-tree indexing, WAL journaling, page-level checkpointing, intent logging) to manage metadata and file nodes. Similar to how btrfs uses B-trees for filesystem metadata. Backed by NVFS arenas with NVMe passthrough support. DBFS is primarily a filesystem component — it applies DB logic to file/inode management. Because it uses DB-like data structures internally, it also provides a DB-optimized storage path that Simple DB Full can leverage for its page/WAL/index operations, sharing primitives rather than duplicating them. Tests in `test/02_integration/storage/dbfs/`. Design in `doc/03_plan/nvfs_dbfs_real_filesystem.md`.

## SDN (Simple Data Notation)

Human-readable, version-control-friendly data format used by all Simple database modules. Analogous to JSON but with richer type annotations. All `*.sdn` files use atomic file I/O (shared read locks, exclusive write-rename pattern) to prevent corruption. Core infrastructure: `StringInterner` (20–40% space savings), `SdnTable`/`SdnRow` (in-memory table), `QueryBuilder` (fluent filter/sort/limit API). Defined in `src/lib/nogc_sync_mut/database/core.spl`.

---

# Simple RISC-V RTL Vocabulary

The Simple compiler includes a VHDL backend that compiles `.spl` source into synthesizable VHDL-2008. This enables writing RISC-V CPU cores, SoC peripherals, and complete systems in Simple, then deploying them to FPGA or simulating with GHDL. The following terms define this hardware pipeline.

## RTL (Register Transfer Level)

Hardware description at the register-and-combinational-logic abstraction. In Simple, RTL modules are `.spl` files that use only the VHDL synthesizable subset (integers, Bool, fixed-size Array, Struct, Enum — no floats, pointers, heap, GC). Pure functions represent combinational logic; state-returning functions represent clocked (sequential) logic. Defined in `src/lib/hardware/rv32i_rtl/` and `src/lib/hardware/rv64gc_rtl/`.

## VHDL Backend

The compiler backend that lowers MIR to VHDL-2008 entity/architecture pairs. Each function becomes one VHDL entity. The backend enforces the VHDL Hardware Subset Contract: floating-point, pointers, dynamic allocation, and runtime features produce hard compile errors. Defined in `src/compiler/70.backend/backend/vhdl/`. Contract documented in `doc/04_architecture/hardware/vhdl/vhdl_hardware_subset_contract.md`.

## VHDL Hardware Subset Contract

The exact set of Simple constructs that produce valid synthesizable VHDL. Supported: integer types (i8–i64, u8–u64), Bool, fixed-size arrays, structs (records), enums, arithmetic/comparison/bitwise operators, combinational/clocked/async-reset processes, component instantiation. Unsupported (hard error): floats, Unit, pointers, dynamic arrays, heap, GC, closures, polymorphism.

## RV32I RTL Capsule

The Simple-source RISC-V 32-bit base integer core. A single-cycle Harvard architecture translated from handwritten VHDL references into `.spl` that compiles through the VHDL backend. Modules: `pkg` (constants), `alu` (combinational ALU), `decode` (instruction decoder), `regfile` (32×32 register file), `lsu` (load/store unit), `core` (datapath top), `csr` (M-mode CSR file), `trap` (trap controller), `mmu_sv32` (Sv32 page table walker), `csr_s` (S-mode CSR extension). Defined in `src/lib/hardware/rv32i_rtl/`.

## RV64GC RTL Capsule

The 64-bit RISC-V core variant with G extensions (IMAFDC) and C (compressed). Widens all RV32I modules to 64-bit datapaths, adds W-suffix instructions (ADDW, SUBW, etc.), M extension (mul/div), A extension (LR/SC atomics), and Sv39 three-level MMU. Defined in `src/lib/hardware/rv64gc_rtl/`.

## SoC RTL Capsule

System-on-Chip peripherals and bus fabric, all written in Simple RTL:
- **UART16550** — 16550-compatible UART with 16-byte TX/RX FIFOs, baud rate generator, DLAB support. `soc_rtl/uart16550.spl`
- **CLINT** — Core-Local Interrupt controller with 64-bit `mtime` timer and `mtimecmp` comparator. `soc_rtl/clint.spl`
- **PLIC** — Platform-Level Interrupt Controller, 32 sources, priority/enable/claim-complete. `soc_rtl/plic.spl`
- **Boot ROM** — 4KB fixed ROM at 0x00001000 containing LUI+JALR jump to RAM. `soc_rtl/bootrom.spl`
- **RAM** — Synchronous SRAM model (BRAM on FPGA) with byte-enable sub-word writes. `soc_rtl/ram.spl`
- **Wishbone Interconnect** — Wishbone B4 classic bus fabric, 1 master N slaves, address-decoded. `soc_rtl/wb_interconnect.spl`
- **Mailbox** — GHDL test proof peripheral for simulation pass/fail signaling. `soc_rtl/mailbox.spl`
- **SoC Top** — Wires core + bus + all peripherals. Single-tick function = one clock cycle. `soc_rtl/soc_top.spl`

Defined in `src/lib/hardware/soc_rtl/`.

## Wishbone Bus

The on-chip interconnect protocol used by the Simple RTL SoC. Wishbone B4 classic with address decoding that maps the QEMU `virt` memory layout: Boot ROM (0x00001000), CLINT (0x02000000), PLIC (0x0C000000), UART (0x10000000), RAM (0x80000000), Mailbox (0x80FF0000).

## GHDL Simulation

Open-source VHDL simulator used for gate-level verification of Simple-generated RTL. The repo has 19+ GHDL runner scripts and testbenches covering RV32/RV64 smoke, boot, mailbox, semihosting, interrupts, Sv39, and Linux handoff. Runner defined in `src/lib/nogc_async_mut_noalloc/baremetal/ghdl_runner.spl`. Testbenches in `examples/09_embedded/fpga_riscv/rtl/tb_*.vhd`.

## Semihosting (RTL)

A 3-instruction magic sequence (`SLLI zero,zero,0x1f` → `EBREAK` → `SRAI zero,zero,0x7`) that the RTL core detects to perform host I/O during simulation. Used for GHDL test output (SYS_WRITEC for char output, SYS_EXIT for halt). The `core.spl` tracks a `semi_phase` FSM and captures a0/a1 register values as operation/parameter.

## Mailbox Protocol

MMIO-based proof channel for GHDL simulation tests. Software writes command (PUTC/EXIT/RESULT) + arguments to the mailbox at 0x80FF0000, then writes trigger magic (0x0000DEAD). The testbench monitors trigger and checks results. Spec in `doc/04_architecture/hardware/ghdl_rv32_mailbox_protocol.md`. Constants in `rv32i_rtl/pkg.spl`.

## FPGA Synthesis Flow

The pipeline from Simple source to FPGA bitstream: Simple `.spl` → VHDL backend → `.vhd` files → Vivado synthesis → bitstream. Orchestrated by `riscv_fpga_linux.spl` (board profiles), `synthesis_wrapper.spl` (TCL generation), `xdc_gen.spl` (pin/timing constraints). Vivado TCL scripts in `examples/09_embedded/fpga_riscv/build*.tcl`.

## Kria K26 (FPGA Target)

Xilinx Zynq UltraScale+ SoM (xck26-sfvc784-2LV-c) used as the primary FPGA deployment target. Features PS (Processing System) with hardened ARM cores and GEM (Gigabit Ethernet MAC), and PL (Programmable Logic) for the Simple RTL SoC. PL clock derived from PS via EMIO. PS-PL bridge uses AXI4-Lite ↔ Wishbone adapter. Support in `src/lib/hardware/fpga_k26/`.

## Behavioral Model vs RTL Module

Two representations of the same hardware in the codebase:
- **Behavioral model** (`src/lib/hardware/riscv_common/`): Software emulator using standard Simple (dynamic arrays, traits, full i64 arithmetic). Used for testing and reference. NOT synthesizable.
- **RTL module** (`src/lib/hardware/rv32i_rtl/`, `rv64gc_rtl/`, `soc_rtl/`): Synthesizable Simple restricted to the VHDL hardware subset. Pure functions = combinational logic, state-update functions = clocked logic. Compiles to VHDL-2008.

## Baremetal Server Stack

The software stack that runs on the RTL SoC (or QEMU) to serve HTTP:
- **Boot chain**: `_start` (asm) → `boot_main` → `riscv_boot_mem_init` (PMM + heap) → `os_main` → `start_http_server_baremetal`
- **TCP shim** (`src/os/kernel/net/tcp_shim.spl`): Bridges `rt_io_tcp_*` extern functions to the pure-Simple netstack service
- **IoDriver shim** (`src/os/kernel/net/driver_shim.spl`): Bridges the completion-based IoDriver model (submit/poll) to cooperative netstack polling
- **Thread shim** (`src/os/kernel/net/thread_shim.spl`): Single-core stubs (thread_create returns -1, cpu_count returns 1)
- **TLS shim** (`src/os/kernel/net/tls_shim.spl`): Embedded DER certificates, fake clock, LCG entropy for baremetal TLS
- **HTTP launcher** (`src/os/kernel/net/http_baremetal.spl`): Creates single inline Worker, registers app handlers, runs the event loop

## Three-Layer Verification

The validation strategy for the RISC-V RTL + SimpleOS system:
1. **GHDL** — gate-level RTL simulation, proves hardware correctness
2. **QEMU** — ISA-level emulation with virtio devices, proves OS + server stack
3. **FPGA (Kria K26)** — real hardware execution, proves deployment readiness

Each layer validates the next: GHDL proves RTL matches spec, QEMU proves software works on the ISA, FPGA proves the synthesized RTL runs the software.

## Extension Impl Block

An `impl ClassName:` block defined in a file OTHER than where the class is declared. Simple supports this pattern — it adds `me` methods to an existing class without modifying the original file. Used by the collection optimization pass (`collection_opt.spl`) to extend `CollectionOptimization` defined in `collection_opt_core.spl`. This is the workaround for the cross-module mutation loss bug.

## Cross-Module Mutation Loss (Interpreter Bug)

Interpreter bug where a free function `fn foo(self: MyClass, ...)` called across module boundaries loses field mutations on `self`. The caller sees stale values even though class instances are reference types. Same function body defined as a `me` method propagates correctly. Workaround: use extension impl blocks to define `me` methods. TODO filed in `collection_opt.spl`.

## Strictness Tiers (Script Modes)

A SECOND classification axis, **orthogonal to the Stdlib Memory Tiers (`src/lib/` — `nogc_sync_mut`/`nogc_async_mut`/`gc_async_mut`/`nogc_async_mut_noalloc`; see `.claude/rules/structure.md`)** (`nogc_sync_mut`, etc.). The memory tiers control the runtime/allocation model; strictness tiers control **code-quality strictness** — which lints fire, at what severity, and whether formal-verification coverage is gated. A build target picks one value on each axis; "reliable" is **not** a memory tier.

Three tiers, increasing strictness:

- **moderate** — relaxed/casual scripting strictness: lint advisory only, no primitive-use or proof gates. For scripts, prototypes, examples. (Default.)
- **lib** — library-code strictness: full current lint at error severity + minimal-public-surface / export-boundary checks (`wide_public` W0404, `star_export`); no formal-verification gate.
- **reliable** — strictest, a **ladder**: rung 1 = current lint level (run at compile **and** link, configurable severity); rung 2 = local/internal-primitive-use check, surfaced as a WARNING with verified auto-fix; rung 3 = formal-verification COVERAGE gate — each feature-level public class, and each main-class-of-file, HAS a discharged proof (a coverage meta-check, **distinct from running proofs**).

**Orthogonality:** any strictness tier composes with any memory tier — e.g. a `nogc_async_mut_noalloc` baremetal module can be built under `reliable`.

**Selection:** `simple.sdn [lints] profile=`, a CLI flag, or a `@profile()` file-header attribute; every check is overridable via `[lints]` / `@allow`/`@deny`.

**Supersedes** the rejected "High-robustness mode" (`simple_language_comparison.md:31`): instead of an unprovable monolithic guarantee, `reliable` is the configurable strict-lint + `@deny(non_exhaustive_match)` + proof-coverage realization that doc prescribed, dialed by context.

See also: Stdlib Memory Tiers (`src/lib/` — `nogc_sync_mut`/`nogc_async_mut`/`gc_async_mut`/`nogc_async_mut_noalloc`; see `.claude/rules/structure.md`) (the memory/runtime axis — do not conflate).

## SimpleOS LLVM/Clang Toolchain
The LLVM→SimpleOS cross toolchain is **already built** but easy to lose. The
cross clang/lld that emit `x86_64-unknown-simpleos` code live at
`build/os/llvm/cross-x86_64-unknown-simpleos/bin/` (`clang-20`, `ld.lld`,
`llvm-nm`); the LLVM/Clang 20 **source** is at `/home/ormastes/llvm-project`
(outside the repo); the sysroot (`crt0.o`, `libsimpleos_c.a`, `simpleos.ld`) is
`build/os/sysroot/`. Compile+link of a SimpleOS ELF works today; **in-guest
execution is blocked** (kernel exec handoff / P0-C QEMU smoke, and the missing
guest-native `build/os/clang_static/bin/clang_static`). Build driver
`src/os/port/llvm/build.spl`; gate `bin/simple run src/os/port/deploy_toolchains.spl -- --status`.

Full guide (locations + verified hello-world commands): `doc/07_guide/os/simpleos_llvm_toolchain.md`.
Blocker detail: `doc/08_tracking/bug/simpleos_in_guest_toolchain_execution.md`.

## Dead Nil-Coalesce Fallback (`??` on a non-Optional)

`expr ?? default` where `expr` is **not** an Optional. `??` fires only on `nil`,
so the default is **unreachable** — the expression silently evaluates to `expr`'s
own empty/zero value. No error, no warning; the idiom reads as correct.

Canonical instance: `env_get(key) ?? "fallback"`. `std.io_runtime`'s `env_get`
returns plain `text` (`src/lib/nogc_sync_mut/io_runtime.spl:174`), so an unset
variable yields `""`, never `nil`, and the fallback never runs. A **sibling**
`env_get` (`src/lib/nogc_sync_mut/src/config.spl:764`) *does* return `text?`,
where the same idiom is correct — so whether the code works depends on which
import is in scope. `src/lib/nogc_sync_mut/env/variables.spl:11` also returns
plain `text`.

`grep -rn 'env_get([^)]*) *??' --include=*.spl src examples` finds ~680
occurrences. **Occurrences, not bugs** — only `text`-returning imports are
broken; each site must be checked against its own import before being changed.

Cost a full investigation 2026-07-25: an empty path produced a
`ppm-write-failed` that was blamed on permissions, disk, payload size and
filename collisions (all verified fine) because the failing value was never
printed. Detail: `doc/08_tracking/bug/env_get_nil_coalesce_dead_fallback_2026-07-25.md`.

**Prevention:** a compiler diagnostic on `??` applied to a non-Optional — it is
provably dead code, and one warning covers every site at build time.

See also: Same-Name Divergence (below).

## Same-Name Divergence (One Name, Several Definitions)

The recurring structural defect in this codebase: **one name, multiple
definitions, silently diverged.** Same-named types collapse in the global symbol
registry — **first registration wins**, regardless of which module an importer
named — so the wrong definition can be bound with no diagnostic. Functions
diverge by *signature* instead (see Dead Nil-Coalesce Fallback).

Five instances found on 2026-07-25 alone, each surfacing as an unrelated-looking
failure:

| divergence | how it presented |
|---|---|
| `ant-trace` / `ant_trace` (29 dir pairs) | native-build module collision; repo-root builds fail |
| `CompiledSymbolKind` ×3 (one had `External` where others had `Const`) | `unknown variant 'Const'` deep in entry-closure discovery |
| `Engine2D` (nogc scene-graph vs GC immediate-mode) | GC-tier object pulled into a software render path; 40-min stall |
| `MouseEvent` (`ps2_mouse` struct vs `input_event` class) | `hir: struct 'ANY' field 'left_just_pressed'`; SimpleOS kernel build blocked |
| `env_get` (`text` vs `text?`) | `??` fallback never fires; empty path, misattributed write failure |

None of the five failed at its definition site; all failed somewhere downstream
wearing a different symptom. **Do NOT resolve a divergence by bulk-deleting one
copy** — an audit of the `ant-trace` pair found 48 files differing and 39
existing only in the "duplicate", so deletion would have destroyed code.

**Prevention (highest-leverage open item):** emit a diagnostic at *registration*
naming both modules when a same-named type is registered twice. That converts
this whole class from silent-and-downstream into immediate-and-obvious. Tracked
as P5 in `doc/03_plan/ui/showcase_matrix_replan_2026-07-25.md`; struct-level
precedent recorded in `.claude/memory/feedback_interp_struct_name_collision_global_registry.md`.
**Compiled database carrier** — Cached SMF library or native executable that
runs a pure-Simple database hot path. Interpreter-hosted applications should
supervise this carrier instead of interpreting database operations; this does
not mean a C SQLite SFFI wrapper.

## Slang

Simple's native local LLM runtime. Slang owns model loading, tensor-pack
conversion, local inference readiness, and streaming integration. It is
distinct from Caret's current `local_torch` provider, the external vLLM
compatibility surface, the Slang shader language, and Raku Slang modules.

## Sdoctest

A documentation test discovered and executed by the full Simple test runner.
A **Markdown sdoctest** is a closed, non-empty `simple`, `spl`, or `sdoctest`
fence in Markdown. A **comment sdoctest** is a runnable fenced example or
`sdoctest:` section in Simple source documentation comments. Text-only examples
use a `text` fence and are not executable.

## LLM Fraud Prevention (rules.sdl)

**rules.sdl** — Root-level registry (SDN syntax, `.sdl` extension) enumerating the
counts, files, lists, and lanes the repo promises to keep. Coverage may grow freely
and may never shrink without a reviewed, recorded decision. Enforced by
`scripts/check/check-rules-sdl.shs` on pre-push (quick group) and on bootstrap (full
group). Guide: `doc/07_guide/infra/llm_fraud_prevention.md`.

**Shrink gate** — A gate holding a floor rather than an exact value. `actual < min`
is a failure; `actual > min` is fine. It targets the three cheap ways an agent shows
green: delete the failing test, shorten the list the checker walks, skip the lane.
Distinct from a *ratchet baseline* (e.g. the test-tree divergence baseline), which
pins an exact offender set rather than a floor.

**Quick group / full group** — The two run tiers. `quick` is the pre-push default and
stays cheap enough not to be routed around. `full` adds the heavy scenario lanes
(QEMU boot-and-compile, FPGA RISC-V Linux, web/db accel) and is forced by
`bin/simple build bootstrap`, so the expensive lanes are proven when a compiler is
deployed rather than left permanently unrun.

**Tombstone (gate removal)** — The `# removed: <id> <reason> <doc/...>` line that must
accompany deleting a gate from `rules.sdl`. `check-rules-sdl-integrity.shs` treats an
untombstoned removal as a failure, and counts a tombstoned one against the allowed
floor. Reduction is permitted; silent reduction is not.

**SKIPPED verdict** — Exit 0 with `SKIPPED — <LANE> NOT VERIFIED`, used when a lane's
hardware is absent (the FPGA board) or the lane is `status: planned`. It does not block
unrelated work and it makes **no claim** — a skipped lane is never counted as a passing
one, and the group summary surfaces the count. Contrast `ERROR — nothing was checked`
(exit 2), which is what a gate run that evaluated zero gates reports, because failing
open by checking nothing is this repo's most common guard defect.

**Jailed render session** — `os.hosted.hosted_browser_render_session`, the single home
for the broker + software-raster handshake used to obtain a render from the sandboxed
browser worker: `open(executable, generation, w, h, timeout)` -> `render_frame(kind,
payload)` -> `close()`. It is a **session**, not a one-shot `html -> pixels` call,
because the animation evidence path holds one worker across `init` -> `begin_advance`
-> poll -> a second rasterize. Anyone needing a jailed render opens a session; nobody
re-derives the sequence. It was written out three times before this module existed.

**Re-derived sequence (anti-pattern)** — Writing out a multi-step handshake against a
subsystem (broker/raster, spawn/present, submit/complete) at a new call site instead of
calling the shared helper. It compiles, passes review, and then drifts: a protocol change
has to find every copy. Two instances were found in this tree and BOTH are now fixed (2026-08-16): the
browser jailed-render sequence, collapsed into [[Jailed render session]]; and the
triplicated `_completion`/`_rejected` helpers in
`src/os/compositor/host_services/{cocoa,win32,sdl2}_display_adapter.spl`, collapsed into
`display_adapter_common.spl`. A fourth display backend is now added by calling that
helper, not by copying the third adapter.
Before adding a call site, search for an existing driver of the same subsystem with
`/usr/bin/grep` — and see **Absence claim** for why the plain wrapper will not do.

**Absence claim** — An assertion that some function, type, or capability does not exist.
In this repo it requires `/usr/bin/grep -rn`, never the default `grep`, which is a
wrapped ugrep honouring `.gitignore` and silently returns fewer hits. A zero-hit result
from the wrapper reads exactly like proof of absence and has produced a false blocker
that sat in code comments, a plan doc, a bug record and the feature wiki for two
sessions (the browser Draw IR rasterizer, which had 20 call sites the whole time). A
blocker recorded in a doc is a claim to re-verify, not a fact to build around.

**Host interface (hosted apps)** — The boundary that lets `src/os/apps/**` stay
platform-agnostic: SOSIX `service_contract` + `CompositorBackend` + `DedicatedHost`,
with per-OS backends chosen at one dispatch site (`select_hosted_backend`). The
invariant is that SimpleOS and other OSes differ **only** inside that layer. Verified
2026-08-16: `src/os/apps/` contains zero platform conditionals. The one asymmetry that
remains is deliberate: `src/os/hosted/hosted_win32_mdi_probe.spl` re-declares the Win32
externs and bypasses `CompositorBackend` on purpose, because it is a raw-Win32
diagnostic harness driven by `scripts/check/check-windows-native-mdi-evidence.{shs,ps1}`
and needs a message pump, window lifecycle and pixel readback that `CompositorBackend`
does not expose. It is not duplication debt; do not "fix" it by routing it through the
backend, which would destroy what it measures.

## XRay (shared wrapper, backends, spy, profile)

Simple's dynamic function-entry/exit tracing. **Wrapper interface**
`XrayBackendV1` (`src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`) is one
pure-Simple interface built by composition: the control-plane leaf
`XrayLlvmLeafV1` (install / enable site / disable site / close) plus the edge
source `XrayEdgeSourceV1` (drain edges / site names). **Backends:** Linux =
compiler-rt or native sled leaf, whose handler writes the channel directly;
Windows = `XrayWinFlagLeafV1`, which uses flag-guard slots and an in-DLL ring
drained into the channel. **Spy** is log mode: `XraySpyV1.log_lines()` prints
one `enter|exit <name>` line per edge. **Profile** is `XraySpyV1.profile()`,
which folds the same drained events with `trace_profile_fold_v1`. Both share
one implementation and run unchanged on either OS; the spy's adapter takes the
backend leaf's sled kind (`Llvm` or native `Simple`).

## Node attribute

A named, typed field of a tree node (AST `extra`, `s_val`, `op`) whose storage
is chosen apart from the node record and read through `AttributeStoreV1<T>`.
Default off (`direct`). Switches: `SIMPLE_NODE_ATTR`, `SIMPLE_NODE_ATTR_SDN`,
`SIMPLE_NODE_ATTR_COUNT`. Spec: `doc/07_guide/language/attributes/node_attribute_layouts.md`.

## Node attribute backing layout

How a node attribute value is stored. The token is resolved once at construction:
- **embedded** (`direct`): on the main node.
- **column**: a side array indexed by node id.
- **array index** (`array_index`): the node holds a slot index into a compact side array.
- **hashmap** (`sparse_hash`): a keyed side table.
- **array-index pointer** (`array_ptr`) and **hash pointer** (`hash_ptr`): the node
  holds a pointer to an array slot or a hash entry. Both fail fast: there is no safe
  reference that survives growth or rehash.

## AoS / SoA (node attribute data layout)

The `AttrLayoutV1` layout of a multi-field side array (`AttrGroupStoreV1`):
- **AoS** (array of structs): one interleaved array.
- **SoA** (struct of arrays): one array per field. This is the default.

Applies to `column` and `array_index` only. Selected by `layout=aos|soa` in `SIMPLE_NODE_ATTR`.
**Aspect containers** (`src/lib/nogc_sync_mut/trace/xray_container_v1.spl`):
- **Profile container**: collects raw edges and folds them into per-function
  calls and inclusive/exclusive ns.
- **Logging container**: writes paired `enter|exit <name>` lines. An exit
  that does not close the innermost logged entry is counted in
  `unpaired_exits` and is not logged.
- **Static mode**: the instrumentation is compiled in and calls
  `hook_enter`/`hook_exit`; no sled is patched.
- **Dynamic mode** (XRay-based): `apply()` enables the spy (the leaf patches
  the sleds or flag guards) when a container goes active, and unpatches on Off.
  `pump()` delivers the drained events.
- **Container switch**: `XrayContainerSwitchV1.switch_to` / `apply` enables a
  container, disables (Off), or swaps containers at run time. Off records
  nothing: in static mode a hook returns at its first compare, and in dynamic
  mode no sled is patched.

## Three-Tier Hybrid Node Storage (Embedded + Arena CSR + Host Hash Index)

The hybrid storage architecture used across Simple's browser DOM and layout trees (`BeDomNode`, `HNode`, and `DomArena`) to avoid allocating a per-node hash map while keeping attribute access and GPU offload $O(1)$ or bounded-linear:

- **Tier 1 (Embedded Inline Hot Slots & Presence/Bloom Bitmasks)** — Fixed `u32` bitmasks (`attr_mask`, `css_declared_mask`) and promoted inline fields (`id_attr`, `class_attr`, `style_attr`, `src_attr`, `role_attr`, `type_attr`) stored directly on nodes or SoA columns. Provides zero-indirection $O(1)$ reads for common attributes/styles and single-instruction bitwise `&` rejection; `#text` and `#document` nodes carry zero attribute containers (`attr_mask == 0`).
- **Tier 2 (Array-Indexed LCRS Tree & CSR Attribute Arena)** — 0-based `u32` array indices (`parents`, `first_children`, `next_siblings`, sentinel `DOM_NO_ID = 0xffffffffu32`) paired with Compressed Sparse Row `(attr_starts: [u32], attr_counts: [u32])` spans indexing into `DomAttributeArena` (`name_ids: [u32]`, `value_ids: [u32]`, `ns_ids: [u32]` interned via `DomStringTable`), or bounded parallel inline arrays (`attr_keys: [text]`, `attr_vals: [text]` up to `DOM_INLINE_ATTR_CAP = 8` cold attributes on CPU `BeDomNode`). This flat Pod/SoA layout is the canonical CUDA/Vulkan GPU-offload node representation alongside `DrawIrV3Command` (52-byte stride), `CudaLayoutExecutionPort` (`WEB_CUDA_LAYOUT_INPUT_WORDS = 13`, 52-byte `u32` PTX records over `.param .u64 input, .param .u64 tracks, .param .u64 output, .param .u32 count`), and `GpuWebBackendStrideProfile` (64-byte node stride / 256-byte Vulkan alignment).
- **Tier 3 (Host-Only HashMap (`Dict`) Sidecar Index)** — Used strictly on CPU host for document-wide $O(1)$ `id -> node_idx` lookup (`DomIdentityIndex`, `DomHostIdSidecar`), temporary string interning during `DomBuilder` construction (dropped at `dom_builder_finish` / `.finish()`), and rare cold-overflow attributes (`> 8` uncommon attributes on CPU `BeDomNode`). `HashMap`/`Dict` is excluded from GPU-offloaded structs (`DomArena`, `DomAttributeArena`, `DrawIrV3Command`, `CudaLayoutExecutionPort`) because hash maps depend on host heap pointers, dynamic bucket rehashing, and pointer-chasing bucket chains that break flat Pod DMA layout and cause warp divergence across CUDA/Vulkan threads.

## Tree Node Attribute Selection (Bitmask-Filtered CSS / QueryIR Attribute Matching)

Structural predicate selection over DOM and layout tree nodes by attribute presence and CSS Selectors Level 4 / `QueryIR` (`QueryDialect.Dom`, `QueryDialect.CssSelector`) attribute match operators (`[attr]`, `=`, `~=`, `|=`, `^=`, `$=`, `*=`, plus case-sensitivity modifiers `i` and `s`). Evaluated in three stages to avoid per-node hash lookups and repeated raw HTML attribute re-tokenization:

1. **Stage 1 (Presence & Bloom Bitmask Filter)** — A `u32` bitmask combining hot-attribute presence bits (lower 16 bits, e.g., `id`, `class`, `style`, `hidden`, `disabled`, `checked`, `selected`, `open`, `role`, `type`, `name`, `href`, `src`, `aria-*`, `data-*`, plus an overflow bit) and a 16-bit attribute-name Bloom filter (upper 16 bits) rejects non-matching nodes in a single bitwise `&` (`(node.attr_mask & bloom_or_presence) == 0`). On GPU (`DomAttrBitmaskColumn`), a flat `[u32]` column pre-filters `DomArena` nodes before span iteration.
2. **Stage 2 (Embedded Hot-Slot Fast Path)** — Common attributes (`id`, `class`, `style`, `src`, `role`, `type`) resolve directly from Tier 1 inline fields in $O(1)$ without scanning attribute arrays or raw HTML text.
3. **Stage 3 (Bounded CSR Span or Compact Array/Overflow Scan)** — Only nodes passing Stage 1 and not satisfied by Stage 2 fall through to scan a bounded CSR slice (`(attr_start, attr_count)` in `DomAttributeArena` using `u32` `StringId` equality on GPU via `dom_arena_select_attr`), or Tier 2 `attr_keys`/`attr_vals` + optional Tier 3 `Dict` overflow on CPU `BeDomNode` / raw attribute slices on `HNode`.

## Caret Suite (caret_suite / cs)

Simple's unified multi-agent terminal and GUI workbench executable, built from `src/app/llm_caret/cs_main.spl` and shipped as both **`caret_suite`** (`caret_suite.exe` on Windows; wrappers `bin/caret_suite`, `bin/caret_suite.cmd`) and its short CLI executable **`cs`** (`cs.exe` on Windows; wrappers `bin/cs`, `bin/cs.cmd`).

- **Compiled into one executable:**
  - Multi-agent session supervisor and interactive dashboard (`src/app/llm_caret/cs_dashboard.spl`) managing external coding agent CLIs (`claude`, `codex`, `kimi`, `agy`, `gemini`, `opencode`) and internal `caret:<provider>[/model]` agents.
  - Embedded `smux` PTY/ConPTY terminal multiplexer panes (`src/app/llm_caret/pane_backend.spl`, `src/os/apps/smux/`).
  - Dual UI surfaces: cell-exact TUI (`split`, `[MAXIMIZED]`, `[MINIMIZED]` pane modes; `Ctrl+G` leader shortcuts) and `IdeA2uiHost` / `Engine2D` GUI (`--gui`, `--a2ui`, clickable roster cards, composer, `Min`/`Max` buttons, `F1..F4`/`Tab`/`F9`/`F11`/`Esc` shortcuts).
  - Live agent telemetry and control (`src/app/llm_caret/cs_monitor_v1.spl`): monotonic screen-digest `active` vs `idle` (`idle_ms`/`idle_s`) classification, OS process-tree descendant subagent probe, `smux` terminal metadata (`TERM`, `cols x rows`, `pty_alive`), SDN/JSON/human `/monitor`, `/all` common-comment broadcast, `/send` & `/key-to` non-switching targeted input, and headless TCP control (`--control-port <port>`, `--ctl <port>`, `--monitor <port>`, `--screen <port>`).
- **Disambiguation vs `caret`:** `caret_suite` / `cs` (`src/app/llm_caret/cs_main.spl`) is the multi-agent workbench executable; `caret` (`caret` / `caret.exe`, `src/app/llm_caret/main.spl`) is the single-agent LLM Caret CLI, chat TUI, provider bridge, workspace helper, and messaging supervisor.
- **Key paths & selectors:** `src/app/llm_caret/cs_main.spl`, `src/app/llm_caret/cs_dashboard.spl`, `src/app/llm_caret/cs_monitor_v1.spl`, `src/app/llm_caret/cs_gui.spl`, `bin/caret_suite`, `bin/cs`, `doc/02_requirements/feature/cs_caret_suite.md`; installable via `spm install caret_suite` / `spm install cs` and built via `scripts/release/cross-compile-platform-tools.shs --tools caret_suite`.
