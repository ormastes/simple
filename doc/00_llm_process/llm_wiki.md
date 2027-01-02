# LLM Repository Wiki

## rt_ mapping and pointer contract

`.spl` declarations are authoritative for `rt_` bindings. A NULL-returnable C
function must be `T?` in Simple; without an error channel it fails closed with
`SIMPLE_RT_NONNULL`. Verify with `check-rt-pointer-ref-map.py`,
`check-rt-host-map.py` and the on-demand `check-rt-c-contract-compile.py` in
`scripts/check/`. Those results are mapping evidence: UNKNOWN and UNTESTED are
not passes, and macOS clang results do not certify other hosts. Baselines only
shrink. When changing a width, update every provider, Rust twin, codegen spec
and LLVM declaration. Read the
[design](../05_design/compiler/rt_mapping_pointer_contract_design.md) and
[plan](../03_plan/compiler/rt_mapping_pointer_contract_plan.md) first.

## Simple linker: external mold/LLD and internal Simple engine

The self-hosted Simple compiler can use external mold or LLVM LLD; that does
not make the linker itself pure Simple. The mold-like MDSOC++ Simple linker
is a separate internal engine, selected through supported internal routes.
Keep the admitted external/platform route until internal correctness,
compiler/application execution, resource and host evidence justify a reviewed
target-specific cutover. ELF success does not certify Windows PE or macOS
Mach-O. Record the actual engine; external fallback is not internal proof.

Read [linker selection and cutover](../07_guide/compiler/linker_selection.md)
before choosing defaults or claiming completion. Managed native admission
currently requires its admitted external hosted linker. The overall
`mold_is_pure_simple_linker_complete()` receipt gate does not automatically
change defaults or replace real execution evidence.

## Phase compiler Hello sanity

Use the [Hello sanity matrix](../07_guide/app/llm/bootstrap_parallel_handoff.md#hello-sanity-16-native-execution-cases-and-phase-interpreter-checks)
with the exact Phase 1, 2, or 3 compiler. The native target is 16 separately
evidenced cells: four forms (source, two objects, static library, shared
library) × LLVM/Cranelift × direct/BuildRunner. Keep each cell's status and
receipt; `UNRUN` and `UNSUPPORTED` are not passes. Current driver coverage is
four direct cases per selected backend invocation, plus optional one-source
BuildRunner execution with a complete qualified provider. The remaining three
BuildRunner forms stay `UNRUN`; pending required cells prevent overall `PASS`.
All eight P2 direct macOS attempts on 2026-10-29 hit RSS bounds; the BuildRunner
cells remain unrun. Adapter transport tests do not qualify the phase compiler.
Interpreter qualification is additional and phase-specific: Phase 1 requires
the phase 1 seed in interpreter mode; Phase 2 records the configured skip;
Phase 3 requires a full CLI qualified to its exact phase 3 producer, source, and
runtime. Do not promote partial diagnostics to phase completion or bootstrap
admission.

## Unified Phase 3 / Phase 4 Cross-Platform Build & Protected Bootstrap

- **Shared cross-platform script:** `scripts/bootstrap/build-phase3-phase4.sh`
  owns Phase 3 and Phase 4 builds across **Linux, macOS, FreeBSD, Windows
  (Git-Bash/MSYS2), and SimpleOS**. Running interactively without `--phase=...`
  (or with `--menu`) opens the **interactive Phased Build Menu**; non-interactive
  invocations use `--phase=p3a|p3|p4|all`. Windows `scripts/bootstrap/build-phase3-phase4.bat`
  delegates to the same `.sh` script with 2 configs: **`mingw` DEFAULT**
  (`--win-config=mingw`, `llvm-mingw` clang + `ld.lld`) and **`msvc` optional**
  (`--win-config=msvc`, `clang-cl`). Legacy standalone Phase 3/4 scripts
  (`p3-selfbuild-stage3.shs`, `p3-manual-link-stage3.shs`, `p3-smoke-stage3.shs`,
  `p3-targeted-stage2-build.shs`, `p3-entry-groups.shs`, etc.) are deprecated —
  direct invocation pauses with migration instructions for `build-phase3-phase4.sh`
  (including phased/shard mode) and returns without building.
- **Default Phase 1 & Phase 2 skip:** In `scripts/bootstrap/bootstrap-from-scratch.sh`,
  when a working native pure-Simple Phase 3+ host compiler already exists
  (`bin/release/<triple>/simple` or `bin/simple` without the Rust-seed banner),
  **default bootstrap skips Phase 1 (Cargo Rust seed) and Phase 2 (`seed -> stage2`)**
  and delegates directly to `scripts/bootstrap/build-phase3-phase4.sh` (`P3 -> P4`).
  Pass `--from-seed` / `--cold-bootstrap` (or `--full-bootstrap` in CI) ONLY when
  intentionally rebuilding Phase 1 & Phase 2 from the Rust seed; pass `--skip-seed`
  to require an existing Phase 3+ compiler without seed fallback.
- **Compile mode & `(platform, cpu)` link policy:** `--compile-mode=file`
  (`src -> obj`, `SIMPLE_FILE_WORKERS=1`) is **DEFAULT and mandatory** everywhere
  (pure-Simple AND Rust seed via `seed_phased_route_debug_gate`). Phased HIR/MIR/OBJ
  (`--build-mode=phased`, `--compile-mode=shard`, `SIMPLE_HIR_SHARDING=1`,
  `SIMPLE_MIR_SHARDING=1`, `SIMPLE_MIR_SHARD_COUNT`, or unguarded `SIMPLE_FILE_WORKERS=0`)
  is **forbidden unless explicitly approved by the user** with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. `scripts/bootstrap/stage3-native-host-link-policy.{sdn,shs}`
  enforces mandatory **`native_host_match`** (`target (platform, cpu) == host (os, arch)`),
  minimizing `simple` to link **only** thin entry + `(platform, cpu)` static
  primitive archive (`libsimple-primitive-<platform>-<cpu>.a`) + dead-stripped
  primitive C core statically, while linking
  `lib/libsimple-{std,compiler-common,compiler,app}.dylib` (`.so`) dynamically.
  **Phase 3 builds ONLY native host targets** — non-native backends (other CPUs,
  VHDL, GPU/CUDA/Vulkan, Wasm) are NOT built during Phase 3, **but if a `.dylib`
  already exists on disk, `simple` can load and use it** (`--backend-plugin <existing.dylib>`).
- **Phase 4 dual-mode build:** Phase 4 builds **both** the optimized production
  binary (`simple`: `--profile=prod --release --strip`) AND the XRay-instrumented
  debug binary (`simple-debug`: `--profile=dev --debug --no-strip --xray`), plus
  Stage 5 essentials (`simple_test_runner`, `simple_build_runner`,
  `simple_mcp_server`, `simple_lsp_mcp_server`).
- **Protected script guard & zero-compile `--path-check`:** Every core bootstrap
  script carries a top-of-file
  `PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER`
  banner. Run `sh scripts/check/fast-verify-bootstrap-scripts.shs` for a sub-second
  check of sealed `.sdn` SHA-256 digests, protected banners, syntax, and
  `check-bootstrap-path-matrix-all.shs` across Unix/Windows/SimpleOS using extensible
  `PATH_ACTION|...|status=ALIVE` superset records without running compilation.
- **Primary guides:** [shared Phase 3/4 build](../07_guide/tooling/phase3_phase4_shared_build.md)
  and [bootstrap options](../07_guide/tooling/bootstrap_options.md).

### 2026-11-29 Owner Target Architecture (Landed Baseline & Rollout Tiers)

- **Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` forwarding wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI user-permission guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib`. **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.
  1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):** Canonical POSIX `#!/bin/sh` script across **Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`)**; `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
  2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):** `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins` backends). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
  3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):** Runs **static-linked (`--p4-link-mode=one-binary` default)** `cli-debug-xray` (`simple-debug`, `backends_host_only`) -> **needed debug backend dynlibs** (`--needed-backends=auto` default, excluding already-static `llvm_lib`/`native` and non-providers) `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
  4. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):** Runs **static-linked (`one-binary`)** `cli-release` (`simple`) -> **needed release backend dynlibs** `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
  5. **Shipped macOS & Priority Tiers:** Shipped macOS (`DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl` admission, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl` shared `.dylib` `--xray` linking, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`). **Tier 1 (next new bootstrap):** Linux `x86_64`/`aarch64` `gnu` `dynlib` + DSO spy; Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands. **Tier 2 (deferred):** Linux `musl`, Windows `aarch64` `msvc`, BSD, `linux-riscv64` in plain debug.
- **Cross-references & SSpec gates:** Detail design `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10); master plan `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21); system test plan `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`; system specs `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`.

## Bootstrap failure collection

### Release compiler selection and platform qualification

For release work, use the highest known-success actual phase binary for the
target platform, with the newest qualifying producer as the tie-breaker within
that phase. Bind success to the actual binary digest, source revision/digest,
toolchain/runtime identity, and a receipt proving Hello compilation and
execution output/exit status. A phase directory, `PHASE` marker, or banner is
not proof. Skip already-proven lower phases; when a qualifying Phase 3 binary
exists, use that exact P3 to build P3, then build the Phase 4 full CLI and run
its required tests. Keep the producer immutable and use private outputs/cache
with default cache behavior, LLVM/LLD and 24 build jobs for P3 -> P3 and Phase
4 native builds; preserve worker limits in receipt-bound stage resumes. If a
candidate is missing or incompatible, record the failure and make only an
explicit, bounded fallback to a compatible known-success candidate; do not
silently rebuild lower phases or use the Rust seed.

Prerelease/beta qualification may cover a partial platform matrix only when at
least one platform binary is genuinely qualified and missing/failed platforms
are explicit. Zero qualified artifacts or a security/integrity failure cannot
PASS. Stable releases keep the full required gates. See the
[release producer-selection policy](../07_guide/infra/toolchain/phase_ladder_ci.md#release-producer-selection)
and [qualification guide](../07_guide/infra/release_full_bootstrap.md); these
docs do not assert current phase admission or define tag-trigger behavior.

For one-thread crash diagnosis, host CUDA policy, RAM cache-parent staging and
owned-process finality, use [native staging and terminal evidence](../07_guide/tooling/bootstrap_native_staging.md).
A compile last-line/exit/object-size observation is not an SSpec verdict. Preserve
actual test counts, stopped bug records, campaign Phase 3 priority and the full
CLI command-owner gate; authored fixtures remain unexecuted until observed.

For cache-preserving failed-file retries, independent MIR/object collection,
tagged workarounds and complete-object manual linking, use
[cached object continuation](../07_guide/tooling/bootstrap_failure_collection.md#cached-object-continuation-and-early-linking).
Successful compile observation reads only the final log line, result code and
object size. Host access in product code uses SoSix aliases/facades; see the
[POSIX/host interface index](../07_guide/app/llm/simpleos_posix_host_interface_index.md).
These are workflow requirements, not evidence that a build or platform passed.

Full bootstrap has parallel branches after each usable compiler: Phase 1 whole
tests precede Phase 2 construction; Phase 2 sanity opens its six subsystem
test binaries, Phase 3 build and early Phase 4 from Phase 2. Phase 3 sanity
opens whole tools/library tests and Phase 4 from Phase 3. Run whole tests on
both Phase 4 cohorts and preserve their distinct producer identities. See the
[execution graph](../07_guide/tooling/bootstrap_failure_collection.md#full-bootstrap-execution-graph).
This specifies the required workflow, not a claim of completed script wiring
or passing builds. After three unresolved repair cycles, update the bug
database and use a scoped linked workaround where valid; continue independent
cached work and revisit the original bug on the later rebuild.

Current RC1 scope: one fully successful host is sufficient, with Windows as
the qualifying host. Complete Windows bootstrap, required tests and local
deployment before remote synchronization and release publication. Linux,
macOS and BSD remain explicitly unverified until RC2. See the
[RC1 completion scope](../07_guide/tooling/bootstrap_failure_collection.md#windows-rc1-completion-scope).

Bootstrap failure collection means finishing all independently runnable modules,
builds and tests after errors, then assigning independent root causes to parallel
repair agents. The exact compiler must compile Hello World and execute its output
successfully before the next provisional phase; full verification may continue
alongside it. User-authorized time/memory/policy exceptions use separate monitored
DIAGNOSTIC attempts, retain failed receipts, and never manufacture admission or
test PASS. Restore normal gates before promotion. Follow the
[shared collection policy](../07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

Maintained project routes: [shared Phase 3/4 build](../07_guide/tooling/phase3_phase4_shared_build.md),
[bootstrap options](../07_guide/tooling/bootstrap_options.md),
[build collection](../07_guide/tooling/bootstrap_failure_collection.md),
[parallel handoff](../07_guide/app/llm/bootstrap_parallel_handoff.md), and
[LLVM debugging](../07_guide/app/llm/llm_bootstrap_llvm_debugging.md).
Agent entrypoints: [debug](../../.agents/skills/debug/SKILL.md),
[long-build](../../.agents/skills/long-build/SKILL.md), and
[bootstrap](../../.agents/skills/bootstrap/SKILL.md). Reusable SPipe procedures
belong to the resolved common package's `skills/` and `wiki/` indexes; machine
build status and private receipts remain in the project/runtime owner.

## SPipe home routing

Reusable core lives at `{home}/.spipe` (`SPIPE_HOME`); private/local knowledge lives
at `{home}/spipe` (`SPIPE_WORKSPACE`). `{home}/spipe/common` links to core and project
`.spipe/common` routes through it. Keep private wiki, credentials, mounts, and
runtime state out of core. Preserve existing reversed layouts and pinned legacy
submodules until explicit migration; never overwrite an occupied route.
See `doc/07_guide/app/llm/spipe_local_knowledge_setup.md` for setup and ownership.

Short, canonical term resolution for coding agents. Read this index when a user
names a repository capability whose implementation owner is ambiguous.

## Configured variants and aggregate repairs

Read [configured variants and aggregate validation](../07_guide/compiler/configured_variants_and_aggregate_validation.md)
before changing library-owner selection or array/tuple behavior. Stable
interfaces retain configured implementation selection and importer-family
semantics; fallback order is not authority to overwrite them. Rust/Pure-Simple
parity remains active work. A newer source repair does not upgrade an older
producer's evidence. Require actual engine/provider/cache bindings and test
values/counts. The authored robust-array/tuple plan remains unidentified;
existing research options are not its approved scope.

## Bug-linked workarounds

Required for every temporary build/test workaround: a source `@workaround`
tag with canonical bug ID, an authoritative bug DB record, and the actual
workaround commit SHA/link. Record intended-code recovery reference, original
failure, producer/source, reproducing/prevention tests and background fix owner.
Create the bug record first when unknown. If the qualified DB tool is unavailable,
record a dated bug report and explicitly leave DB reconciliation pending. Keep
the bug open until an applied underlying fix is verified; link its commit and
the narrow workaround-removal commit. Fetching a fix alone is insufficient.


The accepted workflow is
[bug-linked workarounds](../07_guide/tooling/bug_linked_workarounds.md);
implementation remains pending runtime qualification. Temporary source blocks
carry an immediately preceding `# @workaround bug=<canonical-id>` comment
(`//` also supported), optionally `recover=<7..64hex>` and `reason=<text>`.
The bug database owns status; `.simple/workarounds.sdn` is a derived link index.
Ordinary `simple check-dbs bugs [--bug=<canonical-id>]` reads that index only.
Use explicit `simple check-dbs --fullscan bugs` for tracked-source reconciliation
when coverage is missing or HEAD changes. The parent build alone updates
changed/untracked plus previously linked paths in one transaction; workers
never write the index. Failed validation retains the previous valid snapshot
without claiming a successful refresh.

Fix the owning bug, inspect all related links, compare optional recovery
references, then narrowly restore intended blocks and run the smallest valid
build. A recovery hash never authorizes checkout/reset. Preserve cache producer,
entry, dependency, ABI, and option identities; defer the one final clean gate
to the required boundary. For Windows/Linux bootstrap repairs, run dependent
Phase 3/4 diagnostics once the exact compiler passes the Hello compile/run
gate, concurrently with qualification using isolated outputs/caches. Retain exact producer evidence;
admission and lineage still gate qualification and promotion. Do not turn this
process note into a test, docgen, bootstrap, or release PASS.

## SPipe perf optimization rule

Seek lower elapsed time and lower memory together. On matched baseline and
candidate cohorts, record p50/p95 time and peak/steady RSS. If only one metric
improves, the normalized sum
`candidate_p95 / baseline_p95 + candidate_peak_RSS / baseline_peak_RSS`
must be below `2` beyond measurement noise, and each metric must still pass
its own hard budget. Report both ratios and the sum. Missing/unmatched evidence
cannot establish overall improvement. See
`doc/07_guide/compiler/performance_diagnostics.md` and
`.codex/skills/optimize/SKILL.md`. SPipe's pure
`perf_joint_compare_v1` helper checks the normalized sum and independent
budgets from matched paired samples; release cohort floors still apply.

## Kernel plugin = core extension (same concept)

- **Synonymy (project-owner terminology, recorded 2026-09-24):** "kernel
  plugin" and "core extension" are the same architectural concept in this repo
  and are used interchangeably — a minimal core/kernel plus loadable
  plugin/extension modules. "Kernel" ≈ "core", "plugin" ≈ "extension".
- **Kernel lane:** the kernel-plugin fabric — ABI v1 header
  `include/simple_kernel_plugin_v1.h` (`SIMPLE_KPF_ABI_V1`, entry
  `simple_kpf_plugin_entry_v1`), `sdk/kernel_plugin/`, schema generators
  `src/tool/kernel_plugin_schema/`, plans under `doc/03_plan/kernel_plugin/`.
  Migration is gated by the "Kernel-Plugin Migration Gates" CI jobs.
- **Rendering/UI lane:** the same core+extension split is expressed as
  composition kernel + selected providers + feature packs — see the
  `ui_slim_kernel_plugin` feature expert
  (`doc/00_llm_process/feature_expert/ui_slim_kernel_plugin/skill.md`). When a
  rendering/UI doc says "core extension" it means this kernel-plugin concept.
- **Exception — literal name collision:** inside `src/app/vscode_extension/`
  only, the string "core extension" refers to Microsoft's VS Code extension
  `ms-vscode.wasm-wasi-core` (`src/app/vscode_extension/src/wasm/wasmLspBridge.ts`)
  — an unrelated external dependency.
- **Agent lookup rule:** searching only "core extension" misses 266+ "kernel
  plugin" doc occurrences across 67 files; always search both spellings, and
  reserve the literal reading for `src/app/vscode_extension/`.

## Rendering showcases (canonical subtree)

- **Owner/lane:** `examples/06_io/ui/rendering/` — ten canonical entries:
  `rendering_{tui,gui,wm}_{core,full}.spl` (brief/core vs full/extended tiers)
  and `rendering_{2d,web}_{core,extended}.spl`, plus the cross-lane
  `rendering_items.ui.sdn` (all-rendering-item list), `rendering_switch.spl`
  (UI-base switch TUI|GUI|web), `doc.md` (run table), `rendering_fixture.png`.
  Shared cores: `examples/ui/rendering_{2d,web}_{core,extended}/`; TUI host:
  `src/app/ui_showcase/hosts/host_tui.spl`.
- **Architecture:** host-agnostic core + `common.ui.screen_host.ScreenHost`
  trait seam for interactive showcases; `.ui.sdn` data for the shared item
  list (served by TUI/GUI loaders and the web-server GUI). Grammar verdict:
  parameterized imports do NOT exist (`parse_use_decl` has no argument
  production) — trait hosts + sdn + env config are the sanctioned sharing
  mechanisms (research: `doc/01_research/local/rendering_showcases.md` §2).
- **Backend config:** `SIMPLE_2D_BACKEND=cpu|cpu_simd|vulkan|metal`, default
  **vulkan** on lanes that construct an Engine2D backend (2d core/extended,
  web core/extended) — exact admission: an unavailable backend is
  `showcase status=blocked`, never a silent fallback. On gui/wm the knob is
  advisory: headless captures rasterize on CPU / compositor pixel buffer by
  design.
- **Web-server GUI:** `rendering_webserver.spl` serves the item list via the
  pure-Simple server (`std.nogc_sync_mut.http_server`, bounded serve,
  self-exits after one GET) — the working REQ-001 path (verified over a real
  socket). `bin/simple ui web <sdn> --port 8080` remains the CLI form but is
  BLOCKED by `doc/08_tracking/bug/ui_web_seed_exits_before_bind_2026-09-24.md`;
  `rendering_switch.spl` `web` branch spawns the entry directly (POSIX `env`
  spawn) with a real GET probe.
- **Verification:** spec `test/03_system/ui_showcase/rendering_showcases_spec.spl`
  (structural, 8 steps); runtime gates `scripts/check/check-rendering-showcase-closure.shs`
  (NFR-001) and `check-rendering-showcase-captures.shs` (NFR-002). Honest-fail
  lines: `showcase status=blocked <reason>` / `showcase status=pass <path>`;
  13 of 43 WidgetKinds carry `(no tui)` markers — never render them silently.
- **Agent lookup rule:** for "showcase" requests, use the canonical subtree
  above, not the legacy flat demos (`widget_showcase*_gui.spl` era); tier
  split is file-based (extended imports core), never a `SHOWCASE_TIER` env.

## App store registration and publishing

Use the [app-store-publish skill](../../.claude/skills/app-store-publish.md) for
developer accounts, signing, test tracks and store releases (Google, Apple,
Microsoft and others). SPipe owns the procedure and the dated store facts;
account names and team IDs never go into either repository.

## SPipe surfaces (which "spipe" do you mean?)

- **SPipe project MCP** (release/spec-evidence workflow): the submodule
  `.spipe/spipe` @ ceb214d is the REAL tree (stage-1 Simple migration:
  `src/spipe_cli/main.spl`, `src/spipe_mcp/main.spl`). The `.mcp.json`
  "spipe" entry serves the **stale vendored copy**
  `examples/05_stdlib/spipe/mcp/server.js` (node, zero-dep; 15 tools:
  info/experts/read_doc/fine-tune guides/release plans/folder-reverse-references).
  Fix bugs in the SUBMODULE (pushed to the Spipe repo), never in the vendored
  copy. `spipe doctor .` expects 7 host links under `.spipe/` (spipe_project,
  doc, domain_expert, template, spipe_docs, project_expert/spipe,
  tool_expert/spipe_submodule); `doc/00_llm_process/{spipe,tool_expert,...}`
  are symlinks into the submodule.
- **Host `spipe_mcp` parser MCP** (different thing!): `src/app/spipe_mcp`,
  wrapper `bin/spipe_mcp_server`, API `std.nogc_sync_mut.spipe.tree_context`
  — tree-context parsing/storage of CLI output. Guide:
  `doc/07_guide/infra/spipe_mcp.md`. Not the release workflow.
- **SPipe knowledge compiler:** see the next section.
- **CLI:** node-based (`node examples/05_stdlib/spipe/cli/spipe.js`, ~40
  commands). There is NO `bin/simple spipe` subcommand.
- **Token/context reduction:** does NOT exist in SPipe (verified 2026-09-24;
  every "token" hit is auth/parser/pagination). The owner is
  `plugins/llm_caret_messaging` (`chat_get_context`, `context_bundle_id`).
  Closest SPipe mechanisms: bounded `spipe_read_doc`, pre-digested
  `spipe_experts`, FTS search index, 6000-token manifest cap.
- **Known issues (2026-09-24):** tool errors return `id: null` (clients see
  hangs; fix in flight); `folder_reverse_references` leaks raw ENOENT;
  setup-links script must run from `.spipe/spipe/scripts/` — running the
  vendored copy links `doc/llm_process/*` instead of the config-declared
  `doc/00_llm_process`.
- **Agent lookup rule:** "spipe mcp" bug/fix → submodule `.spipe/spipe`;
  "spipe parser/tree context" → host `src/app/spipe_mcp`; "spipe release
  gates" → the release validators below; "context/token bundle" →
  llm_caret_messaging.

## SPipe Knowledge Compiler

- **Admitted narrow kernels:** commit `6b7fc8b83f6` provides pure-library
  `ProjectionKernelV1` deterministic immutable-inventory list/read and
  `SnapshotLexicalSearchV1` fixed-point metadata lexical discovery. The
  projection cursor is an unsigned local continuation, not an authorization or
  integrity token.
- **Deferred surfaces:** no MCP/tools, materialized view, full-text/provider
  search, persistence, incremental index, canonical refactor, or service-backed
  publish/open is released by those kernels.
- **Authority:** F1/N1 selects `AuthorityServiceV1` as sole future mutable
  owner; its durable backend and authenticated runtime are not admitted. Normal
  Node fails closed and has no filesystem/CAS/fallback authority. F2/N2 is only
  a private certified service backend.
- **Trace:** the trace-kernel candidate is frozen and unadmitted after its
  duplicate-reference validation defect; never treat it as trace evidence or
  copy it forward.
- **Pointers:** operator status is
  `doc/07_guide/app/spipe/spipe_knowledge_compiler.md`; target architecture and
  pending waves are `doc/04_architecture/infra/spipe/spipe_knowledge_compiler.md`.

## Parent-authoritative actor/process transport

- **Canonical owner rule:** the scheduler owns actor registry/admission/replies;
  `ParentCommitOwnerV1` owns canonical process-result publication.
- **Actor boundary:** `ActorRef` is `(actor_id, scheduler authority)` and fails
  closed outside the scheduler creator thread. It is not synchronized
  cross-thread ingress and does not authorize heap/graph payloads. Off-domain
  scheduler queries and reply lifecycle calls return nil/false/zero/empty or
  the explicit unavailable stats sentinel without exposing or mutating state.
- **Process boundary:** child results cross as bounded pointer-free `SPRF1` /
  `SPRS` encoded copies into a generation/replay-bound parent inbox, then one
  validated candidate batch publishes under the parent owner.
- **Modern SSpec:** `actor_channel_authority_spec.spl` uses closed
  `actor-channel-authority/v1` plus owner-guard schema
  `actor-owner-domain-rejection/v1`; `parent_commit_piped_result_spec.spl` uses
  closed `parent-commit-piped-result/v1`. Their mirrors and exact commands are
  linked from `doc/07_guide/language/parallel_apps.md`.
- **Current status:** source and authored manuals are partial evidence. The
  admitted Stage-2 compiler has no qualified self-hosted test/docgen surface,
  so execution and generated-manual maintenance remain blocked; never
  substitute the Rust seed or label authored mirrors as generated PASS.

### Agent lookup rule

When a request mentions actor channels, copied actor references, child process
results, deterministic parent commit, or no-resurrection cancellation, start
with `doc/05_design/language/concurrency/parent_commit_parallel_apps.md`, then
the two focused test plans under `doc/03_plan/sys_test/`. Preserve the explicit
same-thread/typed-payload exclusions and the Stage-4 blocker.

## Simple Orchestrator server discovery and identity

Simple, Simple Orchestrator, Caret, and container agents resolve a named server
from the same strict SDN document. Consumer overrides can select independent
servers, and the `host` and `container` scopes select the appropriate public
endpoint. On a shared server, use the same authentication and trust references
through the protected store. Keep credentials out of the server document.
[Server contexts](../07_guide/tooling/orchestration_server_contexts.md) ·
[Host identity setup](../07_guide/tooling/orchestration_host_identity.md)

For command routing and verification, start with the Orchestrator feature
skill. Check the acceptance record for the exact platform and workflow before
reporting a qualified deployment.
[Orchestrator feature skill](feature_expert/simple_orchestrator/skill.md) ·
[Release status](../03_plan/agent_tasks/simple_orchestrator_status_20261126.md)

Caret Suite's `/orchestrator remote` selects its named context and explicit
SSH server through the shared resolver. It uses the protected profile and
typed controller gateway. The live dashboard progresses one native exchange
per tick. Line mode can query `remote-progress`, and `remote-cancel` cancels
the local transport. Local session commands validate the recorded loopback
endpoint before sending their bearer. Live SSH qualification is pending.

## Modern SSpec typed evidence

- **Observation:** a canonical record produced from the exercised surface.
- **Oracle:** an independently declared closed `OracleSpec`; never expected
  text copied from the observation itself.
- **Fail closed:** parse failure, missing/ambiguous selector, all-ignore or
  bind-only vacuity, non-numeric tolerance, tolerance overflow, undeclared
  closed-mode fields, and malformed manifest digests all fail.
- **Docgen:** the sidecar loader is wired; a missing live provider or evidence
  sidecar means no retained execution provenance, not a generated evidence PASS.
- **Primary guide:** `doc/07_guide/infra/sspec_typed_evidence.md`.

## Secure Pure-Simple web and database servers

- **Canonical web owner:** `src/lib/nogc_sync_mut/http_server/` with shared
  parsing policy in `src/lib/common/net/http_core.spl`.
- **Response-framing rule:** the server writer alone emits `Content-Length`,
  `Transfer-Encoding`, and `Connection`. Application conflicts are suppressed
  case-insensitively; invalid field names and control-bearing values are
  rejected without displacing safe default security headers.
- **REQ-002 executable evidence:**
  `test/03_system/web/server/secure_pure_simple_web_server_spec.spl` contains
  visible positive, hostile edge/error, and real-loopback step flows with
  built-in matchers and absolute wire assertions.
- **Operator evidence:** use
  `doc/06_spec/03_system/web/server/secure_pure_simple_web_server_spec.md`, the
  test plan at `doc/03_plan/sys_test/secure_pure_simple_servers.md`, and the
  guide at `doc/07_guide/lib/pure_simple_servers.md` together. The executable
  spec remains under `test/`; `doc/06_spec` receives Markdown only.
- **Current status:** `TEST_BLOCKED`, not PASS, while no adjacent provenance
  receipt admits a current-source pure-Simple Stage-4 full CLI. Never use the
  Rust seed, an unreceipted binary, static inspection, or a hand-authored manual
  as runtime/docgen/maintenance evidence.
- **Expert note:**
  `doc/00_llm_process/feature_expert/secure_pure_simple_servers/skill.md`.

### Agent lookup rule

When a request mentions secure server framing, bounded HTTP response writing,
hostile response headers, production TLS fail-closed behavior, or the
Pure-Simple database listener lifecycle, start with the expert note and its
test plan. Preserve the exact `TEST_BLOCKED` boundary until the admitted CLI
runs each focused command once.

## StarFive JH7110 software reset over Tigard JTAG

- **Canonical command:** `scripts/os/starfive-jtag-sbi-reset.shs`.
- **Meaning:** load a fixed, reviewed SBI SRST cold-reboot trampoline into an
  allowlisted RAM scratch address through Tigard JTAG, select parked U74 hart 2,
  set debug resume privilege to supervisor, and execute the SBI `ecall`.
- **Why:** generic OpenOCD `reset run` controls a debug hart but did not restore
  the complete JH7110 firmware/SoC state on the tested VisionFive 2.
- **Reset-phase evidence:** a fresh JTAG session sees hart 2 back in the OpenSBI
  address window at machine privilege and Tigard channel B's driver is restored.
  Physical boot PASS additionally requires UART to show fresh BootROM/OpenSBI/
  U-Boot output; the `ecall` or OpenOCD exit status alone is not proof.
- **Topology:** declare U74 Debug Module harts 0--4 independently. Do not create
  an SMP halt group: firmware-running boot hart 1 can reject halt while hart 2
  remains usable for reset and RAM staging.
- **Safety boundary:** never accept arbitrary instructions, payload files, or
  RAM addresses. Use the reviewed fixed trampoline and scratch address; do not
  write QSPI, eMMC, environment, or other persistent storage.
- **Signal integrity:** `STARFIVE_JTAG_KHZ` may be reduced within 1..1000, but
  both TAPs must report exact `0x07110cfd` in the same session before reset or
  RAM access. Random/shifted IDs mean stop and inspect VTref, ground, TDO, and
  cable contact; they are not a software-reset result.
- **Enforced gate:** both the SBI reset helper and RAM-stage helper run the
  shared scan-only TAP preflight before `halt`, `mww`, `load_image`, register
  writes, or resume. A mismatched/extra TAP, IR-capture error, or all-ones scan
  exits BLOCKED with `jtag_mutating_commands=0`.
- **Primary guide:**
  `doc/07_guide/platform/simpleos/starfive_visionfive2_simpleos.md`.

### Agent lookup rule

When asked to software-reset or reboot a StarFive JH7110 through Tigard, use
the SBI SRST helper and capture UART concurrently. Do not substitute OpenOCD
`reset run`, a direct PC write, or hardware-reset claims. If the expected fresh
firmware sequence is absent, report physical boot as blocked even when the
separate JTAG firmware-reentry oracle passes.

## StarFive VisionFive 2 NVMe storage

- **Hardware lane:** JH7110 PCIe1/domain 1 drives the M.2 M-key socket; PCIe0 is
  the USB-controller lane.
- **Layering:** the StarFive port owns DT validation, PHY/clocks/resets/PERST,
  PLDA quirks and link state. Common PCI/NVMe owns ECAM enumeration, controller
  and namespace commands; GPT/FAT32/VFS consume a partition-bounded lease.
- **Identify first:** record PCI BDF/vendor/device/class plus NVMe model, serial,
  firmware, NSID, LBA size/count and capacity with zero storage writes.
- **Do not infer:** Tigard presence, ECAM identity, or missing U-Boot commands
  does not establish an NVMe namespace identity.
- **Provision:** require exact identity-bound authorization, write GPT/FAT32 only
  inside the selected non-boot namespace/partition, then flush, unmount,
  remount, hash-read, and run command-correlated VFS `ls /nvme`.
- **Recovery:** if OpenOCD cannot examine the selected U74 hart after a failed
  high-address access, do not loop software reset; request one physical reset or
  power-cycle.
- **Reset escalation:** try the fixed SBI SRST trampoline on parked hart 2 first.
  An `ndmreset` pulse without fresh firmware-reentry and UART evidence is
  BLOCKED, not reset success; never loop it.
- **Implemented offline path (2026-08-17):** the common driver parses NVMe
  SN/MN/FR and namespace geometry, carries non-coherent DMA handles through SQ,
  CQ, Identify, and filesystem bounce buffers, creates mirrored GPT plus FAT32
  inside a bounded partition, and proves write/flush/unmount/remount/read and
  public-VFS `/nvme` enumeration. The StarFive ELF builds, but none of this is
  physical PASS until UART evidence from the exact SSD exists.
- **Primary documents:**
  `doc/04_architecture/starfive_visionfive2_nvme_storage.md` and
  `doc/07_guide/platform/simpleos/starfive_visionfive2_simpleos.md`.

## Simple embedded DB / Simple SQLite

- **Canonical meaning:** `std.database.pure_sql.{PureDatabase}`.
- **Implementation:** `src/lib/nogc_sync_mut/database/pure_sql/`.
- **Nature:** SQLite-compatible DDL/DML/query/transaction engine implemented in
  Simple, with memory and disk-backed operation.
- **Use for:** application-owned embedded SQL persistence that must remain pure
  Simple and work without the C SQLite library.
- **Do not substitute:** `app.io.sqlite_sffi`, `std.io.sqlite_sffi`, or another
  `sqlite_*` SFFI facade; those call C SQLite.
- **Do not confuse with:** `std.database.core.SdnDatabase`, the SDN table/row
  persistence layer rather than the SQLite-compatible SQL engine.
- **Primary guide:** `doc/07_guide/lib/database/sqlite_counterparts.md`.
- **Expert note:** `doc/00_llm_process/feature_expert/database_sql/skill.md`.

### Agent lookup rule

When a request says “Simple embedded DB,” “SQLite in Simple,” or “Simple
SQLite,” search `PureDatabase` and `pure_sql` first. Only choose an SFFI SQLite
surface when the user explicitly requests the host C SQLite implementation.

### Execution rule

The caller's mode does not choose the database execution mode. In normal use,
including an interpreter-hosted CLI, MCP, test harness, or plugin, run
PureDatabase through a cached `.smf`/`.lsm` artifact or native database worker.
Direct interpretation of the database hot path is an explicit diagnostic
fallback only. A carrier *plan* or readiness probe is not proof of offloading;
verify that the caller actually crosses the worker/library boundary.

## Bootstrap multi-error recovery

- **Fail-fast:** normal CI/release mode, or one hard blocker prevents later work.
- **Inventory-to-end:** use when a bootstrap exposes many errors, fails one file
  at a time, or the request is to find as many bugs as possible.
- **Inventory rule:** freeze executable/runtime/source identities and a
  deterministic scoped manifest; continue every isolated task to success,
  failure, crash, or timeout before editing. Persist counts, logs, and resume
  state. Prefer `scripts/check/compiled-check-tree.py` with a compiled checker,
  bounded batches, and durable batch/file results; the legacy shell sweep's
  temporary rows are not resumable evidence. If compiled batching is still
  prohibitive, use coarser module/root tasks that cover the complete scope.
- **Fix rule:** normalize first real diagnostics, collapse cascades/duplicates,
  claim unique categories in the bug database, and assign one category per
  parallel agent with isolated caches and non-overlapping owner files. Fix the
  shared root cause across all affected instances, with exact and similar-case
  regression tests.
- **Evidence rule:** retry failed shards first, then one authoritative build and
  produced-CLI feature sweep. Always name compiler, mode, target, host, and
  manifest; seed/static evidence is not a self-hosted Stage-4 pass.
- **Stop rule:** at most three verify/fix cycles. Finish when the manifest ends,
  all categories are fixed or explicitly blocked/unavailable, failed shards are
  green, and the requested artifact passes sanity. Do not rerun green gates.
- **Detailed workflow:** `.codex/skills/unstable-build-fixes/SKILL.md` and
  `doc/07_guide/compiler/build.md#bootstrap-diagnostic-sweep`.

## Bootstrap debug/test observability

- Normal builds are `off`: never add deep HIR/MIR/LLVM scans or AOP traversal
  to the default path merely to improve diagnostics.
- Use `--diagnostics=test` for progress and coarse phase timing without parser
  trace. `simple check --phase-profile <path>` exposes read/parse/lint totals;
  JSON mode suppresses phase records to preserve stdout purity.
- Use `--diagnostics=debug` (bare `--diagnostics`) when detailed trace,
  successful LLVM IR, and memory snapshots are needed. Both modes imply the
  progress watcher; the environment equivalent is
  `SIMPLE_BOOTSTRAP_DIAGNOSTICS_MODE=debug|test`.
- AOP call/assignment tracing is a separate, scoped opt-in. Prefer
  `SIMPLE_AOP_DEBUG=<pattern>` and add `SIMPLE_AOP_LOG_CALLS=1` only when the
  weave is the suspected owner.
- Bind isolated sweeps with
  `--diagnostic-child-compiler=/absolute/path/to/simple`; record that child
  identity separately from the seed/driver.
- Guide: `doc/07_guide/compiler/build.md#bootstrap-debug-and-test-modes`.

## Clang/LLVM 23.1 bootstrap migration

- **Canonical requirement:** a Stage-4 LLVM bootstrap uses Clang/LLVM 23.1;
  LLVM 18/20 is diagnostic evidence only.
- **Selection contract:** platform detection must resolve one 23.1 prefix and
  export its `llvm-config`, `clang`, `llvm-as`, `opt`, `llc`, runtime library,
  and matching Rust `llvm-sys` binding.
- **Do not substitute:** setting `LLVM_VERSIONS=23` while the Rust seed remains
  on Inkwell `llvm18-0` / `llvm-sys 180`; that is an ABI-incompatible partial
  migration.
- **Host-unavailable status:** record `llvm23-toolchain-unavailable` with the
  exact install/binding resume work. Do not run or claim a legacy LLVM 18
  bootstrap as a 23.1 result.

## Spec run verdict / "did the tests pass?"

- **Canonical verdict for one spec FILE:** the `SPEC FILE VERDICT: <path>
  declared>=N executed=N passed=N failed=N dropped=N` line, emitted on stdout,
  last, by `report_spec_file_verdict`
  (`src/compiler_rust/driver/src/cli/basic.rs:144`, landed `5b57a79f8ba`).
- **Canonical verdict for a `bin/simple test` run:** `Results: N total, M
  passed, K failed` (`src/app/test_runner_new/test_runner_single.spl:225`).
- **`bin/simple run` speaks a DIFFERENT grammar:** `N examples, M failures`
  (`src/compiler_rust/driver/src/cli/test_output.rs:164`), singular `1 failure`
  at `:251`, and it is **ANSI-colour-wrapped**. `test` and `run` summaries are
  not interchangeable and neither pattern matches the other's output.
- **Do not substitute:** `tail -1` of a spec log (that is the last `describe`'s
  count, not the file's), the process exit status (fail-open: an unresolved
  `use` is only a WARN and still exits 0), or a green stdout while the real
  failure line went to stderr.
- **Do not confuse with:** exit 143 (≈60s CPU guard, SIGTERM) and exit 255 +
  `Process timed out` (600s daemon request cap). Neither is a test result. Also
  not a real regression: a `FAIL` whose example count doesn't match any
  visible `✗` assertion, or with stray CLI usage/help text (e.g.
  `Usage: simple_lint ...`) interleaved in the log — that shape is test-runner
  plumbing (session-daemon stale-result cache, or a `fn main` name collision
  between the spec's synthesized entry point and an unrelated tool's own
  `main`), not a code defect. Re-run with `--no-session-daemon` first.
- **Detailed traps:** `.claude/skills/spipe.md` §"Reading the verdict — how a
  spec run lies to you".
- **Layer note:** `doc/00_llm_process/layer_expert/test_runner/skill.md`.

### Agent lookup rule

When a request asks whether a spec, suite, or corpus passes, resolve the answer
from the verdict line named above — never from the exit code alone, never from
the last line of a log, and never from a summary grammar belonging to the other
command. Strip ANSI before anchoring any pattern. Compare `executed` counts
across runs, not only `failed`: a module-load failure drops whole `describe`
blocks at exit 0.

### Vacuity rule

A bare `assert` is inert (`assert 1 == 2` has reported `7 passed`). `check()`
is a real assertion (`.../cli/test_runner/execution.rs:989`), so an
`expect(`-only vacuity scan both misses `check()` specs and mis-scores
`check(true)`. A failing `expect` does not abort the example body and only the
last failure per example prints, so the count of printed failures is a lower
bound on defects, never the defect count.

### Engine-divergence rule: a green interpreter run does not clear the JIT

`bin/simple test` hard-defaults to the tree-walk interpreter and has no JIT
variant, so the whole spec suite is structurally blind to a real, recurring
bug class: an unregistered or mis-dispatched `extern fn` — or an unbox/marshal
fallback with a silent default — returns a wrong-but-plausible value (empty
digest, `0`, `nil`) under **the JIT only**, with no error and exit 0. Confirmed
independently three times in one session (`rt_tls13_sha256` returning an
empty digest and manufacturing a false "JIT is 4x faster" claim since
`"" == ""`; `rt_simd_*_i32x8` misaligned-pointer UB; unbacked `rt_ssh_*`
externs reading as `connected=false`). A digest/hash/checksum comparison that
"passes" via `bin/simple test` alone has not exercised the engine ordinary
`bin/simple run` uses — re-verify with `SIMPLE_EXECUTION_MODE=jit` (or plain
`bin/simple run`) before trusting a cross-engine equality claim.

### SFFI direct-runtime-hook rule

Use `scripts/audit/sffi-unsafe-backlog.shs` to warn on owned direct `rt_*`
declarations without a contract-bearing unsafe boundary. The audit is
source-only prioritization; it does not prove ABI/null/ownership correctness,
provider safety, artifact identity, verification, or signing. Never bulk
autofix this queue. A rewrite needs a reviewed per-contract safe-facade mapping
or a semantics-preserving exact annotation plus minimal lexical
`unsafe(capabilities: [ffi])` scope. It must not change a nullable/sentinel
result into a fabricated default or add hot-path allocation, copying, lookup,
locking, retries, or an extra provider call.

## Evidence discipline: census, sabotage, and size

- **Census:** raw false-positive rates measured here ran 83.9% (arity), 74% (a
  constant scan actually counting deliberate `FAILMARK`s), 46.2% (dead code),
  and 31.5% (tautology). Bare-name collisions are the recurring cause; `ugrep`
  is the default `grep`, so pin `/usr/bin/grep` and anchor on qualified names.
  Validate a census against known ground truth **before** believing any of its
  other output.
- **Sabotage:** an arm that does not bite is a fact about the arm, not the code.
  Disclose it in the commit and escalate to the broader arm (all 33 increments,
  all 227 constants), and sabotage the implementation rather than a shim.
- **Unanimity:** when every call site disagrees with a declaration in the same
  way, that is evidence against the declaration **only** when the declaration
  independently shows stub signs. Two counterexamples here had unanimous call
  sites and a correct declaration. Ask which side is internally consistent.
- **Size:** never indicts a module on its own. A file at 38% of its historical
  size was a legitimate split; a 294-byte file was a deliberate facade over a
  123 KB core. Size opens an investigation, never closes one.
- **Detail:** `.claude/skills/spipe.md` §"Sabotage discipline" / §"Census
  discipline".

## PR CI: where the required checks live

- The ruleset-required context "Code Idiom & Structural Ratchet Gates" is the
  `fast-gates` job in `.github/workflows/required-gates.yml` (workflow "Required
  Gates", moved out of `repo-hygiene.yml` on 2026-09-27). "SPipe Self Review
  Admission" is `review-admission.yml`. Nothing else runs on a PR by default.
- Every other PR workflow triggers only on `pull_request: types: [labeled]` and
  runs only when the label is `ci:full`; all heavy lanes still run on push to
  `main`. `push:` triggers are `main`-only (plus `cache-branch-ci`, var-gated).
- Detail and trade-offs: `doc/07_guide/infra/vcs/pr_landing_timing_race.md`
  § "PR-path CI is required checks only"; landing loop: `.claude/rules/vcs.md`.

## Maintenance

Add a compact entry here when repeated ambiguity causes an agent to choose the
wrong repository subsystem. Link detailed guides instead of duplicating them.

## Compiler loader and packed-byte performance

- **Canonical plan:** `doc/03_plan/sys_test/compiler_loader_script_crosslang_perf.md`.
- **Executable/manual:** `test/05_perf/compiler_loader_script_crosslang_perf_spec.spl`
  and `doc/06_spec/05_perf/compiler_loader_script_crosslang_perf_spec.md`.
- **Feature/layer knowledge:**
  `doc/00_llm_process/feature_expert/compiler_loader_script_crosslang_perf/skill.md`
  and `doc/00_llm_process/layer_expert/compiler_driver/skill.md`.
- **Open verification records:**
  `doc/08_tracking/bug/module_loader_negative_cache_stat_storm_2026-08-11.md`
  and packed-byte history in
  `doc/08_tracking/bug/interpreter_byte_array_len_widening_spin_2026-08-13.md`.
- **Status:** plan complete, feature verification blocked. The deployed
  self-hosted candidate currently fails its wrapper ABI/help probe; never
  substitute the Rust seed or detached-tree helper names.

## Simple 2D primitive lane / host-first UI work

- **Canonical map:** `doc/07_guide/app/llm/simple2d_primitive_lane_inventory.md`.
- **Architecture/design/test plan:** `doc/04_architecture/simple2d_primitive_lane.md`,
  `doc/05_design/simple2d_primitive_lane.md`, and
  `doc/03_plan/sys_test/simple2d_primitive_lane.md`.
- **Shared path:** host input -> common event normalization -> semantic hit/layout
  owner -> `DrawIrComposition` -> Engine2D. Web, GUI, WM, and 2D must not fork
  button, drag, scroll, layout, font, or Vulkan logic.
- **Primitive acceptance:** click is one matched press/release action; drag owns
  pointer capture and deterministic release; layout separates clipping from
  scrolling; scroll clamps and invalidates; text remains semantic and lowers
  through `FontRenderer`/transient `FontRenderBatch`.
- **QEMU rule:** use the canonical host-GPU wrapper and require an admitted
  pure-Simple compiler, exact argv, event/frame correlation, fenced device
  completion, device-origin readback, exact CPU parity, font receipt, and 20
  warm p95/RSS samples. TCG, screenshots, source checks, and phase-2 are not
  native Vulkan proof.
- **Deferrals:** macOS is implementation/test-only under TODO 660; UNO Q needs
  physical enumeration and a SimpleOS-native Adreno lifecycle. Report these as
  blocked/unsupported, never as fallback passes.
- **Handoff:** small sidecars may inventory Web/CSS, GUI/button/key, WM/drag/scroll,
  or 2D/font/QEMU independently. `/root` is merge owner; Sol reviews before
  done/release claims.

## QEMU SIMD and coverage gate lane

- **Expert note:** `doc/00_llm_process/feature_expert/qemu_simd_coverage_gate_lane/skill.md`.
- **Scope:** the static-prerequisite tier only — the baremetal SIMD object gate
  plus the coverage gates that need no deployed compiler. It does not own guest
  hit/chunk receipts, QMP captures, the arch matrix, or `check-render2d-coverage.shs`.
- **Load-bearing rule:** read a gate's exit status on the line after the
  invocation, never through a pipe. `check-simpleos-qemu-engine2d-simd-kernels.shs`
  exited 1 with ZERO output for its whole life — a doubled-backslash ERE in its
  `st1` assertion matched a literal backslash, and `set -eu` aborted the script
  before three further assertions ran. `sh gate.shs | tail` reports `tail`'s 0.
  Repaired 2026-08-16; pinned by
  `test/03_system/check/qemu_simd_coverage_gate_lane_spec.spl`.
- **Honesty rule:** an `engine2d-simd-8k-ops` PASS is not an 80fps proof — the
  gate requires its own receipt to state
  `engine2d_8k_full_dynamic_frame_80fps_proven=false`.
- **Capability claims in `guard_wiring_optout.txt` are not evidence.** Two of
  this lane's gates were justified as needing "a real GPU or display"; both were
  measured GREEN on a plain Linux host with neither. Corrected 2026-08-16.


## FreeBSD QEMU bootstrap lane

- **Expert note:** `doc/00_llm_process/feature_expert/freebsd_qemu_bootstrap/skill.md`.
- **Scope:** native FreeBSD x86_64 bootstrap inside QEMU (`check-freebsd-bootstrap-qemu.shs --full`)
  through Stage 3 PASS, then Stage 4 full CLI and FreeBSD spec runs.
- **Timeouts:** ssh cap >= bootstrap budget (#1121); Stage 2 per-file cap 1800s under TCG (#1122).

## Linux riscv64 QEMU bootstrap lane

- **Expert note:** `doc/00_llm_process/feature_expert/linux_riscv64_qemu_bootstrap/skill.md`.
- **Scope:** native riscv64 Linux guest (Ubuntu cloud image, OpenSBI -> U-Boot, 20 vCPU TCG)
  via `check-linux-riscv64-bootstrap-qemu.shs`; trust-root Stage 2 with `--backend=cranelift`.
- **Triple:** cargo needs `riscv64gc-unknown-linux-gnu` (`PLATFORM_RUST_TRIPLE`), Simple keeps `riscv64-unknown-linux-gnu`.

## Robust lifecycle persistence

- **Canonical owner:** `std.lifecycle_persistence`, implemented under
  `src/lib/common/lifecycle_persistence/`.
- **Representation:** ordinary Simple structs, enums, constructors, functions,
  annotations, and SDN metadata.
- **No dedicated grammar:** do not invent `life`, `virtual life`, `transition`,
  or `recovery ... for ...` declarations for this feature.
- **Boundary:** graph, transition, and recovery-registration validation does
  not prove durable storage, restart recovery, boot restoration, power-cut
  safety, or formal correctness; those claims need separate evidence.
- **Identity:** persist durable keys such as the existing `EntityKey` owner,
  never direct pointers, runtime `+T` handles, or snapshot-local references.
- **Guide:** `doc/07_guide/lib/lifecycle_persistence.md`.
- **Executable evidence:**
  `test/03_system/feature/language/robust_lifecycle_persistence_spec.spl`.

### Agent lookup rule

When a request mentions robust lifecycle persistence, search
`std.lifecycle_persistence` and the guide first. Propose new grammar only after
accepted requirements demonstrate that existing Simple forms cannot express
the required semantics.

## SimpleOS I/O and audio

- **Canonical event owner:** `std.common.io.simple_device_event`.
- **Audio contracts:** `std.common.engine.audio.simple_audio_*`.
- **Guest drivers:** `os.drivers.virtio.virtio_input_*`,
  `os.drivers.virtio.virtio_snd_*`, and the retained x86 HDA service.
- **Hosted event backends:** GLFW and SDL3 are distinct dynamic adapters; one
  must never silently substitute for the other.
- **CUDA audio:** the guest submits bounded Q15 work through a second QEMU
  `ivshmem-plain` device to the pure-Simple host daemon. This is host-driver
  offload, not an in-guest CUDA runtime claim.
- **Two-wire rule:** render/host-GPU owns ivshmem ordinal `0`; audio owns ordinal
  `1`. A first-match or shared mapper aliases the protocols and is invalid.
- **Mapper owner:** `os.kernel.ipc.host_gpu_ivshmem_map` exports
  `map_qemu_host_gpu_ivshmem_bar2` for ordinal `0` and
  `map_qemu_audio_ivshmem_bar2` for ordinal `1`.
- **Primary guide:** `doc/07_guide/platform/simpleos/io_audio.md`.

### Verification rule

Run `test/03_system/io_audio/simple_audio_qemu_transport_contract_spec.spl`
after changing PCI/ivshmem ownership. A source check or QEMU preflight does not
replace a live device-origin readback receipt. Non-native platform rows must
report unavailable or pending, never fabricated PASS.

## SimpleOS device process / CXL / "driver in device"

- **Canonical architecture:** isolated user-space hardware drivers with kernel-
  enforced capabilities, IRQ routing, DMA/IOMMU, reset, and revocation.
- **Default placement:** `HostIsolated`; colocation is profiling-driven.
- **CXL Type 3:** host-visible memory, not a processor and not proof of a
  device-local driver.
- **Host queues in Type 3 memory:** call these `CxlHostMapped`.
- **Device-local execution:** use `DeviceResident` only for a programmable,
  securely loadable endpoint with watchdog/reset and a defined transport.
- **UNO Q:** distributed MPU/MCU device graph with `NoCxl` under currently
  published interfaces.
- **Guide:** `doc/07_guide/platform/simpleos/cxl_device_process_architecture.md`.
- **Expert note:** `doc/00_llm_process/feature_expert/simpleos_cxl_device_process/skill.md`.

### Evidence lookup rule

Research and selected requirements are available, but executable CXL/device-
process specs and implementation are not yet present. Do not treat a QEMU job
skipped after an upstream bootstrap failure as PASS. Keep documentation,
executable-spec, QEMU-functional, real-IOMMU, and physical-device evidence as
separate claim levels.

## SimpleOS toolchain self-host / "clang on SimpleOS" / clang+Simple migration

- **Cross-layer POSIX/startup lookup:**
  `doc/07_guide/app/llm/simpleos_posix_host_interface_index.md` maps the
  existing pure-Simple POSIX facade, host mmap helpers, SimpleOS VFS prewarm,
  startup argv policy, and LLVM/Clang port owners. It explicitly separates
  recovered/current code from the planned dedicated-host provider and marks
  Clang-consumer integration as unverified until evidence exists.

- **Canonical meaning:** building an `x86_64-unknown-simpleos` LLVM/clang/lld
  cross toolchain whose outputs are *guest-runnable*, plus a Simple payload that
  links and runs in-guest. Campaign lane:
  `.spipe/simpleos_clang_simple_migration/state.md` (10 ACs). Plan of record:
  `doc/03_plan/os/simpleos/toolchain_selfhost_bootstrap_plan.md`.
- **Expert notes:**
  `doc/00_llm_process/feature_expert/simpleos_toolchain_selfhost/skill.md`,
  `doc/00_llm_process/layer_expert/llvm_toolchain_port/skill.md` (fork, cross
  CMake toolchain, sysroot, libc/crt0),
  `doc/00_llm_process/layer_expert/os_kernel_exec/skill.md` (VMM, FS-exec ring-3
  loader, FAT32, image builder).
- **Guide:** `doc/07_guide/os/simpleos_llvm_toolchain.md`.
- **Guest-runnable contract:** `Type=EXEC`, entry `0x40000000`, **zero INTERP
  segments**, static. Produced by `-static` + `-Wl,-T,<sysroot>/share/simpleos/
  simpleos.ld` in `src/os/toolchain/llvm/simpleos_cross_toolchain.cmake`.
  `src/os/port/llvm/clang_static.shs` is **DEPRECATED** — it existed only because
  those flags were missing, which let the host clang driver defer the link to gcc
  and emit a Linux-dynamic ELF.
- **LLVM fork:** `github.com/ormastes/llvm-project` branch `simpleos` (Clang 20),
  pinned by `LLVM_REVISION` in `src/os/port/llvm/build.spl`.

### POSIX porting boundary

SimpleOS provides a usable static sysroot, libc/C++ archives, ELF loader,
filesystem syscalls, and partial POSIX/Linux-personality surfaces. That makes a
**host cross** Clang port tractable, not an automatic guest-native Clang port.
The in-guest driver needs `fork`/`exec` on the filesystem-exec route; dynamic
loader, mmap, signal, and other POSIX families remain partial or unavailable.
For 23.1, require separate positive evidence for: host cross C/C++ compile,
guest `clang -cc1` object output, guest C/C++ link, and filesystem-launched
ELF execution. Never infer a later tier from sysroot presence alone.

### Status rule — do not overstate

In-guest **COMPILE** is proven under real OVMF-pflash firmware
(`[ok] L4 in-guest clang compiled /hello.o under OVMF`,
`[oo-nvme] persist /hello.o -> OK`, `[syscall] exit status=0`). **Not** proven:
byte-exactness of that object (host-side `getfile` retrieval returns empty),
in-guest LINK+RUN, the install-image live gate, and the physical board. The
`bin/release/x86_64-unknown-simpleos/simple` payload is **seed-built staging
evidence**, not self-hosted evidence — it was produced by the Rust bootstrap seed
as the D1 route-around and has been **linked, not run**.

### Evidence rule — positive markers only

Never accept an **absence** condition ("the failure line is gone") as proof a
kernel fix worked: `config/freestanding_fabricated_stub_baseline.sdn` has zero
rows for `simpleos_ssh_ring3_uefi128.elf` and `src/compiler_rust/compiler/src/pipeline/native_project/stubs.rs:299-314` only WARNS for
an unbaselined entry, so the channel can fabricate weak no-op bodies and still
build green. Require the positive marker, `nm` for `T` (not `W`), and a
`FABRICATED-NEW` diff across the change.

### Diagnostic rules for this area

- A CMake `check_*_compiles` FATAL_ERROR names the **probe**, not the cause —
  read `CMakeFiles/CMakeConfigureLog.yaml` (observed: two false "libstdc++ too
  old"/"needs libatomic" reports hiding an undefined `rt_array_len`).
- Derived archive copies reproduce fixed errors: `libm.a` is a `cp` of
  `libsimpleos_c.a` (`sysroot.shs:266`). When a fix "doesn't take", `cmp` them.
- Archive members link **per object**, so a bridge sharing a TU with core libc
  makes its dependency mandatory. Localise with `nm -u` per member, not per
  archive. One `.o` per source, never `ld -r`.
- A log marker that does not identify its **writer** cannot distinguish two
  implementations — two VMM paths printed byte-identical `[VMM]` banners while
  the consumer read a never-written global whose `vmm_init` had zero callers.
- `file(1)` reports "dynamically linked" for a `--export-dynamic` static binary.
  Use `readelf -l <bin> | grep -c INTERP` (must be 0) plus `readelf -h`.

## PostgreSQL mimic (compatibility surface — NOT the DB server)

- **Protocol/session owner:** `std.database.postgres_mimic`.
- **Execution engine:** `std.database.pure_sql.PureDatabase`.
- **Compatibility claim:** PostgreSQL-like startup, session, simple-query,
  transaction-status, row-set, command, and error semantics; do not claim full
  PostgreSQL wire or SQL parity without corresponding contract evidence.
- **Production execution:** cached `build/database/postgres_mimic_server.smf`,
  `.lsm` library, or native executable. An interpreter-mode caller should use
  that compiled artifact rather than interpreting the database hot path.

## LLM Caret messaging

- **Bounded context:** `src/app/llm_caret/messaging/`.
- **Authoritative semantics:** the primitive Simple room; external transports
  publish capability levels and use primitive sidecars for missing behavior.
- **Database:** `std.database.pure_sql.PureDatabase`, never C `sqlite_sffi`.
- **Compiled carriers:** `messaging/{mcp,hook,bridge,database}_worker.spl`; an
  interpreter-hosted launcher still selects a fresh SMF/native worker.
- **Plugin:** `plugins/llm_caret_messaging/` packages Claude, Codex, Gemini,
  MCP, skills, migrations, and guarded ownership metadata.
- **Entry guide:** `doc/07_guide/app/llm/llm_caret_messaging.md`.
- **Evidence:** `doc/09_report/llm_caret_messaging_traceability.md` and
  `.spipe/llm-caret-messaging/state.md`.
- **Development fallback:** direct source/interpreter mode must be explicit and
  is not production evidence.

### CLI/TUI hardening status (bootstrap-gated)

- The typed terminal lifecycle boundary, cached Claude PTY fixture, and plain
  hidden-command admission coverage are committed source/test changes; their
  contract is recorded in `doc/05_design/llm_caret_claude_cli_harden.md`.
- Runtime-required Caret verification is **postponed**, not passed, until a
  provenance-qualified pure-Simple bootstrap deploys an executable containing
  the canonical SSpec colon-block parser. The deployment defect is tracked in
  `doc/08_tracking/bug/self_hosted_sspec_describe_colon_parser_2026-08-08.md`.
- After bootstrap success, execute the focused runtime unit spec first, then
  the CLI/default-alias-disabled and plain-hidden scenarios, then the cached
  offline-Claude PTY scenario; retain the resulting evidence in the task plan
  at `doc/03_plan/agent_tasks/llm_caret_claude_cli_harden.md` before making a
  success claim.

## GLM and Kimi coding agents

- **GLM through Claude Code:** run `bin/glm`; flagship/main and subagents use
  `glm-5.2`, while Haiku/background work uses efficient `glm-4.5-air`.
- **Two Kimi credential systems:** Kimi Code subscription keys come from the
  Kimi Code Console and use `api.kimi.com`; Moonshot Open Platform keys come
  from `platform.kimi.ai` and use `api.moonshot.ai`. They are not
  interchangeable. Select by issuing console, not key prefix.
- **Kimi Code subscription through Claude Code:** use
  `https://api.kimi.com/coding/`, model `k3[1m]`, and a 1M context window. The
  bracketed model spelling is for Claude Code environment variables.
- **Moonshot Open Platform through Claude Code:** run repo `bin/k3`; all Claude
  tiers and subagents map to `kimi-k3[1m]` on
  `https://api.moonshot.ai/anthropic` with a 1M window and max effort.
- **Kimi native harness:** install `@moonshot-ai/kimi-code`; run `kimi`,
  `kimi --yolo` for auto-approved ordinary tools, or `kimi --auto` for fully
  autonomous permissions. Native Kimi Code subscription configuration uses
  `https://api.kimi.com/coding/v1` and model `k3`.
- **Kimi MCP lookup:** the native harness auto-discovers project `.mcp.json`.
  Resolve stale absolute checkout paths first. The Simple LSP MCP source command
  must include `bin/simple run` and the stdio bridge; a merely `connecting`
  server is not ready.
- **tmux warning:** `extended-keys` off affects modified Enter combinations,
  not ordinary Enter. Use `tmux set -g extended-keys on` and persist the option.
- **Credentials:** launchers read environment variables or user-private token
  files/configs with mode `600`. Never put keys in a repo file, shell alias,
  command history, or wiki.
- **Guides:** `doc/07_guide/infra/model_providers/glm.md` and
  `doc/07_guide/infra/model_providers/kimi.md`.

### Database lookup and execution rule

For database work, search `src/lib/std/database/` first. `PureDatabase` in
`std.database.pure_sql` is the SQLite-compatible implementation rewritten in
Simple; `sqlite_sffi` is the foreign C wrapper. Prefer `PureDatabase`, but run
production hot paths in a cached SMF library or native executable even when the
top-level tool is launched in interpreter mode. LLM Caret's server, MCP, hook,
bridge, and database workers are examples of this carrier pattern.

## SOSIX/QEMU matrix ownership

All agents testing SimpleOS filesystem execution must reuse
`scripts/qemu/simple-qemu-settings.shs` and
`scripts/qemu/simple-big-storage-root.shs`, and must create a closed pre-run
receipt with `scripts/qemu/simple-qemu-host-admission.shs`; do not copy QEMU
argv or invent a private artifact root. Storage resolves in this order:
`SIMPLE_BIG_STORAGE_ROOT`, the workspace-local config selected by
`SIMPLE_BIG_STORAGE_CONFIG`, then `$HOME/.simple`. This host selects
`/mnt/data/.simple`.

The release matrix is exactly four actual hosts (Linux, Windows, macOS, and
FreeBSD) by six guests (x86_32, x86_64, ARM32, ARM64, RISC-V32, and RISC-V64).
Unix agents use `scripts/check/check-sosix-qemu-matrix.shs`; Windows agents use
the PowerShell peer. `--all-guests --parallel`/`-AllGuests -Parallel` runs six
isolated rows and waits for every result. Never relabel the current host.

Every PASS needs boot, mount, target-side directory listing, one
filesystem-loaded target-native program, clean commit/tree identity, exact
argv and hashes, resolved firmware identity/mode with boot-stage correlation,
and a collector run nonce literally correlated exactly once with the retained
serial transcript. When the workload nonce is echoed by both kernel and child,
it must be a separate media slot and cannot serve as the collector nonce.
Compiler-bearing media additionally needs target-native
`simple --version` plus nonce-bound hello compile/run artifacts. Import cross-
host bundles only through `produce-sosix-qemu-native-pass-bundle.shs` followed
by `collect-sosix-qemu-evidence.shs`; missing hosts or media remain owned
`blocked` rows with exact resume commands. TCG proves correctness only, and
macOS postponement is not PASS. Before a native-host attempt, run
`sh scripts/check/produce-sosix-qemu-native-pass-bundle.shs --self-test`; its
temporary fixture checks producer closure but is not host admission and cannot
be published as a row.
The current PASS/blocked ledger is
`doc/03_plan/sys_test/sosix_qemu_matrix_evidence_status_2026-08-13.md`.

The 32-bit lifecycle source gates are no longer sufficient admission by
themselves. Run the x86_32 or ARM32 contract with `--admit KERNEL_ELF`; the
gate checks ELF identity, nonzero entry, and strong linked lifecycle symbols.
The retained ARM32 ELF passes, while the retained x86_32 ELF is rejected until
the task/generation-bound `rt_x86_32_tss_set_esp0` and
`rt_x86_32_tss_bind_task` owners are linked strongly through the broad rebuild
profile.
RV64 has a real result-boundary spec but still requires a provenance-admitted
Stage-4 runner and fresh producer bundle. Do not use Stage 3 or the Rust seed.

The SOSIX positioned-I/O L10 source lane now includes true FAT32
`read_at`/`write_at`, generation-safe aliased file objects, concrete owned-copy
backend dispatch, and dup/fork/exit lifecycle hooks. Qualify it only with
`scripts/check/check-sosix-fat32-positioned-io.shs --admit RUNTIME RECEIPT
KERNEL_ELF`, followed by the focused system SSpec and docgen using that same
receipt-bound Stage-4 runtime. Source self-tests and older linked kernels are
not runtime or QEMU evidence.

The continuation adds exact binary NVFS/DBFS positioned primitives while
retaining `MountTable` virtual handles as the sole SOSIX object authority. The
SimpleOS provider is honestly named `nvfs-dbfs-backed-v1`; its qualified gate
is `scripts/check/check-sosix-positioned-filesystem-matrix.shs --admit RUNTIME
STAGE4_PROVENANCE RECEIPT KERNEL_ELF IMAGE IMAGE_MANIFEST`. It executes focused
owners once and requires two boots of one private image copy with exact mount,
cursor-independent round-trip, persistence, and hash evidence. Construct the
inputs first with `build-simpleos-nvfs-positioned-qemu.shs`; its closed receipt
binds the dedicated entry, current source, kernel, and admitted Stage-4 runtime.
The gate also retains both boot transcript hashes. Its modern
seven-step manual is future-executable/unrun until an admitted pure-Simple
Stage-4 environment exists. The Rust seed, Stage 2/3, source self-tests, and a
handwritten manual cannot claim live PASS or change the 24-row ledger.

Canonical operator detail is
`doc/07_guide/platform/simpleos/sosix_qemu_shared_settings.md`.

## VHDL GHDL/Yosys process facade

Use this lane when a task mentions `vhdl_sffi`, `VhdlToolResult`, GHDL/Yosys
availability, captured tool output, or `REQ-VHDL-SFFI-001`.

- Normative requirement: `doc/02_requirements/hardware/vhdl.md`.
- Executable acceptance: `test/03_system/feature/usage/vhdl_spec.spl`.
- Operator manual: `doc/06_spec/03_system/feature/usage/vhdl_spec.md`.
- Test plan: `doc/03_plan/sys_test/vhdl_process_facade.md`.
- Detailed expert: `doc/00_llm_process/feature_expert/vhdl_exec_core_gen/skill.md`.
- Lane state: `.spipe/vhdl-gen-backend/state.md`.

The public wrapper must route through the canonical pure-Simple
`process_ops.process_run` owner; do not add a second process extern or copy the
wrapper into an app leaf. Qualified execution requires an admitted pure-Simple
full CLI, `SIMPLE_VHDL_TEST=1`, GHDL, and Yosys. If any admission element is
missing, retain `TEST_BLOCKED`; never promote the edge-only result-constructor
scenario, source inspection, a Rust seed, or a bootstrap native probe into an
SSpec PASS. GHDL/Yosys process acceptance is separate from generated-core
golden parity and FPGA/board evidence.

## SSpec documentization maintenance

Treat `simple sspec-maintain` as the SSpec/manual peer of lint and
duplicate-check. Start with `scan`, review all seven explainable scores—not
only the aggregate—and inspect stable `SSDOC-*` findings. A blocker caps the
aggregate at 49. File and directory scopes are supported; a missing/stale
mirror, an empty directory scope, machine-output contamination, or a configured
score/severity failure is not a clean result.

For SPipe rule-level authoring guidance, use `doc/07_guide/infra/testing.md`
as the canonical workflow source (matchers, docstring style, hooks, generated
manual flow).

MCP callers use read-only `simple_sspec_scan` for scoring. Reserve the
conservative write-capable `simple_sspec_maintain` surface for an explicitly
approved preview/apply, scaffold, or documentize workflow.

Use `improve` only as a preview until a human or calling agent confirms the
exact `--apply` patch. Applied changes retain rollback material and must not
rewrite behavioral meaning, assertions, REQ bindings, evidence claims, or
authored narrative. A reviewed `--suppressions` file uses
`RULE_ID|owner|reason|optional-fingerprint`; blockers cannot be suppressed.
Use `--baseline` for the reviewed fingerprint ledger and never hide a finding.

For reference Markdown, use `scaffold`; preserve explicit REQ IDs and source
hashes, and leave every unresolved oracle as executable
`fail("TODO: replace generated placeholder with an executable assertion")`.
Use the `spec-to-spipe`/compatibility `spec-to-sspec` research architecture for
full external standards that require byte coverage, source ledgers, adapters,
or official conformance bindings. Its generated SSpec must pass the same
maintenance scoring and must never upgrade an unresolved oracle into a pass.
The canonical research entries are
`doc/01_research/domain/spec_to_spipe_toolchain.md` and its repository audit at
`doc/01_research/local/spec_to_spipe_toolchain.md`; `spec-to-sspec` is a
planned compatibility command/name, not a second semantic importer. Phase 0
contracts exist, but neither name is a production external-standard CLI yet.
Never fabricate outcomes, generate skips, or use tautologies. Use literal
`step("...")` calls, not bare `@step "..."` decorators.

`documentize` invokes SPipe, the canonical complete-manual generator, then adds
scorecard and provenance. Read the generated Markdown as an operator manual:
verify purpose/audience, preconditions, visible workflow, narratives,
requirement-test traceability, score/remediation, evidence/provenance,
compatibility/limitations, and folded executable detail. Optional LLM
suggestions must cite source evidence; they are preview-only, excluded from the
score, never self-approved, and never self-applied. See
`doc/07_guide/infra/sspec_documentization_maintenance.md`.

Core maintenance is offline: it must not call an LLM or transmit source.
`--debug-timings` writes separate scan parse/mirror/rule/render/cache and
improve preview/conflict/reparse/write diagnostics to stderr; machine report
stdout stays serialization-only. Do not infer documentation-quality acceptance
from timing output or a zero-stub count alone.

## Minimal-bootstrap feature development

Normal feature work starts with the smallest named target, provider artifact,
and composition-image projection. A compiler source path is not itself a full
bootstrap reason. Compatibility receipts control reuse and escalation;
`Unknown` rebuilds conservatively and never authorizes reuse. Full self-host
convergence and DDC remain explicit release/trust targets. Canonical guide:
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`; expert:
`doc/00_llm_process/feature_expert/minimal_bootstrap_configuration_composed_dynamic_architecture/skill.md`.

## Post-bootstrap Stage 4 SSpec acceptance

- Canonical spec: `test/03_system/check/post_bootstrap_stage4_acceptance_spec.spl`.
- Runner/input: exact full candidate plus adjacent absolute provenance.
- Meaning: current content/lineage and unchanged retained tool-smoke evidence.
- Never substitute a seed, wrapper, stale path, repeated smoke, or platform evidence.

## rules.sdl (LLM fraud prevention)

- **Canonical meaning:** root-level registry of counts/files/lists/lanes that may grow
  but never shrink without a reviewed, recorded decision.
- **Implementation:** `rules.sdl`; `scripts/check/check-rules-sdl.shs` (gates, `--group
  quick|full`, `--ref`, `--selftest`); `scripts/check/check-rules-sdl-integrity.shs`
  (the registry may not shrink to escape the registry).
- **Use for:** deciding whether a change may reduce test/script/lane coverage, and
  proving it did not. Wired to pre-push (quick) and bootstrap (full).
- **Do not substitute:** not a replacement for the four mandatory pre-push guards —
  those prove the tree is structurally sound, none notices a tree that is intact but
  contains fewer tests.
- **Primary guide:** `doc/07_guide/infra/llm_fraud_prevention.md`
- **Expert note:** baseline a gate with the gate's OWN command at a commit; a working-copy
  census compares a different population and reads as a phantom shrink. Zero evaluated
  gates is `ERROR`, never `PASS`. `status: planned` lanes report `SKIPPED — NOT VERIFIED`
  and may never report PASS.

## UP Squared free NVMe provisioning

### Agent lookup rule

## UP Squared free debug transport qualification

## Protected GitHub PR handoff

### Creating LLM owns landing (user instruction, 2026-09-29)

The LLM that creates a PR must self-review it, fix the problems it finds, run
required checks, and land its own PR unless an unresolved conflict prevents
it. Do not hand a self-authored PR back to the user merely because author
GitHub approval is unavailable. Missing admission or failed checks are work
for the creating LLM to diagnose and resolve, not grounds to request that a
human perform the merge. Keep ownership across turns and report any actual
unresolved conflict with its concrete evidence. Completion means the merge
is confirmed, not that a branch or PR was merely created.

Use the supported admission route and normal protected merge. This ownership
rule does not make fabricated review evidence or a protection bypass valid.


### Admission route mismatch observed 2026-09-29

The user can authorize self-review and landing, and SPipe exposes admission
APIs. The current obstacle is a mismatch between those APIs' required trust
contract and the deployed Simple workflow—not missing user authorization.
The installed `spipe:dev` skill and live `spipe_self_review_guide` require a
configured broker with authenticated v2 policy and exact review receipts;
they explicitly prohibit the legacy `self_attestation`-only route. The repo
configuration still reports the signed broker unconfigured/unimplemented.

The older handoff instructions below recommend that legacy route and editing
PR bodies to trigger a check. **They are conflicting historical guidance, not
an authorized workaround for the current skill.** Do not fabricate receipts or
change a PR solely to obtain skipped admission. First run the canonical guide,
inspect current configuration, and resolve the skill/workflow/wiki/broker
mismatch through the authorized process while retaining landing ownership. A completed code review is not itself admission;
missing bootstrap evidence remains a separate blocker.

See the [dated evidence, agent mistakes, and recovery procedure](../08_tracking/bug/spipe_admission_skill_workflow_mismatch_2026-09-29.md).
The Caret wiki service was unavailable, so this update uses the repository's
canonical wiki. No common/private scope or protection setting was changed.

### Historical procedure (2026-09-27; see conflict notice above)

**A pending PR is not waiting for review — diagnose before waiting (2026-09-27).**
`spipe-vcs-v3-main` sets `required_approving_review_count: 0`, and every PR
here is self-authored, so no provider approval will ever arrive and none is
needed. When a PR sits `BLOCKED`, read the cause instead of waiting:
`gh api repos/ormastes/simple/rulesets/21573643 --jq '.rules[]|select(.type=="pull_request").parameters.required_approving_review_count'`,
`gh pr view <n> --json reviewDecision,statusCheckRollup` — a required context
`QUEUED` means runner starvation (cancel
in-progress runs whose PR is already merged or closed), a missing `SPipe Self Review Admission` means do the
self review: a **higher model than the authoring session** (Fable/Opus, effort
`high`+) reviews the exact head, posts it as `gh pr review --comment`, and on
zero P0/P1 dispatches the admission. Never park a self-authored PR "awaiting
review".

**Resolve your own PR — the author lands it; nobody else will.** PR approval is
impossible here (every PR is self-authored as `ormastes`; `gh pr review
--approve` always fails) and not required (count 0). So the agent that opened a
PR owns it until it is merged or closed:
1. Review the exact head at high effort with a higher model than the author
   (`claude -p --model claude-fable-5-1 "review PR #<n> ..."`); fix every P0/P1
   on the branch; post the review with `gh pr review <n> --comment`.
2. Draft -> `gh pr ready <n>`. Superseded/duplicate -> `gh pr close <n>
   --comment "superseded by #<m>"`.
3. Bring the branch up to date with `origin/main` (merge, keep both sides).
4. Fire the admission check: `gh pr edit <n> --body-file <f>` with a body that
   really differs (identical body = no event = no check-run).
5. Poll `gh pr view <n> --json mergeable,mergeStateStatus` every 20 s; merge
   with `gh pr merge <n> --merge --delete-branch` once `MERGEABLE` and
   `CLEAN|UNSTABLE`; on "base advanced" repeat 3-5.
6. Verify with `git ls-remote origin main`. Never end a session with your PR
   parked "awaiting review".

Search aliases: `self approve`, `approve PR`, and `author cannot approve` all
mean: run `spipe self-review-guide` (or
`node .spipe/spipe/cli/spipe.js self-review-guide`). GitHub forbids author
`APPROVED`; the supported action is the distinct `SPipe Self Review Admission`
required status. The guide prints one copy/paste dispatch and the exact-head
poll/remediation steps.

If `spipe` is absent or reports `unknown command: self-review-guide`, the
installed/global SPipe is stale. Use the repository-pinned implementation:

```bash
git fetch origin main
git switch main
git merge --ff-only origin/main
git submodule update --init .spipe/spipe
node .spipe/spipe/cli/spipe.js self-review-guide
```

Do not fall back to author `gh pr review --approve`. Refresh the pinned
submodule/plugin and rerun the guide. DevHub's same-author redirect and the
SPipe MCP `spipe_self_review_privilege_evaluate` then
`spipe_self_review_approve` sequence are alternate front doors to the same
policy boundary.

When branch protection requires a pull request, push the reviewed branch and
open or update its PR rather than pushing directly to `main`. Record whether it
is `unverified`, `REVIEW_REQUIRED`, `awaiting-self-review-admission`,
`awaiting-independent-approval`, `awaiting-required-checks`, `merge-blocked`,
or `merged`. On a repository with the live scoped policy, an exact-head
high-capability review at `high` effort or above with zero P0/P1 findings may
dispatch the trusted default-branch `SPipe Self Review Admission` workflow.
Its `PASS:0:0` self-attestation produces a short-lived required status check;
it does not create a GitHub provider `APPROVED` review and is not independent
authentication. The author's credential must not call
`gh pr review --approve`. Use an eligible independent provider reviewer when
provider approval is required. A push, base/PR edit, policy/ruleset change, or
expiry invalidates the old admission and requires a new exact-state review.
`--no-verify` only skips local Git hooks and cannot bypass remote checks or
protection. The operator guides are `doc/07_guide/app/devhub.md` and
`doc/07_guide/infra/self_review_policy_db.md`; the executable review workflow
is `tools/claude-plugin/repo-and-pull-req/skills/gh_pull_req_review/SKILL.md`.

- GNU GDB/GDB multiarch, OpenOCD, and picocom are the legitimate free host
  baseline; they do not turn an arbitrary USB cable into Intel DCI.
- Intel DCI run control/DMA uses a closed proprietary ExI transport. Free GDB
  works with the resident SimpleOS RSP monitor only after an admitted byte
  transport exists.
- Admit by descriptors: Tigard is FTDI `0403:6010`, CN16 UART yields a tty, and
  DCI/DbC requires the intended USB3 debug interface. Smart KM Link
  `0ea0:2211` exposes storage/HID only and must be rejected.
- If OpenOCD reports the FTDI device absent, stop. Do not substitute CN22 CPLD
  service JTAG, guess CPU TAP wiring, or loop software resets.

## Existing Simple native test binaries

For compiled test executables like GoogleTest, use Simple's existing native
runner, not a newly introduced foreign framework. Start with the
[native test binary workflow](../07_guide/infra/testing/native_test_binary_workflow.md):
explicit LLVM/Cranelift AOT commands, retained executables, source-list versus
binary-owned counts, and the six-product compiler/interpreter/loader matrix.
Research and repair existing aggregate/list entrypoints before replacing them.

## Protected release drive machinery (rc1, 2026-10-11)

Driving `v1.0.0-rc.1` through the protected convergence/candidate pipeline has
these hard contracts (full detail: the `release` skill and
`doc/07_guide/infra/software_release.md`):

- Failed attempts increment a suffix, never rename the version: manifest
  branches `work/release/1.0.0-rc.1_<N>`, candidates
  `candidate/v1.0.0-rc.1/aNNN`.
- The release line ref must satisfy every layer at once: `pr-admission.yml`
  regex, `convergence-checkpoint.shs` regex, the review broker's
  base→ruleset case, `candidate.yml` semver→ref derivation, and the
  `spipe-vcs-v3-release-lines` ruleset conditions. A non-standard line like
  `release_phase3` needs all five updated on both main and the line.
- Manifest validator: prunes classifications merged to main, then demands
  exact equality with `git rev-list origin/main..<release-ref>`. On tip
  drift, rebind a fresh manifest; never merge-sync a manifest PR.
- Convergence receipt jq accumulation must stream (`slurpfile`); `--argjson`
  dies at ~624 rows (MAX_ARG_STRLEN).
- Candidate refs: `gh api repos/.../git/refs` only; `git push` is blocked.
- Broker on a fast-moving line fails with "protected base advanced";
  resync the PR branch and redrive — several cycles are normal.
- Runner image drift breaks llvm archive fingerprints; verify
  `llvm-config --libfiles` archives exist (candidate.yml installs
  `libpolly-18-dev` when `libPolly.a` is missing).
- FreeBSD QEMU bootstrap: hours-scale timeouts, 4 GiB host headroom per run
  for a 10–14 GB overlay, guest logs under
  `.simple/storage/build/bootstrap/logs/`, QEMU_MEM takes a `G` suffix.

## Carbon versioned library packs & incremental lib-rebuild / relink-only

- **16 packed libraries (`config/build/carbon_lib_packs.sdn`):** Groups `src/lib/{common,nogc_*,gc_*}` (10 packs) and `src/compiler/*` (6 packs) into versioned archives (`libsimple_<pack>-<semver>-<triple>-<tier>.a`) tracked with `.lib.sdn` sidecars (`config/build/lib_versioning.sdn`, `src/compiler/80.driver/libver/pack_plan.spl`). Because `src/lib` still carries cross-category SCC edges today, `config/build/stdlib_static.sdn` remains the opt-in umbrella link archive while `carbon_lib_packs.sdn` enforces pack boundaries and version bumps.
- **Body-only vs interface edits:** A body-only change (unchanged public interface digest) rebuilds only that pack (`REBUILD_LIB`) and marks executable dependents `RELINK_ONLY` using ordered multi-lib manifests (`DEPENDENCY_MANIFEST_SCHEMA_V2` in `src/app/build/targets/artifact_receipt.spl` and `target_executor.spl`). A public interface edit requires a `semver` or `abi_major` bump (`sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`).

## Security/SSO status & host-signed CI check attestation (`simple.ci-host-attest/v2`)

- **Security & SSO baseline:** Pure-Simple Phases 0–5 (`authority_v1.spl`, `ssecd`, `ssod`, `Vault`, JWT/OIDC/WebAuthn/DPoP, BSD/SimpleOS policy contracts) are landed (`doc/03_plan/infra/security/security_sso_qualification_report_v1.md`); live OS-kernel/TPM hardware syscalls keep their explicit non-host qualification boundaries.
- **Host-signed CI attestation v2 (`config/check/ci_trusted_hosts.sdn`):** BASE-only SDN registry of trusted host keys, `salt_commit_sha256`, `require_ci_salt`, `allowed_checks`, and `max_age_hours`. `scripts/check/ci-host-attest.shs` is **execution-only** (no `--results`/`--skip-run`/`--force-pass`), binds clean committed HEAD, executes allowlisted commands from `config/check/ci_attest_checks.sdn`, mixes an out-of-repo 0600 host salt into `salted_binding` to prevent LLM/PR mimicry, and signs under namespace `simple-ci-host-attest-v2`. `.github/workflows/ci-host-attest-verify.yml` verifies strictly against BASE policy via `pull_request_target` and refuses PRs editing trust/check/workflow files.

## Local pre-push versioning & check skill

- Run `versioning-local-check` before pushing any `work/*` branch or opening a PR:
  `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`, `direct-env-runtime-guard --staged`, `compiler-sync-io-audit --check`, `check-primitive-api-added`, `doc/06_spec` layout check, and (only on an enrolled host outside-repo key/salt) `scripts/check/ci-host-attest.shs --checks ... --note`. Never fabricate results or touch private keys/salts.
- **Expert note:** `doc/00_llm_process/feature_expert/carbon_libs_and_ci_attest/skill.md`.

## Choosing cryptography in Simple

- **Canonical guide & task picker:** [secure_coding.md](../07_guide/crypto/secure_coding.md) — start here when adding hashing, passwords, AEAD, release verification, KEM, or signing.
- **Machine-readable policy & maturity status:** `config/crypto/policy_registry_v1.sdn` (`version: 1`, target `release/1.0.0`).
- **Architecture & C parity rules:** [pure_simple_cryptography_and_secure_coding.md](../04_architecture/crypto/pure_simple_cryptography_and_secure_coding.md).
- **SEQ secure-coding expert skill:** [secure_crypto/skill.md](feature_expert/secure_crypto/skill.md) (`knowledge_registry.sdn` routes `secure_crypto`, `pure_simple_cryptography`, `src/lib/common/crypto/**`, and `src/os/crypto/**` here).
- **Current status summary (`release/1.0.0`):** Wave 1 + Wave 2 landed: purpose façade (`std.common.crypto.purpose` with Argon2id hash/verify, HKDF-SHA-512 session KDF, Ed25519/ML-DSA-87/65/dual release verifiers), streaming SHA-256/SHA-512/BLAKE3 + FIPS 202 SHAKE-128/256, checked `ML-KEM-512/768/1024`, ML-DSA FIPS 204 `c_tilde` widths + external `ctx` + exports, SLH-DSA FIPS 205 §11.2.1 SHA-2 separation + `H_msg` + external `ctx`, `dual_backend_verify_both_bytes`, `nvfs` legacy quarantine + `encryption_v2.spl`, and `tuf_versioned_v2.spl`. Open items: external NIST ACVP vector runs for ML-DSA-65/87 & full-size SLH-DSA-256s, ARM64/x86-64 native AOT parity benchmarks (ARM64 `native-build` blocked on host `llc`/`clang` + MIR shard ICE; scalar Cranelift JIT vs OpenSSL 3.0.13 recorded in `doc/09_report/pure_simple_crypto_aarch64_baseline_2026-12-06.md`), TLS/SSH PQ handshakes, and OS cutover.

## Tracking DBs (bug / todo / feature) & split-repo ownership

- **Bug DB (`doc/08_tracking/bug/`):**
  - `doc/08_tracking/bug/bug_db.sdn` is **frozen legacy forever** — never append, edit, or prune rows there.
  - **Canonical mutable records:** per-bug sealed shards `doc/08_tracking/bug/db/<bug_id>.sdn`, each sealed by **exactly one** `*.xxh3_*.csm` sidecar. On load (`src/lib/nogc_sync_mut/database/bug.spl`), each shard overrides any legacy row with the same `id`. Always reseal edited shards via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`.
  - **Canonical counts:** counting only `db/*.sdn` misses the few unsharded "mono-only" legacy rows still in `bug_db.sdn`; canonical totals load `bug_db.sdn` + shard overrides (see [bug_db_counting.md](../07_guide/infra/tracking/bug_db_counting.md) and [bug_db_shards.md](../05_design/infra/tracking/bug_db_shards.md)).
  - **Split-repo closures:** use `status=closed` + `bug_disposition=superseded` + immutable 40-hex GitHub blob URL (`https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/bug/db/<id>.sdn`), enforced fail-closed by `scripts/check/check-bug-close-evidence.shs`.
- **TODO DB (`doc/08_tracking/todo/todo_db.sdn`):**
  - Sealed by a single `.xxh3_*.csm` sidecar; reseal via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`.
  - **Never renumber or delete numeric IDs** (preserves commit-log and `plan12` integrity). Transferred items become `closed` tombstones with `todo_disposition=superseded` pointing to the destination repo's immutable 40-hex GitHub blob URL.
- **Feature DB (`doc/08_tracking/feature/feature_db.sdn`):**
  - Frozen 27-column `features` table + 8 v2 side tables (`feature_classification`, `feature_scope_selectors`, `feature_affected_components`, `feature_acceptance`, `feature_effort`, `feature_acceptance_receipts`, `feature_disposition`, `feature_blockers`); currently carries **no** `.csm` sidecar.
  - **Never renumber or delete feature IDs.** Transferred features become `status=closed` with `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url` + `feature_disposition=superseded` pointing to the destination repo's immutable 40-hex GitHub blob URL.
- **Root-cause ownership rule (§6) & satellite repos:**
  - Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI bugs/TODOs/features **stay in `ormastes/simple`** (with cross-links to product repos).
  - Product-only records belong in their canonical satellite repo's `doc/08_tracking/` (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`).
- **Split-repo migration CLI & workflow:**
  - CLI: `simple tracking migrate-repo --mode=<plan|export|supersede> --donor=<dir> --dest=<dir> --dest-repo=<owner/repo> [--dest-sha=<40-hex>] [--bugs=...] [--todos=...] [--features=...] [--date=YYYY-MM-DD] [--dry-run]`.
  - Workflow: `plan` -> `export` -> review/merge PR in satellite repo -> capture exact 40-hex merged commit SHA -> `supersede` in `ormastes/simple` -> `reseal-sdn-crc32.shs` -> record receipt (e.g. `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`) -> run tracking/seal/evidence gates (`scripts/check/check-sdn-crc32-sealed.shs`, `scripts/check/check-sdn-row-shape.shs`, `scripts/check/check-tracking-db-unique-ids.shs`, `scripts/check/check-bug-close-evidence.shs`, `scripts/check/check-bug-status-consistency.shs`, `scripts/check/bug-db-shard.shs check`).
  - Canonical guide & policy: [repo_split_db_migration.md](../07_guide/infra/tracking/repo_split_db_migration.md), [tracking_acceptance_policy.md](../07_guide/infra/tracking/tracking_acceptance_policy.md), [Tracking README](../08_tracking/README.md).

## Simple CI Server, 20-Slot Policy, 4-Set Cache Server & Simply Tag Receiver (2027-01-01)

Landed on `release/1.0.0` (with 45 CI config/workflow/script files synced byte-for-byte onto `main` via PR #22870 so GitHub Actions registers the workflows):

- **Pure-Simple CI server (`src/app/ci/*.spl`, PR #22869, `03bb68b706b5`):** Implements `slot_ledger_v1.spl` (20 named slots, caps `20/5/1`, priority `pr_required > release_tag > main_rr`, generation-fenced acquire/release, strict SDN codec), `check_plan_v1.spl` (wraps `ci_v1.spl` `PipelineV1`/`JobV1`/`expand_pipeline` by digest, 600s budget `45/75/420/60`, numeric SemVer release-tag selector), `execution_receipt_v1.spl` (wraps `RunReceiptV1`/`JobReceiptV1`, fail-closed KMS/SCI request check (digest only, no signature), `SimplyTagEventV1`), and `server_v1.spl`/`main.spl` CLI. Verified on `rc-1.0.0-rc.86` (`windows-x86_64`): `validate-policy` PASS and `test/01_unit/app/ci/ci_server_v1_spec.spl` 14/14 PASS. (Note: `src/app/ci/*.spl` currently resides on `release/1.0.0` only; PR #22870 synced CI config/scripts/workflows onto `main`.)
- **20-slot GH CI controller & policy (PR #22857, `3e9f85996d50`):** `config/ci/simple_ci_policy.sdn`, `config/ci/round_robin.sdn`, `scripts/ci/simple-ci-plan.shs` (`validate-policy`, `plan-pr`, atomic slot acquire/release/reconcile, numeric SemVer `select-release-tag`), `scripts/ci/emit-simply-tag-event.shs`, and `.github/workflows/simple-ci-controller.yml` (report-only `dry_run`).
- **Windows MSVC worker & `windows-2025` alignment (PR #22856, `be39dd7403a5`; PR #22850, `1888db3bc65c`):** `scripts/ci/windows-msvc-worker.shs` (`preflight` x64 PE `0x8664` + clean `env -i` smoke; `run-task` Job Object kill-on-close deadline), decoupled `scripts/check/windows-msvc-producer-controller.shs` via `scripts/lib/host.shs` (`host_path_native_many`), and `windows-2025` + `ilammy/msvc-dev-cmd@v1` + `/usr/bin/link` hide across `windows-build.yml`, `rr-remote-build.yml`, and `platform-wide-rc.yml`.
- **4-set Simple Cache Server gateway (PR #22861, `c30f4eb5c35c`):** Hardened `src/app/cache_gateway/` (`gateway`, `sets`, `publish`, `request`, `main`) with retained logical sets `main_1`/`main_2`/`release_1`/`release_2`, atomic swap, rollback, active-reader lease protection, fail-closed GC, branch TTL pruning, and real `namespace_policy`/Mode A publish.
- **LAN `ci.home.arpa` setup & GH readiness doctor (PR #22868, `b583adb9f97f`):** `config/ci/ci_home_arpa.sdn`, `scripts/ci/setup-ci-server.shs`, `scripts/ci/setup-windows-msvc-worker.shs`, and `scripts/ci/check-gh-ci-readiness.shs`.
- **Simply tag-only CI status receiver (`ormastes/simply#51`, `f1800e9c5e98`, `main`):** `.github/workflows/ci-tag-status.yml` and `scripts/ingest_release_tag_ci.sh` (82/82 tests PASS; hosted dry-run `53095526410` completed/success). **Wire rule:** GitHub `repository_dispatch` caps `client_payload` at 10 top-level properties, so callers wrap the 16-key event object under `client_payload.payload`.
- **Main CI workflow registration (PR #22870, `c56cf9079f98`, `main`):** Synced 45 CI files byte-for-byte from `release/1.0.0` onto `main` (including `#22862` `macos-arm64-ci.yml` `ci:full` label gate).
- **Still unprovisioned (admin/hardware-gated):** `check-gh-ci-readiness.shs` confirms all 7 workflows + both required ruleset checks are present, but live writes require 6 GitHub secrets (`CACHE_GATEWAY_URL`, `CACHE_GATEWAY_TOKEN_ID`, `CACHE_GATEWAY_SECRET`, `CACHE_GATEWAY_ROOT`, `PROMOTION_SIGNING_KEY`, `SIMPLY_DISPATCH_TOKEN`), 2 repo variables (`SCHEDULED_RC_PUBLISH`, `CACHE_APPROVED_WORKFLOW_DIGEST`), physical `ci.home.arpa`, and central KMS/Authenticode signer deployment.
- **Expert skill:** [simple_ci_server/skill.md](feature_expert/simple_ci_server/skill.md).

## Windows CI Cross-MinGW, MSVC Resource Policy & Seed Memoization Lessons (2027-01-01)

- **Cross-MinGW & small-host memory clamps (PR #22551, #22782, #22850, #22863):** `cross-compile-platform-rc.shs` and `cross-compile-platform-tools.shs` set `SIMPLE_LINKER_FLAVOR=gnu` for `windows-mingw` and forward `MALLOC_ARENA_MAX=2` / `MALLOC_TRIM_THRESHOLD_=0` with `SIMPLE_FILE_WORKER_BATCH=4` on `< 10 GiB` / 16 GiB hosted `windows-2025` compiler-closure builds. `native-platform-rc.shs` lowers small-host default `batch` from `8` to `4`.
- **Windows `PATH` colon & guard script hygiene (PR #22863, #22864):** Use `host_path_posix` (not raw `C:/...` paths) when placing temp dirs onto `IFS=:` `PATH` (`g-script-named-dash`, `check-bootstrap-unified-scripts-contract.shs` 11/11 selftest). `scripts/audit/phased-build-guard.shs` normalizes backslashes (`421/421` contract suites PASS). `scripts/lib/host.shs` provides `host_cpu_brand` and `host_rosetta_translated` (0 regressed across 2,805+ scripts in `check-shs-host-constructs.shs`).
- **Rust seed MIR callee-walk memoization (PR #22871, `b1710fa4853a`):** Commit `939746de853` introduced unmemoized / backtracking exponential callee walks in `stored_array_copy.rs` (`body_param_reaches_external_sink`) and `lowering_core.rs` (`array_param_is_written_in_body`, `callee_touches_reaching_global_or_opaque`, `callee_may_mutate_in_place`), causing 300s Stage-2 timeouts (`compiled=158 failed=1902`) on `exported_type_visibility_v1.spl`, `param_effects/infer.spl`, and `interpreter_calls.spl`. PR #22871 adds `external_sink_cache` + `seen` min-depth pruning, `clean` sets (with unified UFCS active-cycle `return true`), and removes `visited.remove(callee)` (caching `false` for all `visited` nodes only at `depth == 0 && !hit`), restoring 8-core Stage-2 throughput (`seed_callee_keep_and_param_alias` 4/4, `scv_cold_init_dict_copy_count` 5/5). Also note PR #22865 (`1e0f4145c8e4`) fixed missing `has_type_: false` in `returned_struct_free_objects_v1.spl:248` (`E_ATTR_REQUIRED_UNINIT`, resealed `compiler_mir` `2.298.0`).
- **Withdrawn RC binaries (`rc-1.0.0-rc.90`, `rc-1.0.0-rc.91`):** Marked `[WITHDRAWN]` (slow programs / high memory from value-struct copying); do not use for new work. Use `rc-1.0.0-rc.86` (or `rc-1.0.0-rc.92` once `phase-ladder.yml` `53025076329` finishes publishing).
- **HIR-cache reload tradeoff on 64 GiB Windows hosts:** With `SIMPLE_FILE_WORKER_BATCH=4`, each fresh `fork-m*` reloads the growing HIR cache (~170+ modules) just to compile 4 files, degrading throughput from ~45s/fork to ~90s/fork (projected 10–15h). When host RAM headroom permits (e.g., 40+ GiB free), `SIMPLE_FILE_WORKER_BATCH=32` under `THREADS=1` and `10 GiB` budget eliminates most reload overhead while staying strict `file -> obj`.
