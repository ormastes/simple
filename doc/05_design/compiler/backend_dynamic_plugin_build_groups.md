# Backend Dynamic Plugins as Build Groups + Stdlib Static Archive

**Status:** plan, 2026-10-27. **Branch:** `work/backend-dylib-plan` (from `release/1.0.0`).
**Directive:** every backend except the host backend is a dynamic library loaded at
runtime, each built as its own build group; bootstrap default = host backend only,
no slowdown, no effect on a running phase-3/stage3. Toolchain clang+lld only
(Windows: llvm-mingw UCRT). No `Any` outside `unsafe`, no inheritance, generics `<>`.

## 1. Verified starting point (file:line, this worktree)

| Fact | Where |
|---|---|
| v1 ABI: entry `"simple_backend_plugin_v1"`, `simple_backend_descriptor_v1` {identity, version, build_id, mir_abi_digest, roles, caps, targets_wire, vtable}, 6-fn vtable | `src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h:10,53-69` |
| Loader done: stage copy + sha256 + `load_checked` lease | `backend_plugin/dynamic_loader.spl:58,71,75,134` |
| `load_backend` branches on `has_plugin_path` → `load_dynamic_backend_v1` → `DynamicBackendAdapter` | `backend_plugin/loader.spl:40-93` (`:76`) |
| Descriptor is a **local projection** "until descriptor metadata is returned in v2" | `loader.spl:53-64` |
| C bridge (LoadLibraryW/dlopen, boxed `[u8]` wire) | `src/runtime/runtime_backend_plugin.c:23,27` |
| **No provider exports the symbol; only callers of `load_backend(` are `loader.spl` and `session_authority_v2.spl`** — nothing production passes `plugin_path` | grep, `backend_plugin/*.spl` |
| Static link: 12 ports (llvm-lib, c, wasm, native, hip, opencl, vulkan, lean, byl, vhdl, irtc, lua) | `src/plugins/backend_registry/full_static_backend_ports.spl:6-17,29-70` |
| CUDA already has the "emptied table" pattern: `selected_cuda_backend_table_v1() -> []`, mode `"dynamic"` | `src/compositions/cuda_dynamic/plugins/backend_registry/selected_cuda_backend.spl` (vs static `src/plugins/backend_registry/selected_cuda_backend.spl:9-13`) |
| Bootstrap selects composition root from `src/compiler/simple.sdn:5-8 compiler_backends.cuda.placement`; K1 policy roots `kernel_llvm{,_cranelift}` | `scripts/bootstrap/bootstrap-from-scratch.sh:861,1755-1772,1856-1862`; `scripts/bootstrap/lib/managed-cuda-selection.shs:1-25` |
| Build config entry: `targets.sdn` (root; `build.sdn` wins if present), kinds `binary|library|shared|test`, **no include/group directive** (parser handles `target` blocks only) | `src/app/build/targets/build_targets.spl:73-77,291`; `targets_cli.spl:72-80` |
| Executor maps `library`→`--emit-archive` (`.a`), `shared`→`--emit-shared`; a `shared` target already exists (`//provider:provider_cli_native`) | `target_executor.spl:82,106-121`; `targets.sdn:17-20`; `native_build_main.spl:285-286` |
| GPU **runtime** provider slots (`SIMPLE_{CUDA,VULKAN,METAL}_PROVIDER_PATH` + `_SHA256`) live in `runtime_dynload.c`, not `runtime_native.c:2722` (that line is `SIMPLE_GUI_HTML_PROVIDER_PATH`) | `src/runtime/runtime_dynload.c:84-95`; `doc/05_design/gpu_dynamic_backend_provider.md` |
| No stdlib archive, no cpu-tier axis anywhere under `src/app/build`, `src/app/cli`, `scripts/build` | grep (0 hits) |

## 2. Design

### 2.1 Provider entry shim + descriptor v2
- One shared C boundary file `backend_plugin/abi/provider_entry_v1.c` (compiled into every
  provider dylib) owns the static `simple_backend_descriptor_v1` + vtable and forwards the six
  vtable calls to six `--no-mangle` Simple functions `spl_provider_{open_session,compile_module,
  finalize_object,diagnostics,close_session,release_buffer}_v1`. Its Simple twin
  `backend_plugin/provider_shim.spl` implements them generically over `BackendPortV1`
  (`backend_port.spl:69`): `provider_shim_bind<P>(port: BackendPortV1, identity: text, targets: [text])`.
- Per backend: `src/plugins/backend_<name>/provider_entry.spl` (≈10 lines: bind the existing
  `<name>_backend_port_v1()`; the `_desc` capability list becomes `capabilities`).
- **Descriptor v2 = wire, not a new struct.** Add to `runtime_backend_plugin.c` a
  `spl_backend_plugin_descriptor_v1(handle) -> [u8]` that serialises the *foreign* descriptor
  (SBP1 envelope); `loader.spl:53-64` decodes it into `BackendPluginDescriptorV1` and the local
  projection is deleted. Admission (`admission.spl:12`) then checks provider `mir_abi_digest`
  and `targets_wire` against the request — closing the "until v2" gap without bumping the C ABI.

#### Compiler input for a functional provider

The current Windows bridge loads the provider DLL and validates its actual
role bits, capability bits, and MIR digest before opening a session.
`provider_entry_v1.c` is useful for testing export resolution and rejection
because its descriptor advertises zero compiler roles. Build admission for a
real provider requires both that native descriptor check and a successful
compile through the DLL.

The bridge currently passes the output of `serialize_mir_module` to the DLL.
That representation covers functions, collection explanations, and enum
declarations. A provider reconstructing MIR also needs statics, constants,
type definitions, and every codegen-relevant instruction field. Callable
origin distinguishes source, runtime, and foreign symbols. Debug/XRay builds
also need source positions and the module's ring configuration. The cold
runtime MIR artifact shows how to bound payload sizes and order symbol
records. It provides validation and fingerprints for an existing module.

Keep the existing ABI entry point and bind the portable MIR schema to a
distinct MIR digest. Implement and verify the encoder and decoder together
before the compiler advertises that digest. A provider must reject malformed,
unsupported, or trailing records before running codegen and reconstruct
symbol references within the same admitted module. Keep the existing
transport working for its current callers while a provider explicitly opts
into the portable schema.

The C provider is the first end-to-end acceptance case. Round-trip a module
that reads a static initialized from a constant, uses a declared type, and
calls a runtime function. Compile the decoded module through the C provider
DLL, link the emitted C, and verify stdout and exit status. Exercise debug
source positions and XRay configuration in the round-trip case. The same
builder and loader must then verify each requested Windows backend in both
P4 variants.

### 2.2 Build groups via Simple's build config (targets.sdn)
- Add two parser directives to `build_targets.spl` (fail-closed, new error codes
  `include-missing`, `include-cycle`, `unknown-group-member`, `duplicate-group`) — **as landed in PR1**:
  `include: <path>` (relative to the *including file*, `\` normalised to `/`, `.`/`..` collapsed,
  include-once so a diamond is read once, cycles refused by name) and
  `group <name>:` with `default: true|false` and `members: <labels>` (use the inline list form:
  child-line form cannot hold `//pkg:name` labels yet). Labels stay one flat namespace so
  `depends:` keeps working. `default_group_targets` / `group_targets` select; a file with no group
  keeps the old "all targets" meaning. `targets_cli.spl` `target-group <name>` is a follow-up.
- Root `targets.sdn` only *references* sub-configs and declares `group host: default: true` =
  `//compiler:*` (today's binaries). Nothing in `host` depends on a plugin target, so a default
  build/bootstrap never parses a provider's entry closure or links a provider.
- Sub-configs (each is one build group):
  `config/build/backend_plugins.sdn` — one `kind: shared` target per backend
  (`//backend:c`, `//backend:wasm`, `//backend:cuda`, `//backend:vulkan`, `//backend:hip`,
  `//backend:opencl`, `//backend:lua`, `//backend:lean`, `//backend:vhdl`), entry
  `src/plugins/backend_<n>/provider_entry.spl`, output
  `build/backends/<triple>/backend_<n>-<triple>-v1.<dll|so|dylib>`.
  `config/build/backend_llvm_cross/<triple>.sdn` — one `shared` target per LLVM triple
  (`//backend:llvm-<triple>`, entry `src/plugins/backend_llvm_lib/cross/provider_entry_<triple>.spl`,
  `targets_wire=[triple]`, flags from `llvm_cross_target.spl`), each file included from
  `backend_plugins.sdn`.
  `config/build/stdlib_static.sdn` + `scripts/build/build-stdlib-static.shs` — §2.5.
  `config/build/cpu_tiers.sdn` is the sibling SIMD lane's include on the same entry point; its doc
  (`C:/dev/wt-simdtier/.../cpu_tier_multibuild.md`) was absent at planning time, so this plan
  keeps `cpu_tier` a plain string axis (`host` default) in names, sidecars and cache keys only.

### 2.3 Registry: resolve by plugin_path, static tables emptied
- Generalise the CUDA pattern: `src/compositions/backends_dynamic/plugins/backend_registry/
  full_static_backend_ports.spl` exports the **same pub names** with the host port only (table
  `[llvm-lib]`); `selected_cuda_backend.spl` = the existing dynamic overlay. `simple.sdn`
  `compiler_backends:` grows `placement: dynamic` for every non-host backend; bootstrap's
  existing selection code (`bootstrap-from-scratch.sh:1755-1829`) is extended to that one extra
  root and no other script changes. A running stage3 is unaffected: it compiled the snapshot it
  captured (`bootstrap_cuda_source_snapshot_require`).
- Fallback wiring: when `select_static_backend_v1` (`static_backend_registry.spl:161`) misses,
  the driver calls new `backend_plugin/plugin_search.spl::resolve_backend_plugin_path(name,
  triple, host) -> Result<text, PluginSearchError>` and then `load_backend(request with
  plugin_path)`. Search order: `SIMPLE_BACKEND_PLUGIN_PATH` → `<exe_dir>/../lib/simple/backends/<triple>/`
  → `~/.simple/backends/<semver>/<triple>/`. Exact file name only, no globbing.

### 2.4 Version/ABI admission (owned by the sibling lib-versioning lane)
- Artifact names: `backend_<name>-<triple>-v<abi>.<dll|so|dylib>`,
  `libsimple_std-<semver>-<triple>-<tier>.a`. Every artifact ships a sidecar `<artifact>.lib.sdn`
  with `name, semver, abi_major, abi_minor, iface_digest, producer, triple, cpu_tier, sha256`;
  producers (`--emit-shared`/`--emit-archive` via the target executor) emit it.
- Admission is pure Simple in `src/compiler/80.driver/libver/`:
  `fn libver_admit(sidecar_text: text, host: LibHostReq) -> LibAdmit` with an enum refusal
  reason. **Our call sites:** `dynamic_loader.spl:134 load_dynamic_backend_plugin_lease` calls it
  *before* the staged copy/`load_checked`/entry-symbol resolve and compares the staged sha256 to
  `sidecar.sha256`; the stdlib link step (§2.5) calls it at link time. No `--force` bypass.

### 2.5 Stdlib static archive (own build group)
- `config/build/stdlib_static.sdn`: `//std:libsimple_std` `kind: library`, entry
  `src/lib/std_archive_root.spl` (imports the std closure), output
  `build/std/<triple>/<tier>/libsimple_std-<semver>-<triple>-<tier>.a` + sidecar. Built by the
  executor's existing `--emit-archive` path (`target_executor.spl:82,118`); PR verifies it runs
  `llvm-ar` (never `ar`/MSVC `lib`). `scripts/build/build-stdlib-static.shs` is the thin wrapper
  (`bin/simple build target //std:libsimple_std --triple --tier`) used by CI/bootstrap Stage 4.
- Cache key = `iface_digest(src/lib closure)` ⊕ `native_build_cache_scope_key` producer identity
  ⊕ triple ⊕ tier; directory-partitioned like `build/bootstrap/native_cache/<lane>/`.
- Consumer: `native-build --std-archive <path>|auto`. With a libver-admitted archive whose
  `iface_digest` equals the current `src/lib` digest, the driver drops std units from the compile
  set and appends the `.a` to the link; otherwise it compiles std as today and says why.

### 2.6 GPU runtime provider slot: **keep separate, share admission + naming**
`runtime_dynload.c:84-95` is an *execution* ABI (`SimpleGpuProviderAbiV1`: process-wide pinned
slot, consumed by every compiled app at run time, kernel dispatch), while v1 is a *compiler
session* ABI (lease per `BackendSession`, MIR in / object out). Unifying would make every app
runtime depend on the compiler descriptor wire and vice versa, and the GPU slot's `/proc/self/fd`
re-open hardening has no analogue in a compiler lease. Decision: two ABIs, **one** sidecar
format, **one** `libver_admit`, **one** search-path resolver (`plugin_search.spl` reused by a
Simple twin of the env-path lookup). Re-evaluate only if a GPU *codegen* provider ever needs the
runtime handle.

### 2.7 Bootstrap non-interference (hard constraints)
Default group host-only; no `depends:` edge from `//compiler:*` into any new target; new
sub-configs add parse work of a few KB only; no file under `src/plugins/backend_registry/` or
`scripts/bootstrap/` changes before PR7; nothing touches `C:/dev/p3new` or `src/runtime/providers/vector`.

## 3. Specs (modern SSpec, manual-first; see `doc/07_guide/infra/sspec_antipatterns.md`)
Each spec has a user-voice module docstring (Purpose/Operator workflow/Troubleshooting),
`# @manual_section:`, outcome-named `it`, `# @req REQ-BACKEND-DYN-00n`, and `step("...")` lines
(pattern: `test/01_unit/app/arch_check_spec.spl:32-58`).
- **PR1 e2e on `backend_c`** — chosen over wasm: C emits source (`emit-source`, target `*`,
  `full_static_backend_ports.spl:33-35`), so the provider dylib needs only pure-Simple codegen +
  runtime core, and "run the result" is `clang` (already mandatory). WASM would require a wasm32
  object pipeline *and* a wasm runtime to execute (`wasmtime.h` is absent on this host; see the
  C-runtime guard's `scv_wasm_shim.c` SKIP). `test/02_integration/backend_plugin/backend_c_dynamic_provider_spec.spl`:
  build `//backend:c` via the target executor (`--emit-shared`) → `load_backend` with
  `plugin_path` → compile a 3-line program through the session → `clang` the emitted C → run,
  expect exit 0 and stdout `hello`. Red first (no exporter), green after PR1-PR3.
- **Stdlib archive** `test/02_integration/build/stdlib_static_archive_spec.spl`: build
  `//std:libsimple_std`; app `native-build --std-archive auto` links and runs; rebuild shows
  `std units compiled: 0` in `--verbose`; tampered sidecar sha256 → libver refusal named.
- **Config** `test/01_unit/app/build/targets_include_group_spec.spl`: include/group parse,
  missing include, cycle, default group excludes plugin targets.

## 4. Ordered PR list (Haiku-sized; each lands via `work/<topic>` PR; do not batch lint)
Worker rule, verbatim, for every worker: *Kill processes ONLY by a PID you started yourself.
NEVER use taskkill /IM, Stop-Process -Name, or path/command-line matching. NEVER touch any process
whose command line or env contains P3-RUN (SIMPLE_P3_RUN), or anything under C:/dev/p3new.*

| # | Scope | Exact files |
|---|---|---|
| 1 | targets.sdn `include`/`group` directives + CLI `target-group`; unit spec (red→green) | `src/app/build/targets/build_targets.spl`, `targets_cli.spl`, `targets.sdn`, `test/01_unit/app/build/targets_include_group_spec.spl` |
| 2 | Provider shim (C boundary + Simple twin) + `backend_c` entry; `config/build/backend_plugins.sdn` with only `//backend:c` | `backend_plugin/abi/provider_entry_v1.c`, `backend_plugin/provider_shim.spl`, `src/plugins/backend_c/provider_entry.spl`, `config/build/backend_plugins.sdn` |
| 3 | Descriptor v2 wire; delete loader projection; admission checks it; e2e spec goes green | `src/runtime/runtime_backend_plugin.c`, `backend_plugin/loader.spl:53-64`, `admission.spl`, `test/02_integration/backend_plugin/backend_c_dynamic_provider_spec.spl` |
| 4 | Search path + libver call sites (consumes sibling lane's `libver_admit`) + sidecar emission in executor | `backend_plugin/plugin_search.spl`, `dynamic_loader.spl:134`, `src/app/build/targets/target_executor.spl` |
| 5 | Remaining 8 provider entries + targets (one PR per 2-3 backends: wasm/lua/lean; vhdl/opencl/hip; cuda/vulkan) | `src/plugins/backend_<n>/provider_entry.spl`, `config/build/backend_plugins.sdn` |
| 6 | Cross LLVM providers: per-triple sub-configs + entries (start x86_64-linux, aarch64-linux, riscv64-linux) | `config/build/backend_llvm_cross/<triple>.sdn`, `src/plugins/backend_llvm_lib/cross/provider_entry_<triple>.spl` |
| 7 | `backends_dynamic` composition (host-only static table) + `simple.sdn placement: dynamic` + bootstrap root selection; driver fallback to `plugin_search` | `src/compositions/backends_dynamic/plugins/backend_registry/*.spl`, `src/compiler/simple.sdn`, `scripts/bootstrap/bootstrap-from-scratch.sh:1755-1829`, driver caller of `select_static_backend_v1` (locate by grep in `80.driver`) |
| 8 | Stdlib archive group: root module, sub-config, wrapper script, sidecar, `--std-archive` consumer + spec | `src/lib/std_archive_root.spl`, `config/build/stdlib_static.sdn`, `scripts/build/build-stdlib-static.shs`, `src/app/cli/native_build_main.spl`, `native_build_output_plan.spl`, `test/02_integration/build/stdlib_static_archive_spec.spl` |
| 9 | Docs/wiki: update `versioned_codegen_backend_plugin.md`, `backend_layer_artifact_matrix.md`, feature_expert skill | `doc/05_design/*.md`, `doc/00_llm_process/feature_expert/backend_plugin/skill.md` |

Open items to record as todos, not NOTEs: `--emit-archive` archiver identity (must be `llvm-ar`);
whether `--no-mangle` already gives C-ABI symbol export on Windows PE (`__declspec(dllexport)`
is in the C shim, so Simple symbols need only be visible to it); cpu_tiers.sdn alignment once the
SIMD doc lands.

## 5. Essential composition for the Phase 3 bootstrap binary (2026-11-15)

Inventory (full-CLI HIR order of a real build, 3,155 modules): `plugins.backend_*`
other than the registry 49, `plugins.backend_registry` 3, non-x86 native isel/encode
(`isel_aarch64/riscv32/riscv64`, `encode_aarch64/riscv32/riscv64`, `riscv_encoding`) 7,
Wasm/Byl/IrTc/hwir-to-VHDL adapters 4. About 63 modules are removable by this
composition (`compiler.backend.*` total 215; LLVM 21 and Cranelift stay). The seam is
`app.cli.bootstrap_backend_installer`, imported only by `bootstrap_main.spl` and
`compile_targets.spl`; the full variant names `plugins.backend_registry.full_static_backend_registry`,
the essential variant (`src/app/cli/bootstrap_essential_backend_installer.spl`) does not.

Wiring (2026-11-15, no script change): the Stage 2/3 command passes exactly six
`--source` roots and the focused native-build path refuses a seventh
(`doc/08_tracking/bug/focused_bootstrap_six_source_roots_2026-10-24.md`), so there is no
separate essential root. Each kernel root re-exports the essential installer at
`src/compositions/kernel_llvm{,_cranelift}/app/cli/bootstrap_backend_installer.spl`; the
kernel root precedes `src/app` (first root wins). `bootstrap-from-scratch.sh` Stage 4
passes no kernel root and keeps the full variant; the managed Phase 4 lanes
(`build-phase4-direct-product.shs`, `bootstrap-phase4-grouped.shs`) pass one, so the
essential request policy returns no restriction once a full static table is installed
(`full_static_backend_table_installed_v1`; the full CLI installs it before dispatch).

VHDL is not a `BackendPort` (it lowers HIR -> HWIR inside the driver), so it has its own
install-once slot `compiler.driver.driver_vhdl_lane` (modelled on `static_jit_lane.spl`):
`driver_aot_pipeline` (`--backend=vhdl`), `compile_vhdl_only` and the public `aot_vhdl_file`
dispatch through it; `driver.spl` no longer re-exports `driver_riscv_gen2_product` (its only
callers, `vhdl_compile_entry.spl` and one spec, import it directly). The full registry and
`vhdl_compile_entry.spl` install the lane via
`plugins.backend_vhdl.driver.driver_vhdl_lane_install`. Static import-graph estimate for
`bootstrap_main.spl` under the Stage 3 roots: 1,703 -> ~1,555 modules, no `plugins.*` and no
`compiler.mir.hwir` left (about 20 MB of 147.5 MB Stage 3 objects).

A request for a non-linked backend answers `PLUG-E-NOTFOUND: backend 'X' not linked ...`;
a plugin path answers `PLUG-E-UNSUPPORTED` (no provider exports `simple_backend_plugin_v1`).

NOT done: the P-static backends are not yet built as dynlib plugins (PR2-3 above); the
native Phase 3 module count / memory measurement awaits a Stage 2 built from this change.

Phase 3 script alignment (`2026-11-16`): `p3-entry-groups.shs`, `p3-selfbuild-stage3.shs`,
`p3-targeted-stage2-build.shs`, and `src/app/cli/p3_groups/group_{5,6,7}.spl` now default to
the four essential roots (`kernel_llvm_cranelift`, `compiler`, `app`, `lib` — omitting
`cuda_static` and `src/plugins`) and strip non-essential backend imports (`byl_backend`,
`gpu_*`, `hwir_to_vhdl`, `irtc_codegen_adapter`, `native.mod`, `verification_codegen_types`,
`wasm_codegen_adapter`, `driver_compile_vhdl_util`, `plugins.backend_*`) from the divided-lib
groups unless `P3G_FULL_BACKENDS=1` / `P3_SELFBUILD_FULL_BACKENDS=1` / `P3_FULL_BACKENDS=1` is set.
`p3-entry-groups.shs` also defaults `P3G_MEASURE` empty (built-in PowerShell process-tree RSS/limit
monitor) and `P3G_GO_TO_END_GROUPS=1` to collect all group failures in a single sweep.

## 6. Non-backend families in the full-CLI closure (owner: "link non-essential as dynload, load on first use")

Counts from the full-CLI HIR order (3,155 modules); edge = the CLI import that pulls the family in.

| Family | Modules | Edge | Class |
|---|---|---|---|
| `plugins.backend_*` (non-registry) | 49 (+3 registry) | `_CliMain/main_and_help.spl:64` -> `full_static_backend_registry`; `p3_groups/group_6.spl:20` (vulkan), `group_7.spl:20` (cuda) | lazy dynload (backend plugin ABI) |
| `lib.gc_async_mut.gpu.browser_engine` | 50 | transitive (GPU/UI libs) | lazy dynload / separate app |
| `lib.*.gpu.engine2d` | 74+13+9 | `app/io/feature_registry.spl:12` (sffi_vulkan) | lazy dynload (GPU provider slot, sec 2.6) |
| `app.traceability` + `lib.common.traceability` | 16+12 | `main_and_help.spl:33` (`use lazy`, still counted in HIR closure) | lazy dynload |
| `app.t32_cli`, `app.mcp_t32`, `app.cmm_lsp` | 10+14+10 | `main_and_help.spl:53` | separate app binary |
| `app.office`, `app.devhub`, `app.editor`, `app.ide`, `app.ui` | 78, 57, 27, 19, 27 | `main_and_help.spl` | separate app binary |
| `os.compositor`, `lib.scv` | 22, 30 | transitive | lazy dynload |
| `app.mcp`, `app.test_runner` | 14, 7 | `main_and_help.spl` | separate app binary (MCP already has `main_lazy_*`) |
| `compiler.backend` LLVM/Cranelift, driver, parser, std core | essential | | essential |

Plan delta: `kernel_pluggable_partition.md` already makes the dynamic loader K0 and
everything else P-dyn, so the target matches; the plan names no migration file
(`kernel_plugin_migration_plan.md` does not exist; this section stands in). Where it
differs: (a) `use lazy` defers execution, not HIR membership, so those modules still cost
build memory; (b) no provider yet exports `simple_backend_plugin_v1`, so no family can be
lazily loaded today; (c) non-backend apps are not covered by the plugin ABI and need
separate binaries via `library_unit_link_v1` (planning only, unwired). The lazy-load seam
is therefore blocked on PR2-3 (first provider), which this change does not attempt.

## 7. Status audit (2026-11-16, origin/release/1.0.0 `00a5a1d3401`)

Owner directive: "simple compiler should link non-essential as dynload, not loaded until needed."

| Item | State | Evidence |
|---|---|---|
| Static/dynamic split design | done (this doc); no separate `backends_essential` root exists, "essential" = kernel roots re-exporting the essential installer (sec 5) | `src/compositions/kernel_llvm_cranelift/app/cli/bootstrap_backend_installer.spl:1-7` |
| Essential static set | LLVM + Cranelift + Interpreter (`KernelLinked`), Cranelift JIT lane | `src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl:26-36,45-48` |
| Bootstrap entry pulls plugins | no: static import closure of `app.cli.bootstrap_main` contains 0 `plugins.*` modules (approx. 1,230 modules by import grep; the real 1,542 also counts grouped/transitive roots) | scratch import-graph walk, see below |
| Load trigger | lazy by construction: dynamic load only runs when a request carries `plugin_path` | `backend_plugin/loader.spl:40-47` (`load_dynamic_backend_plugin_lease`) |
| Load actually reachable | no: essential composition refuses a plugin path (`PLUG-E-UNSUPPORTED`) because no provider exports `simple_backend_plugin_v1` | `src/app/cli/bootstrap_essential_backend_request.spl:24-27` |
| Provider shim / provider entries (PR2) | not started: no `provider_shim.spl`, no `abi/provider_entry_v1.c`, no `src/plugins/backend_*/provider_entry.spl` | `git ls-files` |
| Descriptor v2, `plugin_search.spl`, `libver` call site (PR3/4) | not started | `git grep plugin_search` = 0 in `src/compiler` |
| Build groups (PR1), stdlib static group | done: `include:`/`group`, `config/build/backends_{c,cuda,rocm,vhdl,vulkan}.sdn`, `stdlib_static.sdn` | `targets.sdn:23-33` |
| `backends_dynamic` composition, `placement: dynamic` (PR7) | not started; `simple.sdn` still `placement: static` | `src/compiler/simple.sdn:8` |
| Full CLI | still links the full registry eagerly: `install_full_static_backends_for_k1_policy_v1` | `src/app/cli/_CliMain/main_and_help.spl:65,324`; `p3_groups/group_7.spl:20` |

Closure composition of `bootstrap_main` (approx. import-graph count, 1,234 modules): `compiler.driver` 245 (of which `cache` 78, `driver_build` 30, `smf` 14), `compiler.backend` 113 (`linker` 22, `backend_plugin` 10), `compiler.mir` 102, `compiler.common` 90, frontend 79, semantics 71, hir 67, `std.nogc_sync_mut.io` 47, `mir_opt` 45, `std.scv` 25. Non-essential-but-static candidates, largest first: driver cache/incremental/SMF publication (about 120), `std.scv` (25), `compiler.backend.linker` alternates (up to 22), VHDL driver lane slot, wasm shim contract (3).

Why no code step in this change: the only lazy seam (PR2-3, first provider exporting the v1 entry) needs a native-built dylib to validate, and wiring `plugin_search` (PR4/7) would add a caller to the bootstrap closure with nothing loadable behind it. Both are refused here rather than forced.

Next, in order: (1) PR2 provider shim + `backend_c` entry, validated by one native `--emit-shared` build; (2) PR3 descriptor v2 + e2e `backend_c_dynamic_provider_spec`; (3) PR7 `backends_dynamic` composition and `plugin_search` fallback, after which the full CLI stops installing the 12 static ports eagerly. Then split `compiler.driver.cache` / SMF publication behind the same lazy seam.

## 8. Host-only composition gate, `backends_host_only` overlay, and `--backend-plugin` admission (2026-11-18)

Reconciliation with the Phase-3-first master plan (`doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md`, slice `C1` / `W1`):

1. **`SIMPLE_BACKEND_COMPOSITION=host-only|full` selector (`static_backend_registry.spl`):**
   - `selected_backend_composition_mode_v1()` reads `SIMPLE_BACKEND_COMPOSITION` (`host-only` or `full`), defaulting to `"host-only"` when `SIMPLE_BOOTSTRAP_STAGE3=1` and `"full"` otherwise, and records `(composition_mode, k1_policy, optional_static_backends_installed)` in a structured composition receipt.
   - Under `"host-only"`, `src/plugins/backend_registry/full_static_backend_registry.spl` and `src/app/cli/bootstrap_backend_installer.spl` install only the selected K1 host table (`llvm` / `cranelift`) plus `install_cuda_backend_mode_v1("disabled")`, skipping registration of the 12 optional GPU/VHDL/Wasm static ports.
2. **`src/compositions/backends_host_only` source overlay:**
   - `src/compositions/backends_host_only/plugins/backend_registry/full_static_backend_registry.spl` exports the same public installer symbols without importing `plugins.backend_*` or VHDL/HWIR driver lanes.
   - Passing `--source src/compositions/backends_host_only` before `src/plugins` physically excludes optional backend implementations from `--entry-closure` even for worker entrypoints (`native_build_worker.spl`) that import `full_static_backend_registry`.
3. **Explicit `--backend-plugin` admission in essential/host-only builds (`bootstrap_essential_backend_request.spl`):**
   - Updates §5 and §7's earlier `PLUG-E-UNSUPPORTED` stub: when an operator passes an explicit non-empty `plugin_path` (`--backend-plugin=PATH`), `bootstrap_essential_backend_request.spl` constructs and admits a `BackendPluginRequestV1` through `load_backend` so the admitted host-only Phase-3 compiler can qualify an external `simple_backend_plugin_v1` debug provider (`W3` / `G-DYN-ONE`) without statically linking `plugins.backend_*`.
   - Requests for non-linked backend names without `--backend-plugin` continue to fail closed with `PLUG-E-NOTFOUND`, and missing/incompatible plugin files fail closed in `dynamic_loader.spl` with no silent static fallback.
4. **Static `BackendSession` parameter parity (`StaticBackendCodegenV1`):**
   - `StaticBackendCodegenV1` projects normalized optimization (`o0..o3`) and `target_cpu` from `CompileOptions` into `CodegenParamsV1` (replacing hardcoded `"configured"`) and aligns `supports_target` normalized architecture/triple checks with `BackendSession` (`session.spl`).

Status (2026-11-18): `C1` source and unit specs (`test/01_unit/compiler/backend/host_only_composition_static_parity_spec.spl`, `test/01_unit/compiler/backend/backend_port_negotiate_spec.spl`) are `in-progress / unit-verified`; native `G-STATIC-HOST`, `G-P3-HOST`, and `G-DYN-ONE` execution gates remain pending.

## 9. Unified .shs Bootstrap, P3 Host-Static Spy-Debug, and P4 Debug-Spy-First -> Release Per-Platform Implementation Plan (2026-11-29)

This section updates §§1–8 with the authoritative phased execution sequence, a unified POSIX `#!/bin/sh` `.shs` bootstrap script (`scripts/bootstrap/build-phase3-phase4.shs`), and the complete per-platform missing-implementation matrix across Common, Windows, macOS, Linux, BSD, and SimpleOS.

### 9.1 Target Phased Order & Unified `.shs` Script (`scripts/bootstrap/build-phase3-phase4.shs`)

1. **Unified portable `.shs` script (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Replace the bash-coupled `scripts/bootstrap/build-phase3-phase4.sh` (`#!/usr/bin/env bash`, GNU `cp -a --reflink=auto`, `realpath -m`) and Windows batch driver `scripts/bootstrap/build-phase3-phase4.bat` with one POSIX `#!/bin/sh` (`set -eu`) `.shs` entrypoint runnable across Windows (Git-Bash / MSYS2 / `shs` runner), macOS, Linux, FreeBSD/OpenBSD/NetBSD, and SimpleOS.
   - Retain thin forwarding wrappers at `scripts/bootstrap/build-phase3-phase4.sh` (POSIX `exec sh "$(dirname "$0")/build-phase3-phase4.shs" "$@"`) and `scripts/bootstrap/build-phase3-phase4.bat` (locates Git-Bash/MSYS2 `sh.exe`/`bash.exe` and forwards to `build-phase3-phase4.shs --win-config=%WIN_CFG% %*`), and reseal all entries in `config/check/bootstrap_protected_scripts.sdn` (`syntax_shell: sh` for `.shs`/`.sh`, `bat` for `.bat`).
   - Source `scripts/bootstrap/stage3-native-host-link-policy.shs` (removing its `${BASH_SOURCE:-}` preference branch once unified, relying strictly on `STAGE3_POLICY_SDN` / `STAGE3_POLICY_ROOT` / `$0`).

2. **Phase 3 (`P3a` -> `P3b`): Host Main Static-Lib CPU Backend + Spy Debug Mode ONLY (`G-P3-HOST-SPY`):**
   - **Invariant:** Phase 3 compiles and links **only** the host's main CPU backend statically into a single binary (`native_host_match = true`, `--mode one-binary`, `libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only` before `src/plugins`, zero optional `src/plugins/backend_*` static link, zero extra non-host `dynlib`s).
   - **Spy Debug ONLY:** Every `P3a` and `P3b` compiler build passes `--profile=dev --debug --no-strip --xray` (host-routed through `XraySpyV1` / `BmSpyDrainV1`), replacing the current `build-phase3-phase4.sh` behavior that omits `--profile=dev --debug --no-strip --xray` and defaults `LINK_MODE` to `dynlib` (`dynload`).
   - **Gate `G-P3-HOST-SPY`:** Self-hosted `P3a` -> `P3b` equivalence + bounded `Hello` execution (`test/04_smoke/bootstrap_hello_world.spl`) + non-empty `XraySpyV1` / `BmSpyDrainV1` edge smoke (`entry`/`exit` count > 0 on a 3-fn fixture).

3. **Phase 4a (`P4a`, FIRST in Phase 4): Debug `simple-debug` + Debug Spy Backend `dynlib`s + Sanity (`G-P4A-DYN-SPY-SANITY`):**
   - **Step 4a.1 (CLI + core `dynlib`s):** Build `simple-debug` CLI and core runtime/compiler `dynlib`s with `--profile=dev --debug --no-strip --xray --mode dynload --source src/compositions/backends_host_only` (removing `--source src/plugins` so optional backends are never statically linked).
   - **Step 4a.2 (All supported non-host CPU & optional backend debug spy `dynlib`s):** Build every host-supported optional and cross-CPU backend (`backends_c`, `backends_wasm`, `backends_vhdl`, `backends_vulkan`, `backends_cuda`, `backends_rocm`, and cross CPU targets in `config/build/cross_targets.sdn` / `backend_llvm_cross`) via `--emit-shared --profile=dev --debug --no-strip --xray`, emitting `libbackend_<name>-<host_triple>-v1-debug.<dll|dylib|so>` plus `<artifact>.provider.sdn` and `<artifact>.lib.sdn`.
   - **Gate `G-P4A-DYN-SPY-SANITY`:** For every host-supported debug backend `dynlib`, `simple-debug` must:
     1. Load the plugin via `--backend-plugin=<path>` (`load_backend` -> `load_dynamic_backend_v1`), verifying the `SBP1` foreign descriptor wire + `SPL-PROVIDER-ABI-001` admission (`provider_gate.spl`);
     2. Compile a minimal 3-fn fixture and validate emitted target artifacts (C source/object, WAT/Wasm, VHDL RTL, SPIR-V/PTX/HIP kernel, or cross-ISA ELF/Mach-O/PE object);
     3. Drain `XraySpyV1` (or `BmSpyDrainV1` on SimpleOS) across the loaded plugin's DSO/DLL image and assert non-empty `Entry`/`Exit` trace events.
   - **Hard Stop Rule:** Any mandatory platform/backend failure in `P4a` **blocks `P4b` immediately**. Currently `build-phase3-phase4.sh:634-755` builds Release *before* Debug and passes `--source src/plugins`; reversing to `P4a` -> `P4b` and removing `--source src/plugins` is mandatory.

4. **Phase 4b (`P4b`, SECOND in Phase 4, gated on `G-P4A-DYN-SPY-SANITY` PASS): Release CLI + Release Core/Backend `dynlib`s + Stage-5 Tools (`G-P4B-RELEASE-DYN`):**
   - **Step 4b.1 (Release CLI + Stage-5 essentials):** Build `simple` Release CLI (`--profile=prod --release --strip --mode dynload --source src/compositions/backends_host_only`, zero `--xray` sleds, zero `src/plugins`) and Stage-5 essential tools (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`).
   - **Step 4b.2 (Release backend `dynlib`s):** Build every host-supported non-host CPU & optional backend with `--emit-shared --profile=prod --release --strip`, emitting `libbackend_<name>-<host_triple>-v1.<dll|dylib|so>` plus `<artifact>.provider.sdn` and `<artifact>.lib.sdn`.
   - **Gate `G-P4B-RELEASE-DYN`:** Release `--backend-plugin` parity check across the 3-fn fixture, zero `--xray` symbols/sections in release artifacts, and `SPL-PROVIDER-ABI-001` + `libver_admit` acceptance.

### 9.2 Per-Platform Missing Implementation Table

All file paths and symbols below are verified against the active tree in this worktree.

| Platform | P3 Host Static + Spy Debug Missing | P4a Debug Spy Backend Dynlibs & Sanity Missing | P4b Release Binary & Dynlibs Missing | Unified `.shs` & Policy Missing | Exact Owner Files |
|---|---|---|---|---|---|
| **Common (All)** | `src/compiler/70.backend/backend/native/mod.spl` imports all ISAs (`x86_64`, `aarch64`, `riscv64`, `riscv32`) unconditionally without `@when(arch = ...)` gating. | `driver_xray_llvm_link.spl:33-42` hard-blocks `shared == true` (`XRAY-E-LLVM-IMAGE: LLVM observer supports the main executable only`); `provider_entry_v1.c` returns `SBP_STATUS_UNSUPPORTED`; `provider_shim.spl:17-22` runs `clang` only without Simple `--no-mangle` `spl_provider_*_v1` forwarding; `loader.spl:53-75` builds synthetic descriptors (no `SBP1` foreign wire `spl_backend_plugin_descriptor_v1`); per-backend `provider_entry.spl` & `plugin_search.spl` missing. | `config/build/backends_*.sdn` (`backends_{c,cuda,rocm,vhdl,vulkan}.sdn`) hardcode `build/backends/host/backend_<n>-v1.so`, lack `wasm`/cross targets, and lack `-debug` vs release output naming; `simple.sdn` still lacks `placement: dynamic` + `backends_dynamic` composition fallback. | `build-phase3-phase4.sh` P3 omits `--profile=dev --debug --no-strip --xray` and defaults to `dynlib` (`dynload`); P4 runs Release before Debug and passes `--source src/plugins`; uses `BASH_SOURCE`, `cp -a --reflink=auto`, `realpath -m`. | `src/compiler/70.backend/backend/native/mod.spl`, `src/compiler/80.driver/driver_xray_llvm_link.spl`, `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c`, `src/app/build/targets/provider_shim.spl`, `src/compiler/70.backend/backend_plugin/loader.spl`, `src/runtime/runtime_backend_plugin.c`, `src/plugins/backend_*/provider_entry.spl`, `config/build/backends_*.sdn`, `scripts/bootstrap/build-phase3-phase4.shs`, `config/check/bootstrap_protected_scripts.sdn` |
| **Windows (`x86_64` / `aarch64`, MinGW / MSVC)** | `observer_build_route_v1.spl:30` rejects `aarch64-pc-windows-{gnu,msvc}`; `xray_win_calibrate_tick_hz_v1` (`xray_win_flag_leaf_v1.spl:57,69-78`) calls `rt_perf_rdtsc()` directly (no ARM64 `cntvct_el0` / `QueryPerformanceCounter`); `native/` lacks `pe_coff_writer.spl` (P3 host static must stay `llvm`). | `XrayWinEdgeSourceV1` / `xray_win_flag_leaf_v1.spl` drains a single DLL image ring (`XrayWinDynlibPortV1`), lacking multi-DLL registration for dynamically loaded backend `.dll`s; `provider_gate.spl` & `.provider.sdn` lack `windows_abi: gnu\|msvc` CRT isolation; `backends_*.sdn` hardcodes `.so` instead of `.dll`. | Missing separate `x86_64-pc-windows-gnu` (llvm-mingw UCRT) and `x86_64-pc-windows-msvc` release `.dll` outputs and `.lib` import/PDB rules; missing `aarch64-pc-windows-*` cross/host targets. | `build-phase3-phase4.sh:480` skips `verify_stage3_dynlibs` on `windows`; `build-phase3-phase4.bat` forwards to bash-only `.sh` instead of unified `.shs` + `shs` runner. | `src/lib/common/trace/observer_build_route_v1.spl`, `src/lib/nogc_sync_mut/trace/xray_win_flag_leaf_v1.spl`, `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`, `src/app/build/targets/provider_gate.spl`, `src/app/build/targets/provider_entry.spl`, `scripts/bootstrap/build-phase3-phase4.bat`, `scripts/bootstrap/build-phase3-phase4.shs` |
| **macOS (`arm64` / `x86_64`)** | `xray_llvm_runtime_darwin.c` exists, **but** `observer_build_route_v1.spl:36` rejects `*-apple-darwin` and `XrayBackendV1` (`xray_spy_v1.spl:71-79`) has `.linux(...)` and `.windows(...)` only (lacks `.darwin(...)`); `native/mod.spl` compiles ELF ISAs unconditionally alongside `@when(os = "macos")` Mach-O. | `driver_xray_llvm_link.spl:33` blocks `shared` `.dylib`s; `xray_llvm_runtime_darwin.c` discovers Mach-O `(__DATA,__xray_fn_slots)` at init, needing `_dyld_register_func_for_add_image` hook for `dlopen`ed backend `.dylib`s; `dynamic_loader.spl:72` stages as `provider.dll`; `backends_*.sdn` hardcodes `.so`; debug `.dylib`s need `codesign -s - --force`. | Missing `.dylib` suffix (`libbackend_<name>-<triple>-v1.dylib`) and `codesign -s - --force` post-link in `target_executor.spl` / `provider_shim.spl` for release `.dylib`s. | `build-phase3-phase4.sh:472` signs binaries (`sign_stage_outputs`), while backend plugin target executor has no Mach-O ad-hoc signing step; `.sh` uses non-POSIX bashisms. | `src/lib/common/trace/observer_build_route_v1.spl`, `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`, `src/compiler/80.driver/driver_xray_llvm_link.spl`, `src/runtime/xray/xray_llvm_runtime_darwin.c`, `src/compiler/70.backend/backend_plugin/dynamic_loader.spl`, `src/app/build/targets/target_executor.spl` |
| **Linux (`x86_64` / `aarch64` / `riscv64`, `gnu` / `musl`)** | `observer_build_route_v1.spl:36`, `driver_xray_link.spl:24-28,52`, `driver_xray_llvm_link.spl:39-40,112-116`, and `driver_xray_policy.spl:35-36` exclude `riscv64gc-unknown-linux-gnu` and `*-linux-musl`; `native/mod.spl` imports all `emit_elf_*` ISAs without `@when(arch = ...)`. | `driver_xray_llvm_link.spl:41-42` blocks `shared == true` `.so` plugins; `XrayLinuxEdgeSourceV1` lacks DSO registration for `dlopen`ed debug `.so` spy maps (`xray_llvm_image_linux.c`); `provider_entry_v1.c` / `provider_shim.spl` incomplete. | `backends_*.sdn` lacks `-<triple>-v1.so` target-qualified release outputs and `riscv64` / `musl` cross/host entries in `cross_targets.sdn` / `lib_versioning.sdn`. | `build-phase3-phase4.sh` builds P3 as `dynload` without `--xray`, P4 Release before Debug, and passes `--source src/plugins`; bashisms (`BASH_SOURCE`, `--reflink=auto`, `realpath -m`). | `src/lib/common/trace/observer_build_route_v1.spl`, `src/compiler/80.driver/driver_xray_llvm_link.spl`, `src/compiler/80.driver/driver_xray_link.spl`, `src/compiler/80.driver/driver_xray_policy.spl`, `src/runtime/xray/xray_llvm_image_linux.c`, `src/compiler/70.backend/backend/native/mod.spl` |
| **BSD (`FreeBSD` / `OpenBSD` / `NetBSD`)** | No BSD spy debug route: `observer_build_route_v1.spl:36` rejects `*-freebsd`, `*-openbsd`, `*-netbsd`; no `xray_llvm_runtime_bsd.c` writable ELF data-slot runtime compliant with OpenBSD W^X (`wxallowed`); `XrayBackendV1` lacks `.bsd(...)`; `dynamic.spl:618-634` & `dynamic_versioned.spl:368,406` omit `openbsd`/`netbsd`. | `driver_xray_llvm_link.spl:37` returns `Ok(false)` for non-Linux ELF (`freebsd`/`openbsd`/`netbsd`), and `xray_llvm_link_libraries_v1:56` requests Linux-only `-ldl` (BSD `dlopen` lives in `libc`, no `-ldl`); no BSD DSO spy registration. | `stage3-native-host-link-policy.sdn` and `.shs` include `freebsd-{x86_64,aarch64}` only, omitting `openbsd-{x86_64,aarch64}` and `netbsd-{x86_64,aarch64}`; `backends_*.sdn` lacks BSD triples. | `stage3-native-host-link-policy.{sdn,shs}` missing OpenBSD/NetBSD host detection (`uname -s` OpenBSD/NetBSD) and profile records; `build-phase3-phase4.sh` `detect_default_threads` omits OpenBSD/NetBSD `sysctl -n hw.ncpu`. | `scripts/bootstrap/stage3-native-host-link-policy.sdn`, `scripts/bootstrap/stage3-native-host-link-policy.shs`, `src/lib/nogc_sync_mut/sffi/dynamic.spl`, `src/lib/nogc_sync_mut/sffi/dynamic_versioned.spl`, `src/lib/common/trace/observer_build_route_v1.spl`, `src/compiler/80.driver/driver_xray_llvm_link.spl`, `src/runtime/xray/xray_llvm_runtime_bsd.c` (new) |
| **SimpleOS (`x86_64` / `aarch64` / `riscv64`)** | `observer_build_route_v1.spl:22-37` explicitly rejects `*-simpleos`; `driver_xray_policy.spl` does not lower `--xray` on SimpleOS to `std.spy.bm_spy_emitter` + `BmSpyDrainV1` -> `XraySpyV1.ingest()`. | `dynamic.spl:618-634` and `dynamic_versioned.spl:368-425` have no `"simpleos"` platform branch and are not wired to `guest_dlopen.spl` (`guest_dlopen`) for in-guest `.so` loading; cross-hosted `.so`/`.dylib`/`.dll` plugins targeting `*-unknown-simpleos` are conflated with in-guest self-hosted `.so` loading. | Missing `*-unknown-simpleos` cross-provider entries (`backend_<name>-<host_triple>-v1` emitting SimpleOS ELF vs guest-native `backend_<name>-<arch>-unknown-simpleos-v1.so`). | `stage3-native-host-link-policy.sdn:163-209` lists `simpleos-{x86_64,aarch64,riscv64}`, while `build-phase3-phase4.sh:196-215` `detect_default_threads` has no `simpleos)` case and `run_stage3_hello` lacks QEMU/SimpleOS guest execution branch. | `src/lib/common/trace/observer_build_route_v1.spl`, `src/compiler/80.driver/driver_xray_policy.spl`, `src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl`, `src/lib/nogc_async_mut_noalloc/spy/bm_spy_emitter.spl`, `src/lib/nogc_sync_mut/sffi/dynamic.spl`, `src/lib/nogc_sync_mut/sffi/dynamic_versioned.spl`, `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl` |

### 9.3 Common Implementation Spec (ABI, Provider Shim, Unified `.shs`, Native ISA Gating)

1. **C ABI & Simple Provider Forwarding (`provider_entry_v1.c` + `provider_shim.spl`):**
   - Extend `src/compiler/70.backend/backend_plugin/abi/provider_entry_v1.c` so its vtable forwards to six `--no-mangle` Simple entry symbols linked into each backend shared library:
     - `spl_provider_open_session_v1(const uint8_t *req_ptr, uint64_t req_len, uint64_t *out_session) -> int32_t`
     - `spl_provider_compile_module_v1(uint64_t session, const uint8_t *mir_ptr, uint64_t mir_len, simple_backend_compile_result_v1 *out) -> int32_t`
     - `spl_provider_finalize_object_v1(uint64_t session, simple_backend_compile_result_v1 *out) -> int32_t`
     - `spl_provider_diagnostics_v1(uint64_t session, simple_backend_owned_buffer_v1 *out) -> int32_t`
     - `spl_provider_close_session_v1(uint64_t session) -> int32_t`
     - `spl_provider_release_buffer_v1(uint64_t session, simple_backend_owned_buffer_v1 buf) -> int32_t`
   - Update `src/app/build/targets/provider_shim.spl` (`provider_shim_build`) to compile the target backend's `src/plugins/backend_<name>/provider_entry.spl` with `--emit-shared` (in both `-debug` `--profile=dev --debug --no-strip --xray` and release `--profile=prod --release --strip` modes), link `provider_entry_v1.c`, and emit both `<artifact>.provider.sdn` (`emit_provider_sidecar`) and `<artifact>.lib.sdn`.
   - Implement `spl_backend_plugin_descriptor_v1(handle) -> [u8]` in `src/runtime/runtime_backend_plugin.c` returning the `SBP1` foreign descriptor envelope, and delete the synthetic `BackendPluginDescriptorV1` projection in `src/compiler/70.backend/backend_plugin/loader.spl:66-75`.
   - Create `src/plugins/backend_<name>/provider_entry.spl` for `c`, `wasm`, `vhdl`, `vulkan`, `cuda`, `hip` (rocm), `opencl`, `lua`, `lean`, `native`, and `llvm_lib/cross` targets, plus `src/compiler/70.backend/backend_plugin/plugin_search.spl` (`resolve_backend_plugin_path`) and `src/compositions/backends_dynamic/` (`simple.sdn` `placement: dynamic`).
2. **Lift Shared DSO/DLL XRay Observer Block (`driver_xray_llvm_link.spl`):**
   - Remove the unconditional `if shared: return Err("XRAY-E-LLVM-IMAGE: ...")` restriction at `src/compiler/80.driver/driver_xray_llvm_link.spl:33-35,41-42` when building debug spy backend `dynlib`s; emit pic-compatible flag-guard slots or ELF/Mach-O/PE DSO XRay maps and register loaded DSO/DLL ranges into `XraySpyV1` at `LoadLibraryW`/`dlopen` admission time (`dynamic_loader.spl`).
3. **Native ISA Compile-Time Gating (`src/compiler/70.backend/backend/native/mod.spl`):**
   - Gate `isel_{x86_64,aarch64,riscv64,riscv32}`, `encode_{x86_64,aarch64,riscv64,riscv32}`, and `emit_elf_{x86_64,aarch64,riscv64}` imports and dispatch arms behind `@when(arch = "...")` (keeping cross-ISA compilation available through `backend_llvm_cross` `dynlib`s or explicit feature flag `feature = "native_all_arches"`).
4. **Unified `.shs` Script (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Enforce POSIX `#!/bin/sh` (`set -eu`), replace `cp -a --reflink=auto` with POSIX `cp -R -p`, replace `realpath -m` with `CDPATH= cd -- ... && pwd -P` plus lexical parent resolution, and execute strictly in order:
     - `P3a` -> `P3b`: `--mode one-binary --source src/compositions/backends_host_only --profile=dev --debug --no-strip --xray`, gate `G-P3-HOST-SPY`;
     - `P4a`: `simple-debug` (`--mode dynload --profile=dev --debug --no-strip --xray --source src/compositions/backends_host_only`) + debug spy backend `dynlib`s (`libbackend_<name>-<host_triple>-v1-debug.<ext>`) + gate `G-P4A-DYN-SPY-SANITY` (fail-closed before `P4b`);
     - `P4b`: `simple` Release + Stage-5 essentials (`--mode dynload --profile=prod --release --strip --source src/compositions/backends_host_only`) + release backend `dynlib`s (`libbackend_<name>-<host_triple>-v1.<ext>`) + gate `G-P4B-RELEASE-DYN`.

### 9.4 Windows (`x86_64` / `aarch64`, MinGW UCRT & MSVC)

- **P3 Host Static + Spy Debug:**
  - Extend `src/lib/common/trace/observer_build_route_v1.spl:30` to admit `aarch64-pc-windows-gnu` and `aarch64-pc-windows-msvc` under `TraceBuildRouteKindV1.WindowsLlvmFlagGuardCandidate`.
  - Replace direct `rt_perf_rdtsc()` in `src/lib/nogc_sync_mut/trace/xray_win_flag_leaf_v1.spl:57,69-78` with an ISA-neutral monotonic counter helper (`rt_perf_cycle_counter()` matching `xray_channel_producer_v1.h:84-92` `cntvct_el0` on `aarch64` / `__builtin_ia32_rdtsc()` on `x86_64`, calibrated against `QueryPerformanceCounter`/`QueryPerformanceFrequency`).
  - Keep host static backend on `llvm` (`src/compiler/70.backend/backend/native/` still lacks `pe_coff_writer.spl`).
- **P4a Debug Spy DLLs & CRT Isolation:**
  - Extend `XrayWinFlagLeafV1` / `XrayWinEdgeSourceV1` (`xray_win_flag_leaf_v1.spl`, `xray_spy_v1.spl`) to register multiple loaded DLL images (`XrayWinDynlibPortV1` per `LoadLibraryW` handle) and drain each DLL's `__simple_xray_ring_v2` into `XraySpyV1`.
  - Add `windows_abi: gnu|msvc` to `.provider.sdn` (`provider_entry.spl`, `provider_gate.spl`) and reject MinGW-host loading an MSVC DLL or vice versa (`SPL-PROVIDER-ABI-001: crt-abi-mismatch`), preventing cross-CRT heap/allocator corruption (`__declspec(dllexport)` in `provider_entry_v1.c` exports `simple_backend_plugin_v1` cleanly on both `lld-link` and `llvm-mingw`).
  - Update `dynamic_loader.spl:72` staging suffix and `backends_*.sdn` output patterns for `.dll` (`libbackend_<name>-<host_triple>-v1-debug.dll` / `-v1.dll`), and enable `verify_stage3_dynlibs` on `windows` in `build-phase3-phase4.shs` (replacing the skip at `build-phase3-phase4.sh:480`).

### 9.5 macOS (`arm64` / `x86_64`)

- **P3 Host Static + Spy Debug:**
  - Admit `aarch64-apple-darwin` / `arm64-apple-darwin` / `x86_64-apple-darwin` (and `-apple-macosx`) in `src/lib/common/trace/observer_build_route_v1.spl:36` via new `TraceBuildRouteKindV1.DarwinLlvmFlagGuardCandidate` backed by existing `src/runtime/xray/xray_llvm_runtime_darwin.c` (`(__DATA,__xray_fn_slots)` writable 32-byte slots, zero `__TEXT` self-modification).
  - Add `XrayBackendV1.darwin(...)` and `XrayDarwinEdgeSourceV1` to `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl:71-79`.
- **P4a/P4b `.dylib` Plugins & `codesign`:**
  - Lift `driver_xray_llvm_link.spl:33` (`if shared:`) for Darwin debug spy `.dylib`s and register `_dyld_register_func_for_add_image` in `xray_llvm_runtime_darwin.c` so dynamically `dlopen`ed backend `.dylib`s publish their `(__DATA,__xray_fn_slots)` sections into the host `XraySpyV1` index.
  - Preserve native Mach-O `.dylib` suffix in `dynamic_loader.spl:72` (avoiding `.dll` staging name confusion in diagnostics) and invoke `codesign -s - --force <artifact>` in `provider_shim.spl` / `target_executor.spl` after `--emit-shared` for both `-debug.dylib` (`P4a`) and `.dylib` (`P4b`).

### 9.6 Linux (`x86_64` / `aarch64` / `riscv64`, `gnu` vs `musl`)

- **`linux-gnu` (`{x86_64,aarch64,riscv64gc}-unknown-linux-gnu`):**
  - *P3 Host Static + Spy Debug:* Stage-3 policy records already exist (`stage3-native-host-link-policy.sdn:52-85`) and `x86_64`/`aarch64` main-exe XRay works via `libclang_rt.xray-{x86_64,aarch64}.a`. Extend `observer_build_route_v1.spl:36`, `driver_xray_link.spl`, `driver_xray_llvm_link.spl`, and `driver_xray_policy.spl` for `riscv64gc-unknown-linux-gnu` (using the writable ELF `.data.xray_fn_slots` flag-guard runtime where `libclang_rt.xray` is absent), and gate `emit_elf_{x86_64,aarch64,riscv64}` inside `native/mod.spl` with `@when(arch = ...)`.
  - *P4a/P4b `.so` Plugins & DSO Registration:* Lift `driver_xray_llvm_link.spl:41` (`if shared:`) for Linux debug spy `.so` plugins (`-fPIC`, `--build-id=sha1`, `-z start-stop-gc`), and extend `src/runtime/xray/xray_llvm_image_linux.c` (`dl_iterate_phdr`) / `XrayLinuxEdgeSourceV1` to register loaded backend `.so` maps. Emit target-qualified `libbackend_<name>-<host_triple>-v1-debug.so` (`P4a`) and `-v1.so` (`P4b`).
- **`linux-musl` (`{x86_64,aarch64,riscv64gc}-unknown-linux-musl`):**
  - *Never `-static` for `dlopen` / `dynload`:* Static musl `libc.a` stubs `dlopen()` to fail unconditionally (`"Dynamic loading not supported"`). `P4a` (`simple-debug`), `P4b` (`simple`), and `--backend-plugin` hosts on musl MUST link dynamically against `ld-musl-<arch>.so.1` (`libc.so`), never `-static` (`P3` links `libsimple-primitive-linux-<cpu>.a` statically into a dynamic-musl binary).
  - *Libc Auto-Detection & `gnu <-> musl` `.so` ABI Isolation:* Replace hardcoded `-unknown-linux-gnu` in `stage3-native-host-link-policy.shs:88-89` and `provider_gate.spl:110` (`provider_host_triple`) with libc detection (`cc -dumpmachine` / `/lib/ld-musl-*.so.1`), add `linux-musl-{x86_64,aarch64,riscv64}` policy records to `stage3-native-host-link-policy.sdn`, and fail closed (`SPL-PROVIDER-ABI-001`) if a `gnu` host attempts to load a `musl` `.so` or vice versa.
  - *Musl Spy Runtime:* Because Alpine/musl toolchains commonly omit `libclang_rt.xray-<arch>.a`, route `*-linux-musl` through the writable ELF `.data.xray_fn_slots` flag-guard runtime (shared with BSD/RISC-V ELF); `dl_iterate_phdr` + `NT_GNU_BUILD_ID` (`--build-id=sha1`) in `xray_llvm_image_linux.c` works on both `glibc` and dynamic `musl`.

### 9.7 BSD (`FreeBSD` / `OpenBSD` / `NetBSD`)

- **Policy & SFFI Platform Recognition:**
  - Add `openbsd-x86_64`, `openbsd-aarch64`, `netbsd-x86_64`, and `netbsd-aarch64` to `scripts/bootstrap/stage3-native-host-link-policy.sdn` and `.shs` (`uname -s` `OpenBSD`/`NetBSD` cases + `sysctl -n hw.ncpu` in `build-phase3-phase4.shs`).
  - Extend `src/lib/nogc_sync_mut/sffi/dynamic.spl:618-634` (`platform_name`) and `src/lib/nogc_sync_mut/sffi/dynamic_versioned.spl:368,406` to recognize `"openbsd"` and `"netbsd"` alongside `"freebsd"` (using `.so` extension and `LD_LIBRARY_PATH`).
- **P3/P4a BSD Spy Debug & W^X Compliance:**
  - Add `TraceBuildRouteKindV1.BsdLlvmFlagGuardCandidate` in `observer_build_route_v1.spl` and `XrayBackendV1.bsd(...)` in `xray_spy_v1.spl`.
  - Implement `src/runtime/xray/xray_llvm_runtime_bsd.c` using writable ELF data-section activation slots (`.section .data.xray_fn_slots,"aw"`) — strictly avoiding `.text` code patching so OpenBSD mandatory W^X (`wxallowed`) and FreeBSD/NetBSD W^X policies remain satisfied without `mprotect(PROT_WRITE|PROT_EXEC)`.
  - Update `driver_xray_llvm_link.spl:51-65` (`xray_llvm_link_libraries_for_target_v1`) so BSD targets link `["pthread", "m"]` through `libc` (`dlopen` is in `libc` on FreeBSD/OpenBSD/NetBSD; never emit `-ldl` or `-lrt`).

### 9.8 SimpleOS (`x86_64` / `aarch64` / `riscv64`)

- **P3 Host Static + Bare-Metal Spy Debug (`BmSpyDrainV1`):**
  - Admit `*-unknown-simpleos` (`x86_64`, `aarch64`, `riscv64gc`) in `observer_build_route_v1.spl` under `TraceBuildRouteKindV1.SimpleOsBmSpyCandidate`.
  - Wire `driver_xray_policy.spl` so `--xray` on SimpleOS emits calls into `std.spy.bm_spy_emitter` (`src/lib/nogc_async_mut_noalloc/spy/bm_spy_emitter.spl`), drained at host/test boundary by `BmSpyDrainV1` (`src/lib/nogc_sync_mut/trace/bm_spy_drain_v1.spl`) into `XraySpyV1.ingest()`.
  - Add `simpleos)` `detect_default_threads` and QEMU-backed `run_stage3_hello` gate support in `build-phase3-phase4.shs`.
- **P4a/P4b Cross-Hosted vs In-Guest Dynamic Loading:**
  - Keep **two explicitly distinct artifacts**:
    1. *Cross-hosted compiler plugin* built on Linux/macOS/Windows emitting SimpleOS code: `libbackend_<name>-<host_triple>-v1[-debug].<so|dylib|dll>` with `targets_wire: ["*-unknown-simpleos"]`.
    2. *In-guest self-hosted plugin* running inside SimpleOS: `libbackend_<name>-<arch>-unknown-simpleos-v1[-debug].so`.
  - Add `"simpleos"` handling to `src/lib/nogc_sync_mut/sffi/dynamic.spl` and `dynamic_versioned.spl`, and wire compiled SimpleOS mode in `src/lib/nogc_sync_mut/sffi/guest_dlopen.spl` (`guest_dlopen` / `guest_dlsym` / `guest_dlclose`) to the SOSIX/guest ELF loader rather than host POSIX `dlopen`.

### 9.9 Ordered Implementation PR Sequence & SSpec Verification Matrix

- **PR sequence (one concern per PR, landing via `work/<topic>`):**
  1. `PR-A`: Unified `scripts/bootstrap/build-phase3-phase4.shs` + thin `.sh`/`.bat` wrappers + `bootstrap_protected_scripts.sdn` reseal + `P3` spy-debug-only & `P4a` -> `P4b` phase ordering.
  2. `PR-B`: `provider_entry_v1.c` `spl_provider_*_v1` forwarding + `provider_shim.spl` + `SBP1` `spl_backend_plugin_descriptor_v1` (`runtime_backend_plugin.c`, `loader.spl`) + `plugin_search.spl` + `provider_entry.spl` entries + `@when(arch = ...)` gating in `native/mod.spl`.
  3. `PR-C`: Lift `shared` restriction in `driver_xray_llvm_link.spl` + multi-image DSO/DLL spy registration (`xray_llvm_image_linux.c`, `xray_llvm_runtime_darwin.c`, `xray_win_flag_leaf_v1.spl`).
  4. `PR-D`: Windows `aarch64` route + `rt_perf_cycle_counter` + `windows_abi` CRT isolation + `.dll` targets + `verify_stage3_dynlibs` re-enable.
  5. `PR-E`: macOS `DarwinLlvmFlagGuardCandidate` + `XrayBackendV1.darwin` + `codesign` in `target_executor.spl`/`provider_shim.spl`.
  6. `PR-F`: Linux `riscv64`/`musl` XRay routes + `backends_*.sdn` target-qualified `-debug.so` / release `.so` groups + `backends_dynamic` composition (`simple.sdn` `placement: dynamic`).
  7. `PR-G`: BSD (`FreeBSD`/`OpenBSD`/`NetBSD`) policy + `xray_llvm_runtime_bsd.c` (W^X safe, no `-ldl`) + `dynamic*.spl` BSD recognition.
  8. `PR-H`: SimpleOS `SimpleOsBmSpyCandidate` (`BmSpyDrainV1` -> `XraySpyV1.ingest()`) + `guest_dlopen.spl` wiring + QEMU `P3`/`P4a`/`P4b` sanity gates.

- **SSpec Verification Matrix** (see `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md` and `doc/03_plan/agent_tasks/backend_host_static_and_dynlib_per_platform.md`):

| Platform Scope | Executable Spec (Baseline Shipped) (`test/03_system/app/compiler/feature/`) | Mirrored Manual (Shipped) (`doc/06_spec/03_system/app/compiler/feature/`) | Requirements Covered |
|---|---|---|---|
| Common | `backend_host_static_dynlib_common_spec.spl` | `backend_host_static_dynlib_common_spec.md` | `REQ-HOST-DYN-COMMON-001..004` |
| Linux | `backend_host_static_dynlib_linux_spec.spl` | `backend_host_static_dynlib_linux_spec.md` | `REQ-HOST-DYN-LINUX-001..004` |
| Windows | `backend_host_static_dynlib_windows_spec.spl` | `backend_host_static_dynlib_windows_spec.md` | `REQ-HOST-DYN-WIN-001..004` |
| macOS | `backend_host_static_dynlib_macos_spec.spl` | `backend_host_static_dynlib_macos_spec.md` | `REQ-HOST-DYN-MACOS-001..004` |
| BSD | `backend_host_static_dynlib_bsd_spec.spl` | `backend_host_static_dynlib_bsd_spec.md` | `REQ-HOST-DYN-BSD-001..004` |
| SimpleOS | `backend_host_static_dynlib_simpleos_spec.spl` | `backend_host_static_dynlib_simpleos_spec.md` | `REQ-HOST-DYN-SIMPLEOS-001..004` |

## 10. 2026-11-29 Reconciliation: Unified `.shs` + CI Permission Guard, Shipped macOS Spy+Dylib, Plain-Debug Fallback, Priority Tiers & SimpleOS SMF `dynload`

This section reconciles §§0–9 (kept intact above as the baseline architectural design) with the 2026-11-29 execution decisions landed on branch `work/macos-spy-dynlib-unified-shs-ci-20261129`.

### 10.1 Unified `.shs` Script & CI Protected-Bootstrap User-Permission Guard (Landed)

1. **Canonical `.shs` Entrypoint & Forwarding Shims:**
   - `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner) is now the single canonical cross-platform entrypoint across Linux, macOS, Windows (Git-Bash / MSYS2 / `shs`), BSD, and SimpleOS.
   - `scripts/bootstrap/build-phase3-phase4.sh` and `scripts/bootstrap/build-phase3-phase4.bat` are thin forwarding wrappers delegating to `build-phase3-phase4.shs`.
   - `build-phase3-phase4.shs`, `.sh`, `.bat`, and `scripts/bootstrap/stage3-native-host-link-policy.shs` are all sealed in `config/check/bootstrap_protected_scripts.sdn` (`fast-verify-bootstrap-scripts.shs`).
2. **CI User-Permission Guard (`scripts/check/check-protected-bootstrap-user-permission.shs`):**
   - Wired into `.github/workflows/required-gates.yml` and `.github/workflows/bootstrap-scripts-contract.yml`.
   - **Fail-closed PR block:** Any PR modifying `scripts/bootstrap/build-phase3-phase4.shs`, its `.sh`/`.bat` wrappers, or `scripts/bootstrap/stage3-native-host-link-policy.*` is **blocked** unless explicit user permission is present via the `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`.

### 10.2 Spy-vs-Plain-Debug Policy & Enforced `P3 -> P4a -> P4b` Execution Order

- **Phase 3 (`G-P3-HOST-SPY` / `P3`):** `LINK_MODE` defaults to `one-binary` (host main static-lib CPU backend ONLY + `libsimple-primitive-<os>-<cpu>.a` + `src/compositions/backends_host_only`, zero `src/plugins`).
  - **Spy-capable hosts** (`darwin-aarch64`, `darwin-x86_64`, `linux-x86_64-gnu`, `linux-aarch64-gnu`, `windows-x86_64`): build in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`).
  - **Platforms without spy yet** (`windows-aarch64`, `linux-riscv64`, `linux-*-musl`, `freebsd`/`openbsd`/`netbsd`, `simpleos-*`): build in **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) — *"for platform not yet spy just impl debug"*.
- **Phase 4a (FIRST in Phase 4, blocks `P4b`):** Builds **static-linked (`--p4-link-mode=one-binary` default)** `simple-debug` (`backends_host_only` static host backend) + **needed debug backend `dynlib`s** (`--needed-backends=auto` default, excluding already-static `llvm_lib`/`native` and non-providers; `darwin`: `c,wasm,vulkan,opencl,metal,lean,lua,vhdl`, `linux|windows`: `c,wasm,vulkan,cuda,hip,opencl,lean,lua,vhdl`, `bsd`: `c,wasm,vulkan,opencl,lean,lua,vhdl`, `simpleos`: `c,wasm,vulkan,lean,lua,vhdl`) in order `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity`, passing `--xray` (`xray=1`) on spy-capable hosts and plain debug (`--profile=dev --debug --no-strip`, `xray=0`) elsewhere. Any mandatory `P4a` failure blocks `P4b`.
- **Phase 4b (SECOND in Phase 4, gated on `P4a` PASS):** Builds **static-linked (`one-binary`)** `simple` Release + **needed release backend `dynlib`s** + Stage-5 essential tools (`cli-release` -> `dynlib-backends-release` -> `stage5-simple_{test_runner,build_runner,mcp_server,lsp_mcp_server}`, `--profile=prod --release --strip`, zero `--xray`, `xray=0`).
- **Path-check step counts (`--path-check --phase=all`):** Non-Darwin emits `actions=17` (`14 + 3` for `dynlib-backends-debug`, `dynlib-backends-sanity`, `dynlib-backends-release`); Darwin emits `actions=19` (`16 + 3` including `internal-linker-gate` and `cli-internal-linker`).

### 10.3 Shipped Full macOS Spy + `.dylib` Implementation (`work/macos-spy-dynlib-unified-shs-ci-20261129`)

Full macOS spy-debug and shared `.dylib` support is implemented on `work/macos-spy-dynlib-unified-shs-ci-20261129`:
- **Observer route & policy:** `TraceBuildRouteKindV1.DarwinLlvmFlagGuardCandidate` (`src/lib/common/trace/observer_build_route_v1.spl`) and `driver_target_trace_capability_v1` / `xray_policy_resolve` admission (`src/compiler/80.driver/driver_xray_policy.spl`).
- **Shared `.dylib` `--xray` linking:** `src/compiler/80.driver/driver_xray_llvm_link.spl` + `src/compiler/80.driver/driver_aot_native_output.spl` permit Darwin shared `.dylib` `--xray` linking (replacing the earlier unconditional `shared == true` refusal on Darwin).
- **Mach-O multi-image runtime & forwarding:** `src/runtime/xray/xray_llvm_runtime_darwin.c` implements an append-only segmented slot table, `_dyld_register_func_for_add_image` dynamic image discovery for `dlopen`ed `.dylib`s, and host/dylib forwarding (`__simple_darwin_xray_host_edge_v1`).
- **Simple leaf & wrapper:** `XrayDarwinFlagLeafV1` and `XrayBackendV1.darwin*` in `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl`.

### 10.4 Already-Started Bootstrap Continuity Rule

- **Live bootstrap preservation:** Any already-running bootstrap (for example, an active `mac_rc` Stage-4 build) finishes undisturbed first without mid-flight script/config replacement.
- **Activation boundary:** The Tier 1 platform changes below apply when each platform begins its **next new bootstrap**.

### 10.5 Explicit Priority Tiers & SimpleOS SMF `dynload`

| Tier | Platforms / Scope | Required Implementation (When Platform Starts Its Next New Bootstrap) | Debug Mode Until Platform Spy Lands |
|---|---|---|---|
| **Shipped (2026-11-29)** | **Unified `.shs` + CI Guard + macOS (`arm64`, `x86_64`)** | `build-phase3-phase4.shs` + thin `.sh`/`.bat` shims + `check-protected-bootstrap-user-permission.shs`; full macOS `DarwinLlvmFlagGuardCandidate` + `.dylib` `--xray` + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1` + `XrayDarwinFlagLeafV1` + `XrayBackendV1.darwin*`. | **Spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) |
| **Priority Tier 1 (Next New Bootstrap)** | **1. Linux `x86_64` & `aarch64` (`gnu`)** | Complete `dynlib` backend plugins (`provider_entry_v1.c` `spl_provider_*_v1` + `SBP1` foreign descriptor `spl_backend_plugin_descriptor_v1` + per-backend `provider_entry.spl` + `plugin_search.spl` + lift Linux `shared == true` block in `driver_xray_llvm_link.spl` + `dl_iterate_phdr` DSO spy in `xray_llvm_image_linux.c`) across `P3 -> P4a -> P4b`. | **Spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) |
| **Priority Tier 1 (Next New Bootstrap)** | **2. Windows `aarch64` (`gnu` / `llvm-mingw` UCRT) + `x86_64` (`gnu`)** | Complete `aarch64-pc-windows-gnu` primitive archive (`libsimple-primitive-windows-aarch64.a`) + `.dll` backend `dynlib` (`windows_abi: gnu` CRT isolation gate in `provider_gate.spl` / `.provider.sdn`). | `windows-x86_64`: **Spy debug** (`xray=1`); `windows-aarch64`: **Plain debug** (`--profile=dev --debug --no-strip`, `xray=0`) until ARM64 spy lands |
| **Priority Tier 1 (Next New Bootstrap)** | **3. SimpleOS Complete + SMF `dynload` (`x86_64`, `aarch64`, `riscv64`)** | Complete SimpleOS `P3 -> P4` using **SMF (`Simple Module Format`, role-2 library envelope) dynamic loading** (`src/app/gui_perf/simpleos_smf_dynload.spl`: `GuiSimpleOsSmfDynloadEvidence`, `gui_simpleos_smf_dynload_probe`; `src/os/kernel/loader/loader_api.spl`: `loader_dynopen_smf_library_bytes_for_arch`, `loader_dynsym`, `loader_dynsym_is_process_callable`, `loader_dynclose`; `src/os/smf/dynsmf_session.spl`: `DynSmfSession`, `dynsmf_default_manifest`; `src/app/startup/dynsmf_component_bridge.spl`: `dynsmf_component_catalog`, `dynsmf_component_startup_plan`; `src/compiler/70.backend/linker/smf_enums.spl`: `Platform`, `Arch`). | **Plain debug** (`--profile=dev --debug --no-strip`, `xray=0`) until `bm_spy_emitter` compiler lowering lands |
| **Priority Tier 2 (Deferred After Tier 1)** | **4. Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64`** | Deferred until Tier 1 lands on each platform's next new bootstrap (including musl dynamic `ld-musl`, `xray_llvm_runtime_bsd.c` W^X, `openbsd`/`netbsd` policy records, and RISC-V ELF XRay slots). | **Plain debug** (`--profile=dev --debug --no-strip`, `xray=0`) |
