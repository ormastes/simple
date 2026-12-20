# Local Research — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Worktree / Branch:** `/home/yoon/dev/simple-carbon-bin-sharing` (`work/carbon-bin-sharing-plan-20261208`)  
**Scope:** Local codebase evidence across bootstrap, `carbon_lib_packs.sdn`, `core_host_slim`, `build_mode_resolver`, `backend_plugin`, `linker`, `driver_aot_*`, `aspect_pack`, and multi-process compiler/tooling entrypoints (`simple`, workers, `simple_mcp_server`, `simple_lsp_mcp_server`, `simple-orchestrator`, `buildrunner`).

---

## 1. Executive Summary of Local Findings

The repository already contains substantial partial infrastructure for shared-library compiler and runtime packaging, versioned library admission, and slim-core boundary enforcement, **but five concrete disconnects prevent end-to-end compiler/tooling binary sharing today**:

1. **Phase 4 CLI packaging is locked to `one-binary`:** `scripts/bootstrap/build-phase3-phase4.shs` exposes `--p4-link-mode=one-binary|dynload`, while `scripts/bootstrap/phase4.shs:238-243` rejects anything other than `one-binary` (`phase4 CLI link mode is fixed to one-binary`).
2. **16-pack DAG exists, but only emits `.a` archives and lacks `.so`/`.dylib`/`.dll` + `libsimple_rt_core` shared rules:** `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`) and `src/compiler/80.driver/libver/` (`naming.spl`, `pack_plan.spl`) model the 16 domain packs (`simple_*` + `compiler_{front,hir,mir,codegen,interp,driver}`), yet `name_lib_pack`/`parse_lib_pack_name` hardcode `.a` and `library_unit_dynlib_v1.spl` operates on legacy per-`simple.sdn` units rather than `carbon_lib_packs.sdn` while rejecting Windows PE/COFF `.dll` units (`library_unit_dynlib_v1.spl:590-591`).
3. **`--mode dynload` produces no automatic aspect pack (`W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`):** `src/app/io/_CliCompile/compile_targets.spl:321-325` warns because `SMFAPK1` reader/validator (`aspect_pack.spl`, `aspect_pack_section.spl`) and `SmfWriter.add_aspect_pack_section` (`smf_writer.spl:317`) exist, while the AOT driver has no producer wiring and `core_host_slim/app/cli/startup_aspect_packs.spl` fails closed if `SIMPLE_ASPECT_PACKS` is non-empty.
4. **No relocation-fault / `Private_Dirty` hygiene for compiler DSOs:** `library_unit_dynlib_link_flags_v1` (`library_unit_dynlib_v1.spl:395-415`) uses `-shared -fPIC` with `-Wl,--allow-shlib-undefined` and `-Wl,-undefined,dynamic_lookup`, without `-fvisibility=hidden`, `-Bsymbolic` / `-Bsymbolic-functions`, `-Wl,-z,relro,-z,now`, `DT_RELR` (`--pack-dyn-relocs=relr` / `-z pack-relative-relocs`), or Mach-O chained fixups / `__DATA_CONST` verification.
5. **Cross-platform DSO admission is Linux-only at the top level:** `dynlib_admit_exact_v1` (`src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl:70-96`) returns `PlatformUnavailable` outside Linux and admits only the top-level `/proc/self/fd/<fd>` object without verifying the transitive dependency closure (`libcompiler_*.so` -> `libsimple_rt_core.so`). Meanwhile, `build_mode_resolver.spl` does not yet implement the `host_components.{scv,frontend,backend,linker,runtime}` and `app_libraries.{core,extensions}` knobs proposed in `doc/03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md` (with `runtime` added here for `libsimple_rt_core` binding).

---

## 2. Bootstrap & Phased Packaging Surface

| Artifact / Script | Observed Behavior | Relevant Symbols / Lines | Gap for Binary Sharing |
|---|---|---|---|
| `config/bootstrap.sdn` | Tracks `version: 1.0.0-rc.1`, `jobs: 16`, `compiler: auto`, `stage3_file_workers: 1`, `stage2_hash`, `stage3_hash`, `verified: true`, `source_revision`. | Lines 6-29 | No field records `p4_link_mode` or shared-DSO pack manifest digest. |
| `scripts/bootstrap/build-phase3-phase4.shs` | Supports `--link-mode=one-binary|dynlib` (P3), `--p4-link-mode=one-binary|dynload` (P4), `--composition=auto|default|core-host-slim`, `--closure-budget=<N>`, `--library-units/--no-library-units`, `--p4-stage5-tools=all|none`. | Lines 28-35, 72-84, 218-266 | Selftest checks `CMD_P4_RELEASE` uses `--mode one-binary`; Stage 5 tools (`simple_test_runner`, `buildrunner`, `mcp`, `simple_lsp_mcp`, `provider_cli`, `smf_run`) are listed at lines 346-348 and built as independent one-binaries. |
| `scripts/bootstrap/phase4.shs` | Enforces `p4a` (debug+xray) before `p4b` (release); builds host-static CLI + backend dynlibs (`--needed-backends`). | Lines 12-16, 238-243 | Line 242 hard-fails any `--p4-link-mode` other than `one-binary`: `phase4 CLI link mode is fixed to one-binary`. |
| `scripts/bootstrap/bootstrap.shs` | Top-level 7-phase coordinator (`phase1`..`phase7`); forwards `--p4-link-mode=*`, `--link-mode=*`, `--library-units`, `--composition=*`, `--product=slim-compiler|all-libs|all-tools|all`. | Lines 151-196, 318-350 | `all-libs` and `all-tools` do not yet share a staged `libcompiler_*.{so,dylib,dll}` + `libsimple_rt_core` runtime directory. |

---

## 3. Carbon 16-Pack DAG & `libver` Infrastructure

### 3.1 `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`)
`config/build/carbon_lib_packs.sdn` defines 16 packs in topological DAG order (`default: false` under `group carbon_libs`):

| Layer | Pack | Semver | ABI (`major.minor`) | Source Roots | Direct Deps |
|---|---|---|---|---|---|
| Stdlib | `simple_common` | `1.9.0` | `1.9` | `src/lib/common` | `none` |
| Stdlib (nogc) | `simple_nogc_sync_immut` | `1.0.0` | `1.0` | `src/lib/nogc_sync_immut` | `simple_common` |
| Stdlib (nogc) | `simple_nogc_async_immut` | `1.0.0` | `1.0` | `src/lib/nogc_async_immut` | `simple_common` |
| Stdlib (nogc) | `simple_nogc_sync_mut` | `1.7.0` | `1.7` | `src/lib/nogc_sync_mut` | `simple_common+simple_nogc_sync_immut+simple_nogc_async_mut` |
| Stdlib (nogc) | `simple_nogc_async_mut` | `1.9.0` | `1.9` | `src/lib/nogc_async_mut` | `simple_common+simple_nogc_async_immut` |
| Stdlib (nogc) | `simple_nogc_noalloc` | `1.0.0` | `1.0` | `src/lib/nogc_async_mut_noalloc` | `simple_common` |
| Stdlib (gc) | `simple_gc_sync_immut` | `1.0.0` | `1.0` | `src/lib/gc_sync_immut` | `simple_common` |
| Stdlib (gc) | `simple_gc_async_immut` | `1.0.0` | `1.0` | `src/lib/gc_async_immut` | `simple_common` |
| Stdlib (gc) | `simple_gc_sync_mut` | `1.0.0` | `1.0` | `src/lib/gc_sync_mut` | `simple_common+simple_gc_sync_immut` |
| Stdlib (gc) | `simple_gc_async_mut` | `1.2.0` | `1.2` | `src/lib/gc_async_mut` | `simple_common+simple_gc_async_immut` |
| Compiler | `compiler_front` | `1.1.0` | `1.1` | `00.common+10.frontend+15.blocks` | `simple_common+simple_nogc_sync_mut+simple_nogc_async_mut` |
| Compiler | `compiler_hir` | `1.0.0` | `1.0` | `20.hir+25.traits+30.types+35.semantics` | `compiler_front+simple_common` |
| Compiler | `compiler_mir` | `1.3.0` | `1.3` | `50.mir+55.borrow+60.mir_opt` | `compiler_hir+compiler_front+simple_common` |
| Compiler | `compiler_codegen` | `1.2.0` | `1.2` | `70.backend+90.tools` | `compiler_mir+compiler_hir+compiler_front+simple_common` |
| Compiler | `compiler_interp` | `1.0.0` | `1.0` | `95.interp` | `compiler_mir+compiler_hir+compiler_front+simple_common` |
| Compiler | `compiler_driver` | `1.6.0` | `1.5` | `80.driver+85.mdsoc+99.loader` | `compiler_codegen+compiler_interp+compiler_mir+compiler_hir+compiler_front+simple_common` |

Notice two crucial architectural details in this table:
- **Template instantiation edge (`70.backend/linker/obj_taker.spl` -> `99.loader/loader/compiler_sffi.spl`):** While `doc/03_plan/compiler/build_system/phase3_lib_split_plan.md` §1.2-§1.4 mentioned `40.mono` and `70.backend/linker/lazy_instantiator.spl`, **neither `src/compiler/40.mono/` nor `lazy_instantiator.spl` exists in this live tree** (confirmed: `0` imports of `40.mono`/`compiler.mono` in `50.mir` and `70.backend`). Instead, the actual upward cross-pack edge from `compiler_codegen` (`70.backend`) is `src/compiler/70.backend/linker/obj_taker.spl:20-21`, which imports `compiler.loader.loader.compiler_sffi.*` (`src/compiler/99.loader/loader/compiler_sffi.spl`, placed in `compiler_driver`) alongside `compiler.types.type_infer_types.{HmInferContext}` (`30.types`, in `compiler_hir`) and `compiler.traits.trait_impl.{ImplBlock}` (`25.traits`, in `compiler_hir`). Any shared-DSO packaging of `compiler_codegen` must lower/move the `compiler_sffi` instantiation port interface into `00.common` (`compiler_front`) so `compiler_codegen` never depends upward on `compiler_driver`.
- **`src/lib` bidirectional SCCs & global registries:** `carbon_lib_packs.sdn` comments (lines 10-16) note active bidirectional SCC edges inside `src/lib` (`common`, `nogc_sync_mut`, `nogc_async_mut`, `gc_*`, `sffi`), and line 37 explicitly makes `compiler_front` depend on `simple_common+simple_nogc_sync_mut+simple_nogc_async_mut`. Crucially, `src/lib/nogc_sync_mut/sffi/dynlib_snapshot_registry_v1.spl:19` holds process-global `_dynlib_snapshot_registry_descriptors_v1` (and `src/compiler/80.driver/driver_log_helpers.spl:48` holds `_g_build_trace_state`). If `simple_common`, `simple_nogc_sync_mut`, or `simple_nogc_async_mut` were linked statically (`.a`) into multiple `libcompiler_*.so` DSOs, those globals would be duplicated per DSO. Bundling `simple_common` + `simple_nogc_*` (`sync_immut`, `async_immut`, `sync_mut`, `async_mut`, `noalloc`) alongside `runtime_minimal_console_c_sources_v1()` into the single shared `libsimple_rt_core` DSO (or separate shared `libsimple_nogc_*.so` DSOs once SCCs are severed) keeps all process-global registries single-instance.

### 3.2 `libver` & `build-carbon-libs.shs`
- `config/build/lib_versioning.sdn` defines `abi_window: 1`, `sidecar_suffix: ".lib.sdn"`, `install_root: "lib/simple/{triple}"`, `lib_pack_naming: "libsimple_{pack}-{semver}-{triple}-{tier}.a"`.
- `src/compiler/80.driver/libver/naming.spl` implements `libver_platform_names` (ELF `lib<name>.so.<abi_major>`, macOS `@rpath/lib<name>.<abi_major>.dylib` + `compat_version <major>.<minor>.0`, Windows `<name>-v<abi_major>.dll`), but `name_lib_pack` and `parse_lib_pack_name` (lines 59-61, 125-137) hardcode `.a` and omit `.so`/`.dylib`/`.dll`.
- `src/compiler/80.driver/libver/pack_plan.spl` provides `CarbonLibPackPlanV1` (DOD flat-SoA arrays, `PACK_ACTION_UP_TO_DATE=0`, `REBUILD_LIB=1`, `RELINK_ONLY=2`, `REBUILD_AND_RELINK=3`, `VERSION_BUMP_REQUIRED=4`), and `scripts/build/build-carbon-libs.shs` enforces `--check-versions` via AST-free interface extraction (`_extract_iface_and_spec_awk`).
- `src/app/build/std_archive/sidecar_main.spl:17-26` already computes real `iface_digest` via `prebuilt_combine_source_layers_v1` (though the fallback when `named_sources.len() == 0` hashes `archive_sha`).

---

## 4. Slim-Core Closure & Mode Resolution Boundaries

1. **Slim-Core Closure Ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):**
   - `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` (`src/compiler/15.blocks/blocks/default_composition.spl`).
   - `CLI_MAIN_CLOSURE_CEILING = 1669` (`src/app/cli/main.spl`).
   - `CLOSURE_ROOTS` orders `src/compositions/core_host_slim` and `src/compositions/backends_host_only` **before** `src/compiler`, `src/app`, `src/lib`, `src/os` (`BOOTSTRAP_ROOTS` omits `src/os`).
   - Any new DSO loader/manifest/host-component wiring imported by `src/app/cli/main.spl` or `default_composition.spl` must NOT exceed these ceilings; ideally, shared-DSO dispatch shrinks the static closure of `simple` and satellite tools.
2. **Core Host Slim (`src/compositions/core_host_slim/`):**
   - `composition.spl` restricts static host backends to `["llvm", "cranelift", "interpreter"]` and forces non-host backends (`c`, `cuda`, `hip`, `opencl`, `vulkan`, `vhdl`, `wasm`, `lua`, `lean`, `metal`, `tla`) through `BackendPortV1` (`simple_backend_plugin_v1`) failing closed with `PLUG-E-NOTFOUND`.
   - `app/cli/startup_aspect_packs.spl` replaces the full `std.common.aspect_pack` startup path to avoid pulling gzip/deflate/ed25519 into `core_host_slim`, failing closed with `CORE-E-OPTIONAL-TOOL` when `SIMPLE_ASPECT_PACKS` is non-empty.
3. **Build Mode & Library Mode Resolvers:**
   - `src/compiler/00.common/build_mode_resolver.spl` resolves `preset -> project -> target -> env -> cli` for `backend`, `opt_level`, `linker`, `lto`, `spy`, `debug_info`, `debug_storage`, `symbol_retention`, `recorder` (`BuildModeCapabilityV1`, `ResolvedNativeBuildModeV1`), emitting canonical SDN via `build_mode_explain_sdn_v1`. It does **not** yet parse or resolve `host_components.{scv,frontend,backend,linker,runtime}` or `app_libraries.{core,extensions}`.
   - `src/compiler/80.driver/driver_library_mode_resolution_v1.spl` resolves semantic library family (`nogc`/`gc` + `common`) via `driver_library_mode_selected_v1`; this family axis is strictly orthogonal to `static | shared | auto` linkage.

---

## 5. Backend Plugin ABI, Dynamic Loader & Runtime Splitting

### 5.1 `simple_backend_plugin_v1.h` & `BackendSession`
- `src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h` defines the stable C ABI boundary:
  - `SIMPLE_BACKEND_PLUGIN_ABI_V1 = 1`, entry symbol `"simple_backend_plugin_v1"`.
  - Descriptor (`simple_backend_descriptor_v1`): `abi_version`, `struct_size`, `provider_identity`, `provider_version`, `build_id`, `mir_abi_digest`, `roles`, `capabilities`, `targets_wire`, `vtable`.
  - Vtable (`simple_backend_vtable_v1`): `open_session`, `compile_module`, `finalize_object`, `diagnostics`, `close_session`, `release_buffer`.
  - Boxed `[u8]` runtime bridge (`src/runtime/runtime_backend_plugin.c`): `spl_backend_plugin_run_v1`, `spl_backend_plugin_describe_v1`, `spl_backend_plugin_batch_open_v1`..`close_v1`, using `"SBP1"`/`"SBQ1"`/`"SBH1"` packet framing.
- `src/compiler/70.backend/backend_plugin/session.spl` (`BackendSession`) unifies `BuiltinBackendCompileAdapter` and `DynamicBackendAdapter` with cancellation, `FrontendBackendPairReceiptV1` admission checks, and idempotent `close()`.
- `src/compiler/70.backend/backend_plugin/plugin_search.spl` resolves exact non-globbed plugin paths across `SIMPLE_BACKEND_PLUGIN_PATH`, `<exe_dir>/lib`, `<exe_dir>/../lib/simple/backends/<triple>`, and `~/.simple/backends/<semver>/<triple>`.

### 5.2 Dynamic Loader & Admission Gaps
- `src/compiler/70.backend/backend_plugin/dynamic_loader.spl` stages the plugin into a `secure_temp_dir` as `provider.dll` (line 72, preventing Windows `LoadLibrary` `.dll`-append ambiguity), hashes it before and after `DynLib.load_checked`, and resolves `simple_backend_plugin_v1`.
  - **Gap for multi-DSO sharing:** Copying every DSO into a per-process `secure_temp_dir` defeats OS page-cache inode sharing (`Shared_Clean` / `PSS`) across 8-80 concurrent processes! Per-process staging is appropriate for untrusted/mutable plugin paths, whereas installed versioned `libcompiler_*.so` / `libsimple_rt_core.so` packs must be mapped directly from content-addressed/read-only `lib/simple/<triple>/` paths (or verified Linux `memfd`/sealed fd only when mutable staging is required).
- `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl` uses `spl_dynlib_snapshot_linux` + monotonically increasing `fcntl(F_DUPFD_CLOEXEC, floor)` in `src/runtime/runtime_dynload.c:183-195` (`simple_dynload_unique_snapshot_linux_v1`). It returns `PlatformUnavailable` on macOS, FreeBSD, and Windows, and does not verify transitive `DT_NEEDED`/import-table dependencies.
- `src/compiler/70.backend/backend/runtime_compiler.spl:1317-1404` already separates `runtime_minimal_console_c_sources_v1()` (`rt_core`) from `runtime_ui_gpu_media_c_sources_v1()` (`runtime_glfw`, `sdl2`, `sdl3`, `audio`, `renderdoc`, `directx_core`, `rocm`, `framebuffer`, `font`, `image`, `hosted_cocoa`, `hosted_win32`) via `runtime_select_c_profile_v1`. `test_kinds.spl:465` also references `libsimple_rt_core_c.a`. However, `runtime_compiler.spl` emits `.o` / `.a` only, not a shared `libsimple_rt_core.{so,dylib,dll}` with symbol export control.

---

## 6. Linker, RELRO, Relocation Hygiene & `--mode dynload` Aspect Packs

### 6.1 Linker & Relocation Posture
- `src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl` (lines 2751, 2794, 3032, 3095) and `platform_defaults.spl` (`HardeningPolicy`) enable `-Wl,-z,relro -Wl,-z,now` and `--gc-sections` for ELF executables.
- `src/compiler/80.driver/smf_elf_parser.spl:29-110` already recognizes `.data.rel.ro` / `.data.rel.ro.*` (`_is_relro_section_name`) for SMF code-blob promotion.
- Conversely, `src/compiler/80.driver/driver_build/library_unit_dynlib_v1.spl:395-441` (`library_unit_dynlib_link_flags_v1`, `library_unit_exec_rpath_flags_v1`):
  - Links ELF `.so` with `-shared -fPIC -Wl,-soname,<file> -Wl,--allow-shlib-undefined -Wl,-rpath,$ORIGIN -Wl,-rpath,$ORIGIN/lib` — **missing `-Wl,-z,relro -Wl,-z,now`, `-Wl,-Bsymbolic-functions` (or `-Bsymbolic`), `-Wl,--pack-dyn-relocs=relr` / `-Wl,-z,pack-relative-relocs`, and `-fvisibility=hidden`**.
  - Links executable consumers with `-Wl,--no-gc-sections` and `-Wl,--export-dynamic` (lines 425, 431-432), which exports *every* global symbol in the executable into `.dynsym` and bloats dynamic symbol tables and hash lookups across all shared libraries.
  - Explicitly rejects Windows (`naming.os_kind == "windows"` -> `Err("PE/COFF .dll library units are not supported without host import libraries")`, line 590-591).
- `src/compiler/70.backend/linker/link_engine_external.spl` provides `LinkRequestV1` / `LinkReceiptV1` / `LinkRecipeCacheStoreV1`, currently targeting executable outputs rather than shared-pack `.so`/`.dylib`/`.dll` + import-lib (`.lib`/`.dll.a`) recipes.

### 6.2 `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`
- `src/compiler/70.backend/linker/smf_header.spl` defines `SMF_FLAG_ASPECT_PACK`, and `smf_writer.spl:317` implements `SmfWriter.add_aspect_pack_section(data: [u8])` (`SectionType.AspectPackDirectory`, wire byte `16`).
- `src/compiler/99.loader/aspect_pack_section.spl` implements `smf_validate_optional_aspect_pack` and `smf_register_validated_aspect_pack` over `SmfReaderMemory` + `std.common.aspect_pack` (`SMFAPK1`, `APK_FLAG_ASPECT_PACK = 1`).
- `src/app/io/_CliCompile/compile_targets.spl:321-325` (`cli_native_build_dynload_pack_notice`) emits `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` unconditionally whenever `build_mode == "dynload"` and `automatic_pack_count == 0` because `driver_aot_native_output.spl` / `driver_aot_optional_packaging_v1.spl` never invokes `SmfWriter.add_aspect_pack_section` or writes a `.aspk` / `.smf` aspect-pack artifact and its `.lib.sdn` / SHA-256 admission metadata.

---

## 7. Multi-Process Tooling Consumers Inventory

All six target consumer surfaces share the compiler/runtime stack in `src/app/`:

| Consumer | Entrypoint | Current Packaging | Sharing Opportunity & Constraint |
|---|---|---|---|
| `simple` (CLI) | `src/app/cli/main.spl` (`CLI_MAIN_CLOSURE_CEILING = 1669`) | `one-binary` static | Thin host driver + `libcompiler_*` shared packs or `one-binary` release profile; `--version --json` fast path must stay `<= 3 ms`. |
| Compiler file workers | `native_build_worker` / `driver_aot_codegen_pool_v1.spl` | Spawned child processes of `simple` | 8-64 concurrent workers mapping the same `libcompiler_{front,hir,mir,codegen}` + `libsimple_rt_core` text/RODATA segments yields massive PSS savings if `Private_Dirty` relocations are near zero. |
| `simple_mcp_server` | `src/app/mcp/main.spl` (`main_lazy_dispatch`) | Separate `one-binary` Stage-5 tool (`build-phase3-phase4.shs:346`) | Long-lived resident stdio server(s) per AI IDE session; shares `libsimple_rt_core` and compiler query/diag packs (`libcompiler_front`, `libcompiler_hir`) on demand. |
| `simple_lsp_mcp_server` | `src/app/simple_lsp_mcp/main.spl` (`lsp_query_owned_process_v1.spl`) | Separate `one-binary` Stage-5 tool | Spawns `lsp_query_owned_process` children + runs resident LSP query engine; directly benefits from shared `libcompiler_{front,hir}` + `libsimple_rt_core` PSS deduplication. |
| `simple-orchestrator` | `src/app/cli/orchestrator_entry_v1.spl` + `src/app/orchestrator/` | Linked inside CLI / service command (`remote_build_service_port_v3.spl`, `host_primary_service_v5.spl`) | Coordinates distributed/remote builds and multi-session workers; requires strict ABI/SHA-256 identity pinning across host and worker processes. |
| `buildrunner` | `src/app/buildrunner/main.spl` -> `cli.spl` -> `compiler_service_adapter.spl` | Separate `one-binary` Stage-5 tool | Manages `CompilerServiceV1` + `CarbonLibPackPlanV1` + WAL journal + worker pools; shares `libcompiler_driver` and `libsimple_rt_core` and enforces `pack` generation pinning so resident workers never execute stale mapped DSOs. |

---

## 8. Existing Plan Reconciliation & Landed-vs-Remaining Delta

| Plan / Source Spec | Scope & Binding Contract | Status | Verified Rebased Tree Anchor (`origin/release/1.0.0` @ `614996471ee`) |
|---|---|---|---|
| `phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (`R01..R10`, `W0..W8`) | `R01..R04`: Phase 3 (`G-P3-HOST`) stays host-only static `one-binary` (`dev`) + `G-DYN-ONE` (`simple_backend_plugin_v1`); shared compiler packs (`libcompiler_*` + `libsimple_rt_core`) execute strictly in Phase 4 (`W8` `--p4-link-mode=dynload`, `G-P4-DEBUG`/`G-P4-RELEASE`). | **PARTIAL** | `scripts/bootstrap/build-phase3-phase4.shs:28-35,72-74` (Phase 3 static + `--p4-link-mode` flag exist); `scripts/bootstrap/phase4.shs:238-243` (hard-locks Phase 4 to `one-binary`); `src/compiler/70.backend/backend_plugin/{session.spl,dynamic_loader.spl}` (`BackendSession` + V1 C ABI landed). |
| `lib_dylib_versioning_plan.md` & `doc/05_design/compiler/lib_dylib_versioning.md` (`AC-1..AC-17`) | `LibIdentity`, `LibRefusal` enum (`AC-8`: zero `Any`, zero bare strings), `libver_admit`, `libver_platform_names` (`AC-13..AC-17`), `libver_publish_manifest` (`AC-10`), `simple.carbon-lib-packs/v1`. | **PARTIAL** | `src/compiler/80.driver/libver/{identity.spl:4-20,admit.spl:10-188,sidecar.spl:14-110,cache.spl:7-33,naming.spl:4-137,pack_plan.spl:1-200}`, `config/build/{lib_versioning.sdn,carbon_lib_packs.sdn}`; `naming.spl:59-61,125-137` still hardcodes `.a` and `cache.spl:18-33` lacks DSO/import-lib/stat-witness fields. |
| `phase3_lib_split_plan.md` | Dependency-first library packs & cycle breaking (`§1.4` row 5: `obj_taker.spl -> compiler_sffi.spl`). | **PARTIAL** | `40.mono/` and `70.backend/linker/lazy_instantiator.spl` are **absent** (`0` `compiler.mono` imports in `50.mir`/`70.backend`); live upward edge is `src/compiler/70.backend/linker/obj_taker.spl:20` -> `src/compiler/99.loader/loader/compiler_sffi.spl`. `src/lib` bidirectional SCCs remain open (`config/build/carbon_lib_packs.sdn:10-16`). |
| `phase4_whole_libraries_cli_shared_build_2026-10-27.md` & `cross_platform_dynload_remaining_plan_2026-07-10.md` | Build shared packs once per key for all scheduled Phase 4 tools; keep `parent_artifact_export` exe profile distinct; 4-OS dynload gates (`Linux`, `FreeBSD QEMU`, `macOS`, `Windows MSVC+MinGW`). | **PARTIAL** | `src/compiler/80.driver/driver_build/library_unit_dynlib_v1.spl:395-670` (POSIX `.so`/`.dylib` units landed; line `590` rejects Windows PE `.dll`); `src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl:70-96` (Linux-only `/proc/self/fd`). |
| `making_simple_competitive_with_go_native_builds_2026-12-07.md` & Carbon addendum (`BP-W4B-COMP-LINK-OPT`) | `§3` `host_components.{scv,frontend,backend,linker}` (`+runtime` additive) & `app_libraries.{core,extensions,overrides}`, `rt_core` C source split, `object_handoff_link_bridge_v1.spl` (`REQ-MEM-012`, landed in #15374). | **PARTIAL** | `src/compiler/70.backend/backend/runtime_compiler.spl:1317-1404` (`runtime_minimal_console_c_sources_v1` landed for `.a`/`.o`); `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl:1-140` (`LinkerTransportPlanV1` landed); `src/compiler/00.common/build_mode_resolver.spl` lacks `host_components` / `app_libraries` fields (`REMAINING`). |
| `immutable_views_async_init_revisions_2026-11-13.md` (`R07`, `W6`, `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>`, `phase_cell_*_v1`) | Immutable revision handles, write-once `phase_cell_*_v1` readiness cells, `FPT1` / `ProviderPinLeaseV1` generation pinning. | **LANDED (contracts) / REMAINING (DSO wiring)** | `src/compiler/00.common/data/node_lifecycle_contracts.spl:207-301` (`phase_cell_table_new_v1`, `phase_cell_declare_v1`, `phase_cell_publish_v1`, `phase_cell_fail_v1`, `phase_cell_await_v1`); `FPT1` / `ProviderPinLeaseV1` in `carbon_compiler_buildrunner_shared_memory` (`REQ-MEM-002..008`); DSO `pack_generation_id` pin wiring is `REMAINING`. |
| `aspect_facet_dynload_smf_pack_design_2026-08-04.md` & `aspect_dynload_visibility_improvement_plan_2026-10-31.md` (`SMFAPK1`) | `SMFAPK1` container + `.aspect_pack` SMF section (`wire 16`), fail-closed startup packs, Phase 4 release disables debug XRay folder-trace aspect by default. | **PARTIAL** | `src/lib/common/aspect_pack.spl`, `src/compiler/70.backend/linker/smf_writer.spl:317`, `src/compiler/99.loader/aspect_pack_section.spl:19,97`, `src/compiler/10.frontend/aspect_registry.spl:60` (`AspectDeclarationRowV2`), `src/app/cli/startup_aspect_packs.spl`; automatic producer missing -> `src/app/io/_CliCompile/compile_targets.spl:324` (`W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`). |

---

## 9. Key Local References

- `config/bootstrap.sdn`, `config/build/carbon_lib_packs.sdn`, `config/build/lib_versioning.sdn`
- `scripts/bootstrap/{build-phase3-phase4,phase4,bootstrap}.shs`, `scripts/build/build-carbon-libs.shs`
- `src/compositions/core_host_slim/{composition.spl,app/cli/startup_aspect_packs.spl}`
- `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`
- `src/compiler/00.common/build_mode_resolver.spl`, `src/compiler/00.common/data/node_lifecycle_contracts.spl`
- `src/compiler/70.backend/backend/runtime_compiler.spl`
- `src/compiler/70.backend/backend_plugin/{session.spl,dynamic_loader.spl,plugin_search.spl,abi/simple_backend_plugin_v1.h}`
- `src/compiler/70.backend/linker/{linker_wrapper.spl,link_engine_external.spl,object_handoff_link_bridge_v1.spl,platform_defaults.spl,smf_writer.spl,smf_header.spl,elf/elf_exec_writer.spl,elf/shared_object.spl,_LinkerWrapper/shared_linking.spl,_LinkerWrapper/native_linking.spl}`
- `src/compiler/80.driver/{driver_aot_native_output.spl,driver_aot_optional_packaging_v1.spl,driver_library_mode_resolution_v1.spl,driver_log_helpers.spl,smf_elf_parser.spl}`
- `src/compiler/80.driver/driver_build/{library_unit_dynlib_v1.spl,library_unit_link_v1.spl,library_unit_plan_v1.spl,library_unit_archive_v1.spl,library_unit_iface_v1.spl,object_handoff_descriptor_v1.spl}`
- `src/compiler/80.driver/libver/{identity.spl,naming.spl,sidecar.spl,admit.spl,cache.spl,pack_plan.spl,prebuilt.spl}`
- `src/compiler/99.loader/aspect_pack_section.spl`, `src/lib/common/aspect_pack.spl`, `src/app/io/_CliCompile/compile_targets.spl`
- `src/lib/nogc_sync_mut/sffi/{dynlib_exact_admission_v1.spl,dynlib_snapshot_registry_v1.spl}`, `src/runtime/{runtime_dynload.c,runtime_backend_plugin.c}`
- `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md`
- `doc/03_plan/compiler/perf/{making_simple_competitive_with_go_native_builds_2026-12-07,making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07}.md`
- `doc/03_plan/compiler/lib_dylib_versioning_plan.md`, `doc/05_design/compiler/lib_dylib_versioning.md`, `doc/03_plan/compiler/build_system/phase3_lib_split_plan.md`
- `doc/03_plan/compiler/bootstrap/{phase4_whole_libraries_cli_shared_build_2026-10-27,cross_platform_dynload_remaining_plan_2026-07-10}.md`
- `doc/03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md`
- `doc/05_design/language/aop/aspect_facet_dynload_smf_pack_design_2026-08-04.md`, `doc/03_plan/compiler/aspect_dynload/aspect_dynload_visibility_improvement_plan_2026-10-31.md`
