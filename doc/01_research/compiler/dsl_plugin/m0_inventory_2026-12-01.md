# DSL/Frontend/Backend Plugin Plan - M0 Inventory (2026-12-01)

Scope: milestone M0 of `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` (section 2, 16, 17).
Tree: `origin/release/1.0.0` (worktree branch `work/dsl-plugin-m0`). Paths are repo-relative.
Method: `git grep` scoped to compiler 10/15/20/80/99, `src/app/{lsp,cli,...}`, `src/lib/*/lsp`, `src/plugins`, `config/build`.
Not done in M0 here: link maps, startup/RSS/compile-time baselines, produced-export inspection (plan M0 bullets 3, 5) -- needs a built binary.

## 1. Hardcoded DSL / region / block name lists

Canonical custom-block set (19): `m sh sql re md html graph img schema style ui music bim cad city rtl loss lean nograd`.

| Location | Names | Decides | Consumer(s) |
|---|---|---|---|
| `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl:84-92` `parser_is_canonical_custom_block_kind` | the 19 | ident followed by adjacent `{` is a custom block | primary_expr.spl:600 (self-hosted parser) |
| `src/compiler/10.frontend/treesitter/outline_lexer.spl:15-20` `ts_is_canonical_custom_block_kind` | the 19 (copy) | outline lexer token kind 240 for `kind{` | outline_lexer.spl:236 (outline/LSP-query path) |
| `src/compiler_rust/parser/src/lexer/identifiers.rs:389+` `try_scan_custom_block` (+ `domain_blocks.rs:22`) | the 19 (hand-unrolled char matches) | seed lexer custom-block scan | Rust seed parser; the Simple copies' comment (primary_expr.spl:85) says "keep in parity" -- manual |
| `src/compiler/10.frontend/core/_ParserDecls/fn_struct_decls.spl:151-161` `is_domain_block_kind` | `arch config metadata schema style ui music bim cad city rtl` | statement-level `name {` domain decl | enum_module_body.spl:1912 |
| `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs:440` `is_domain_block_kind` | `schema style ui music bim cad city rtl` (no arch/config/metadata) | HIR lowering of domain blocks | Rust seed only (already diverges from the Simple list) |
| `src/compiler/15.blocks/blocks/registry.spl:43-67` `BlockRegistry.default()` | `m loss nograd sh sql re json md` (8) | which blocks have a BlockDefinition | `block_registry()` global (registry.spl:126), outline_lexer.spl:117 |
| `src/compiler/90.tools/fix/rules/impl_/lint_str_brace.spl:41-44` `STR_BRACE_BLOCK_KINDS` | `m sh sql schema style re rtl md music html graph img ui pc` (14; has `pc`, lacks `bim cad city loss lean nograd`) | suppress W-STR-BRACE-001 | `bin/simple lint` / fix rule |
| `src/compiler/10.frontend/domain/domain_outline.spl:56-80` `DomainSymbolProvider.for_kind` | `schema style music bim cad city rtl` | symbol kind / icon per domain | none in src (only `test/01_unit/compiler/all_regions_spec.spl`, which redeclares the classes locally) |
| `src/compiler/10.frontend/domain/domain_hardening.spl:68-74` `DomainKindRegistry` | `schema style rtl` | stable/experimental status | none in src |
| `src/compiler/10.frontend/core/dangerous_keywords.spl:11-17` | contains `loss` (plus unrelated names) | REQC002 comment requirement | frontend lint; coincidental, not a DSL list |
| `src/compiler/10.frontend/parser/treesitter/queries/injections.scm:9-340`, `highlights.scm` | `sql sh html ...` injection languages | tree-sitter injection | tree-sitter query consumers / `test/01_unit/compiler/parser/treesitter_highlights_spec.spl` |
| `src/app/vscode_extension/syntaxes/simple.tmLanguage.json:20,32,44` | `m loss nograd` only | VS Code TextMate highlight of blocks | VS Code extension |
| `src/app/vscode_extension/package.json:30` | language `.spl` only | VS Code file association | VS Code |
| `src/app/nvim_plugin/ftdetect/simple.lua:4-6`, `after/queries/simple/highlights.scm:15-18` | `.spl`; math blocks only | nvim filetype + highlight | nvim plugin |
| `src/app/interpreter/expr/__init__.spl:152-157` | `Expr.LossBlock`, `Expr.NogradBlock` | interpreter eval of DL blocks | interpreter (AST variants, not names) |
| `src/app/grammar_doc/mod.spl:137-138` | `loss`, `nograd` | keyword doc text | grammar docs |
| `src/compiler/30.types/type_infer/inference_expr.spl:1123` | comment: `loss{}`/`nograd{}` are block exprs | type inference special case | type inference |

Findings:
- The 19-name list exists in 3 places (2 Simple + Rust lexer) with manual parity; `json` is registered (registry) but NOT in the canonical lexer set, so `json{}` is not lexed as a custom block by any of them. 12 of the 19 (`html graph img schema style ui music bim cad city rtl lean`) have no BlockDefinition.
- `STR_BRACE_BLOCK_KINDS`, `is_domain_block_kind` (x2) and the registry have each drifted from the 19-set.
- LSP (`src/app/lsp/{main,lsp_query,visibility_provider_v1}.spl`, `src/lib/{nogc_sync_mut,gc_async_mut}/lsp/**`, `src/app/simple_lsp_mcp`, `src/app/md_lsp`): grep for block/region/domain/dsl names found NO hardcoded DSL names and no use of BlockDefinition hooks. Domain awareness in editors reaches only through `app.cli.query_*` -> outline (`outline_lexer.spl`), plus the editor-side grammars above.

## 2. Concrete DSL parsers / handlers

| Kind | Owner file | Grammar kind | Entry rules | File-ext form |
|---|---|---|---|---|
| `m` | `15.blocks/blocks/builtin_blocks_math.spl:157-` (`MathBlockDef`, LexerMode.Math) | foreign (math syntax: `^`, transpose, implicit mul) | `parse_payload`, `lex`, `parse_full`, `treesitter_outline`, `highlight`, `skip_policy` | none |
| `loss` | same file :236 (`LossBlockDef`, Math) | foreign math | same hooks | none |
| `nograd` | same file :308 (`NogradBlockDef`, Math) | foreign math | same hooks | none |
| `sh` | `builtin_blocks_shell.spl:28` (`ShellBlockDef`, Raw) | foreign (shell) | `parse_payload`, `highlight` (others default) | `.shs` (separate parser, below) |
| `md` | `builtin_blocks_shell.spl:170` (`MarkdownBlockDef`, Raw) | foreign (markdown text) | `parse_payload`, defaults | none |
| `sql` | `builtin_blocks_data.spl:29` (`SqlBlockDef`, Raw); helper `parse_sql_query` in `builtin_blocks_helpers.spl` | foreign (SQL) | `parse_payload`, `highlight`, `completions` (only block with completions) | none (`.sql` not routed) |
| `re` | `builtin_blocks_data.spl:203` (`RegexBlockDef`, Raw) | foreign (regex) | `parse_payload`, `highlight` | none |
| `json` | `builtin_blocks_data.spl:359` (`JsonBlockDef`, Raw; `builtin_blocks_json_{bridge,ctor}.spl`) | foreign (JSON) | `parse_payload`, defaults | none |
| `html graph img schema style ui music bim cad city rtl lean` | no BlockDefinition; lexed as custom block, domain stubs in `10.frontend/domain/*` (outline/contract/theme helper classes, not parsers); Rust `parser/src/domain_blocks.rs` parses `schema/style/ui/music/bim/city/cad/rtl` keyword forms | n/a | Rust-only parse of `kw Name:` form | none |
| SDN | `src/lib/common/sdn/parser.spl:32` `parse`, :182 `parse_with_issues`, :194 `parse_with_spans_and_issues`, :1199 `parse_untrusted` | foreign, passive data (own parser, `SdnValue`) | document parse | `.sdn` |
| SHS (shell scripts) | `src/os/apps/shell/shell_script.spl:641` `ScriptEngine.parse_file`/`parse` | foreign POSIX-ish shell | script parse -> `[Stmt]` | `.shs` (3787 tracked files) |
| IRDSL | `src/compiler/70.backend/irdsl/parser.spl:27` `IrDslParser`, :134 `parse_irdsl_file(content)` | foreign instruction-definition syntax | whole file -> `[IrInstruction]` | `.irdsl` (0 tracked files; only a spec) |
| SUI | `src/compiler_rust/parser/src/sui_parser.rs` (seed only); `src/app/web/main.spl` drives `simple web build <file.sui>` | foreign (server+client+template mix) | file | `.sui` (3 tracked files, all under compiler_rust) |
| SQL engine (not a block) | `src/lib/nogc_sync_mut/db/dbfs_engine/sql_parser.spl` (+ `pure_sql`) | foreign SQL runtime engine | statements | none |
| Simple | frontend parser (`10.frontend/core`), Rust seed parser | host | module/expr | `.spl` |

No handler is "simple-compatible" (all are foreign). Plan 16.2 candidates that could be Simple-callable already: none have a handler today.
Dialect seam: `80.driver/parse_dialect_adapters_v1.spl:217-276` provides Simple and SDN providers only; the shell adapter is explicitly absent (header lines 25-30, `StmtKind` collision with `os.apps.shell.shell_script`); `parse_result_provider_seam_v1.spl:80-103,429` is the request/result seam.
Plugin-block path (already exists): `src/compiler/15.blocks/plugin_startup.spl` (C plugin blocks via `register_block(proxy)` at :331, `register_simple_plugin` hooks) -- only runtime registration; per `blocks/easy.spl:34-44` a later literal in the same unit is not lexable.

## 3. File-extension routing

| Where | Entries | Notes |
|---|---|---|
| `src/compiler/99.loader/module_resolver/types.spl:84-114` `EXTENSION_CONFIGS` | `spl simple sscript` (Standard), `ssh` (Shell), `sdn` (Data) | **`ssh`, not `shs`**; no `sql sui irdsl shs`. Accessors `get_extension_config/get_file_mode/get_compiler_backend` (:117-141). Re-exported at `module_resolver/__init__.spl:21,29-31`. NO production caller outside the re-export; only user is `test/01_unit/compiler/contract/compiler_non_optional_nil_return_spec.spl:64-75`. |
| `src/compiler_rust/compiler/src/module_resolver/types.rs:51-83` | `spl simple sscript shs sdn` | Seed table uses `shs`; Simple table uses `ssh` -- the inconsistency noted in plan 16.4. Repo has 3787 `.shs`, 0 `.ssh` files. |
| `src/compiler/80.driver/main.spl:60-67`, `init.spl:39-49`, `driver_types.spl:680`, `driver_orchestration.spl:606` | compile-mode aliases `sdn|s|data` | mode name, not an extension table |
| ~30 ad-hoc `ends_with(".spl")` in `src/app/cli/*`, `00.common/module_path_naming.spl:239,331-333` (`.spl`/`.sdn`), `20.hir/.../module_surface_source_identity.spl:344`, `35.semantics/lint/deterministic_ai_rules.spl:44` and `90.tools/fix/rules/impl_/lint_script_language.spl:63` (`.shs`/`.sh`) | spl, sdn, shs | independent switches, none consult the table |
| `app/web/main.spl:11-14` | `.sui` | CLI help/dispatch only |
| editors: vscode `package.json:30`, nvim `ftdetect/simple.lua:4` | `.spl` only | |

## 4. Registry / catalog / hook callers

| Symbol | Constructed/called by | Notes |
|---|---|---|
| `BlockRegistry.default()` (`registry.spl:43`) | `blockregistry_default()` (:96), `block_registry()` global (:126-137) | direct callers outside 15.blocks: none found via `git grep` in compiler/app/lib |
| `block_registry()` | `10.frontend/treesitter/outline_lexer.spl:117` (`TreeSitter` ctor with `has_registry: true`; other ctors at :87,:146 use `BlockRegistry.new()` + `has_registry: false`), `15.blocks/blocks/mod.spl:183-201`, re-export `15.blocks/__init__.spl:11` | the only compiler consumer of the registry is the outline path; `outline.spl:745` `reg.lookup(block.kind)` -> `skip_policy()` / `treesitter_outline()` |
| `register_block` | `blocks/easy.spl:34` (doc), `plugin_startup.spl:331`, `testing.spl:205` | runtime registration only |
| `BlockResolver` / `resolve_blocks*` | `blocks/resolver.spl` (takes a registry) | no non-test callers found |
| `UnifiedRegistry.from_config(BlockRegistry...)` | `blocks/unified_registry.spl:49-83`; spec `unified_registry_bootstrap_source_spec.spl` | no non-test callers found |
| `SessionBlockCatalog`, `SessionCatalogBuilder`, `DomainRegionSpec`, `ExtensionDialectSpec` | `blocks/session_catalog.spl:61-232` only; used in `test/01_unit/compiler/blocks/session_catalog_spec.spl` and `test/03_system/app/verify/feature/deterministic_architecture_spec.spl` | **zero production callers**; catalog is unwired from parser and outline |
| `BlockDefinition` hooks `highlight/completions/hover/signature_help` | defined `definition.spl:147-172`; implemented in builtin_blocks_*; builder `builder.spl:52,389`; `highlighting.spl` helpers via `utils.spl:24` | **no LSP/CLI consumer**; only specs |
| `BlockDefinition.treesitter_outline/skip_policy` | `outline.spl:61-62,745+` | the only live hook consumers |
| LSP | does not construct any registry/catalog | |

## 5. Backend plugin side

Loader descriptor vs C admission:
- `70.backend/backend_plugin/loader.spl:62-76` (`load_dynamic_backend_v1`): builds the descriptor locally from the REQUEST: backend `request.backend_name`, impl `"dynamic-bridge-v1"`, roles `[request.role]`, **targets `[request.target]`**, caps `request.required_capabilities`, all-ops vtable, attestation `backend_capability_attestation_bridge_projected_v2()` (Unknown/synthetic, comment :63-65). Rejects any CPU `features` (:55-57). `load_backend_with_descriptor_v2` (:81+) refuses bridge-projected descriptors (:90-91) and needs a real descriptor via `backend_plugin_attested_target_context_v2`.
- `src/runtime/runtime_backend_plugin.c:159-167` `bridge_descriptor_admits` checks role bit (roles 1..2 only), capability superset, MIR ABI digest -- **target list not matched** (comment :157-158 "targets_wire is a provider-defined list; see the bug doc"); called at :214 and :243 (status 110). ABI header field `targets_wire` at `abi/simple_backend_plugin_v1.h:72`.
- Gap: because the Simple side echoes the request target and the C side never compares `targets_wire`, no layer checks a provider's own target claim in the dynamic V1 path (the only provider-attested path is `load_backend_with_descriptor_v2`, which needs a descriptor transported from C that the bridge does not currently return).

CUDA config:
- `config/build/backends_cuda.sdn:3-4,10-12`: entry `src/plugins/backend_cuda/cuda_backend.spl`; comment claims `provider_entry.spl` "is not written yet".
- `src/plugins/backend_cuda/provider_entry.spl` EXISTS: exports `simple_portable_source_emit_v1` (@export C, lines 16-18) using `CudaBackend` with `CodegenTarget.CudaPtx`. **The config entry is stale.** `backends_rocm.sdn:11` (`backend_hip/provider_entry.spl`) and `backends_wasm.sdn:10` already use provider_entry; c/vhdl/vulkan still point at backend files (`backends_c.sdn:12`, `backends_vhdl.sdn:12`, `backends_vulkan.sdn:12`).
- The exported symbol is NOT `simple_backend_plugin_entry_v1`; it needs the C shim `70.backend/backend_plugin/abi/provider_portable_source_entry_v1.c` (defines `SIMPLE_PORTABLE_PROVIDER_BACKEND`, calls the emit symbol at :29,:93), linked by `80.driver/driver_source_provider_shared_link_v1.spl:17,41-42` (backend list includes cuda). Whether `build/backends/host/backend_cuda-v1.so` built from either entry exports the V1 entry symbol is unverified (M0 produced-export inspection pending).
- `src/app/build/targets/backend_contracts.spl:183` hardcodes the opt-in group list `backends_c/cuda/rocm/vhdl/vulkan` -- `backends_wasm` (also `default: false`) is not checked.
- `selected_cuda_backend.spl:10` pins `selected_cuda_backend_mode_v1() -> "static"` in `src/plugins/backend_registry/`.

`src/plugins/backend_registry/full_static_backend_ports.spl:1-17` imports (12 implementations/adapters): `LlvmLibCodegenAdapter` (plugins.backend_llvm_lib), `CCodegenAdapter` (backend_c), `WasmCodegenAdapter` (compiler.backend), `NativeCodegenAdapter` (backend_native), `HipBackend` (backend_hip), `OpenClBackend` (backend_opencl), `VulkanCodegenBackend` (backend_vulkan), `LeanBackend` (backend_lean), `BylBackend` (compiler.backend), `VhdlBackend` (backend_vhdl), `IrTcCodegenAdapter` (compiler.backend), `LuaCodegenAdapter` (backend_lua); plus 5 contract imports (backend_port, iface_id, mir_instructions, codegen_types, backend_types). CUDA is NOT imported here (comes via `selected_cuda_backend.spl` -> `cuda_backend_port`); `backend_tla` is not imported.

Driver name lists (second hardcoded-name family): `80.driver/driver_backend_plugin_selection.spl:48-60` (`driver_aot_uses_versioned_backend`: name -> is-legacy-lane), :128-137 (`driver_portable_mir_backend_v1`: alias -> canonical), :140-149 (`..._output_extension_v1`: canonical -> extension). Same alias sets spelled in three `match` blocks; also `driver_source_provider_shared_link_v1.spl:17` (9 names).

## 6. Existing specs

- Blocks: `test/01_unit/compiler/blocks/{block_definition_three_level,block_outline_info,block_owner_examples,block_skip_policy,builder_api,builder_api_basic,builder_default_parser,builtin_blocks_helpers_types,easy_api,easy_api_basic,error_span_native_contract,highlighting_native_contract,math_implicit_mul_precedence,pre_lex_info,pre_lex_per_dsl,session_catalog,testing,testing_framework,typed_parser_highlighting,unified_registry_bootstrap_source,utils,utils_basic}_spec.spl`; `test/01_unit/compiler/custom_blocks_easy_api_spec.spl`.
- Domain/regions: `test/01_unit/compiler/all_regions_spec.spl` (self-contained, redeclares classes); `test/01_unit/app/cli/query_outline_domain_blocks_spec.spl`; `test/01_unit/app/cli/query_outline_*_spec.spl`.
- Plugin blocks: `test/03_system/feature/plugin/{custom_block_plugin,plugin_startup_block}_spec.spl` (duplicated under `test/feature/plugin/`); `test/03_system/app/verify/feature/deterministic_architecture_spec.spl`.
- Parser/tree-sitter: `test/01_unit/compiler/parser/treesitter_{highlights,lexer,lexer_real,parser,parser_real,query,incremental,error_recovery,member_dispatch}_spec.spl`, `test/01_unit/compiler/frontend/treesitter_heuristic_optional_binding_spec.spl`.
- Dialect seam: `test/01_unit/compiler/driver/{parse_dialect_identity_and_adapters_v1,parse_result_provider_seam_v1,frontend_portable_source_authority}_spec.spl`.
- IRDSL: `test/01_unit/compiler/irdsl/parser_validator_spec.spl`. No SDN-parser or SHS-parser spec was located under these dirs (not exhaustively searched).
- Extension table: `test/01_unit/compiler/contract/compiler_non_optional_nil_return_spec.spl` (only); `test/01_unit/compiler/module_resolver/*` and `deep/module_resolver_{1,2,3}_spec.spl` cover path resolution, not the extension table.
- Backend plugin: `test/01_unit/compiler/backend_plugin/{backend_plugin_contract,backend_plugin_kpf_adapter,backend_plugin_phase3_closure,backend_plugin_transport,builtin_adapter,builtin_feature_acceptance_gate,collection_run_context,dynamic_aot_admitted_parity,dynamic_loader,dynamic_object_path_transport,dynamic_provider_content_identity,enum_membership,loader_session,portable_mir_*_codec,receipt_payload,session_authority_v2,target_context_v2,vhdl_catalog_declarations_codec}_spec.spl`, `kpf_worker/worker_placement_parity_spec.spl`, shell tests `backend_plugin_v1_{abi_contract,native_bridge,windows_bridge}_test.shs`, fixtures `fixtures/backend_plugin_v1_*.c`; `test/01_unit/compiler/backend/{backend_plugin_search_spec.spl,cuda_backend_port_spec.spl,backend_plugin_failure_diagnostics_source_contract_test.shs}`; `test/01_unit/compiler/codegen/cuda_backend_intensive_contract_spec.spl`; `test/01_unit/app/build/provider_entry_spec.spl` (build-group provider entries); `test/01_unit/compiler/extension_sdk/target_preflight_spec.spl`.

## 7. First slices (no new framework)

1. One canonical custom-block name list for the frontend. Put `canonical_custom_block_kinds() -> [text]` and `is_canonical_custom_block_kind(kind)` in the already-shared `src/compiler/10.frontend/block_types.spl` (imported by outline_lexer.spl:12 and generic by plan 4.3). Switch consumers: `primary_expr.spl:84` (delete local fn, call shared), `outline_lexer.spl:15` (delete), `lint_str_brace.spl:41` (derive from it; keep `pc` as explicit extra only if intended, fixes drift). Add one spec asserting the list equals the Rust `try_scan_custom_block` set (19). Removes 3 of the lists; Rust lexer stays the seed's own copy, pinned by the spec.
2. One extension table. In `99.loader/module_resolver/types.spl:84` add the missing `shs` entry (Shell) alongside `ssh` (keep as compat), mirroring `types.rs:51-83`, and add a spec that Simple and Rust tables agree (read `types.rs` entries). Then switch the shell-extension checks `35.semantics/lint/deterministic_ai_rules.spl:44` and `90.tools/fix/rules/impl_/lint_script_language.spl:63` to `get_file_mode(ext) == SourceFileMode.Shell` if layering allows (99.loader is above 35/90 numerically; if not, hoist `EXTENSION_CONFIGS` into `00.common` and re-export from the loader). Consumers today: none in production, so this slice mostly fixes truth and pins parity.
3. Backend name/build config single source. (a) Collapse the 3 alias `match` blocks in `driver_backend_plugin_selection.spl:48-149` into one `[(alias, canonical, extension, legacy_lane)]` table in that file, consumers = `driver_aot_uses_versioned_backend`, `driver_portable_mir_backend_v1`, `driver_portable_mir_output_extension_v1`. (b) In the same change set `config/build/backends_cuda.sdn:12` entry to `src/plugins/backend_cuda/provider_entry.spl` (matches rocm/wasm; `provider_entry_spec.spl` is the gate) and replace the hardcoded group list at `app/build/targets/backend_contracts.spl:183` with the `config/build/backends_*.sdn` files actually present (adds `backends_wasm`). Verify the produced `.so` export before flipping CUDA (M0 item).

Deferred (needs design, not a list swap): wire `SessionBlockCatalog`/`BlockRegistry` into the parser and outline path; descriptor-transport + `targets_wire` matching in `runtime_backend_plugin.c:159`.
