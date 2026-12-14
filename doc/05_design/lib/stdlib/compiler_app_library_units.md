# Library Units for `src/compiler` and `src/app`

**Status:** design proposal plus a graph gate. Only the unit map, the
baselines and the checker are added; no file moves and no `simple.sdn` change.
2026-12-10.
**Owner rules (2026-12-07, 2026-12-10):** split by meaning (domain or layer),
never only for size; units form a DAG and read their dependencies through
interfaces; no files move, manifests list their sources; the whole build and
every unit fit in 6 GB; lands on `release/1.0.0`.
**Measured at:** `release/1.0.0` `35f89a3215e`. The partition was first
measured on `work/lib-split-stage1-moves-20261210` `9b2cf574af4`, the Stage 1
branch that moves `debug`, `dap`, `lsp`, `mcp`, `test_runner` and `gpu_lane`
from `src/lib` into `src/app/<domain>/<tier>/`; it landed as PR #15916 (last
move `3664c44fff9`). Release drift since then added one sub-app
(`liquid_showcase`, mapped to `app-ui`, one new back edge into `app-cli`) and
moved `src/lib/io_runtime.spl` from `std-rt-base` to `std-io-sffi` (the
Stage 0 map split `rt_prims` out of it), which rewrote the std dependency rows
of 9 units.
If the tree drifts, rerun
`check-compiler-app-unit-graph.shs --generate-baseline` and review the diff.
**Builds on:** `doc/05_design/lib/stdlib/semantic_library_units.md` (the std
partition; this file is the compiler and app half that its §6 Stage 3 calls
for) and `doc/05_design/compiler/incremental_build/library_unit_build_and_link.md` (unit model,
`iface.sdn`, link set).

`src/compiler/simple.sdn` declares one library, `simple-compiler`, that
excludes `00.common/**`. That layer is already its own manifest,
`simple-compiler-common`, the first island of the critical-hardening plan.
`src/app/simple.sdn` declares one application, `simple-app`. This design
divides the two into **56 units**: 23 compiler units along the numbered
layers (one of them, `c-scv`, reserved and empty until `scv` moves in, §7
Q3), and 33 app units that group the 305 sub-app directories by domain.
No unit holds more than 300 code modules. Today 49 of the 55 populated units sit in one cycle
through 279 back-edge import lines and 58 compiler-to-app imports (§4). The
DAG exists only after those edges are cut.

## 1. What was measured

The import graph comes from `scripts/check/check-compiler-app-unit-graph.shs
--dump`. It reads the same line forms as the Stage 0 checker (`use`,
`use lazy` with a name list, `import`, `export use`, `pub use`,
`from M import`, the `export .. from M` forms, `export M.{..}`, `mod X`).

**Which resolver.** Three resolvers exist and they disagree (§8). The gate
models the one the self-hosted compiler builds its native closures with,
Stage 2+ and the per-unit builds included:
`_driver_resolve_entry_import` in `80.driver/driver_entry_closure_core.spl`,
the checkout resolver that `driver_resolve_closure_import_v1` ("THE
closure-import resolver") falls back to. `99.loader` `resolution.spl` is not
it: outside its own package it is imported only for `var_resolution`, and its
`resolve_from_base` cannot resolve `compiler.core.*` (no numbered-compiler
table, no terminal-segment stripping), a spelling the driver itself uses.
For one spelling the model tries:

1. leading dots: the importer's directory, one level up per extra dot;
2. the path under the checkout root, `src/` and the importer's directory, as
   `<p>.spl`, `<p>/__init__.spl`, `<p>/mod.spl`, then through `NN.<seg>`
   directories (an ambiguous `NN.<seg>` is a miss);
3. the numbered-compiler table `module_numbered_compiler_candidates_v1`
   (`compiler.core` is `10.frontend/core`, `compiler.mir_opt.X` is
   `60.mir_opt/mir_opt/X` then `60.mir_opt/X`, `linker` is
   `70.backend/linker`);
4. `src/lib` and its families (for `std.` paths, without the prefix, then
   through numbered directories);
5. the dotted application table (`app.ui.render` is `src/app/ui.render`).

When no step finds the spelling, the last segment is dropped and the steps
run again (`use module.item`), down to one segment. Stripping that reaches
a single-segment namespace facade (`src/app/__init__.spl`,
`src/compiler/__init__.spl`, `src/lib/sdn/__init__.spl`) binds only when that
facade names the dropped item; otherwise the spelling is unresolved
(2026-12-10, `closure_resolver_stale_module_binds_root_facade_2026_12_10`).
Before that fix 94 lines bound a root facade because their module was
missing; 91 were re-pointed and 3 have no target anywhere (§8). `src/lib`
targets are assigned to std units by the Stage 0 map
(`check-lib-unit-graph.shs --emit-assignment`, added here; its own verdict is
unchanged).

All figures in §1-§4 were re-measured on 2026-12-10 with this model, after
the root-facade fix, on release `972e3804c63` plus the fix. Code counts use the
loose facade rule and reproduce the previous table for every unit whose file
set did not change. Closures follow `src/lib` -> `src/lib` edges but not std
files that import compiler or app modules.

| Fact | Value |
|---|---|
| `.spl` files | 8,034: compiler 3,005, app 5,029 (the task brief's 2,968 / 4,062 predate the Stage 1 moves) |
| code files (not pure facades; loose facade rule of the std design) | 7,333 |
| import lines | 34,785; 34,437 resolved |
| unresolved | 126 (0.4%), ratcheted row by row (`compiler_app_unresolved_baseline.txt`) |
| external | 222 lines into roots that are not units: `src/os` 168, `src/plugins` 43, `src/tooling` 5, `test` 4, `src/compositions` 2 |
| cross-unit file edges between compiler/app units | 7,016 in 424 unit pairs |
| edges into std units | 12,360 (compiler 2,825, app 9,535) |

Candidate units before splitting, as files / code files:

- **Compiler layers.** 00.common 252/235, 10.frontend 231/217, 15.blocks
  45/38, 20.hir 144/134, 25.traits 11/9, 30.types 73/63, 35.semantics
  253/235, 50.mir 204/197, 55.borrow 17/15, 60.mir_opt 102/93, **70.backend
  487/467**, **80.driver 533/506**, 85.mdsoc 162/120, **90.tools 335/309**,
  95.interp 23/16, 99.loader 89/79.
- **Compiler, outside the layers.** `bootstrap_admission` 20, `test*` 12,
  `kernel_plugin_adapter` 5, `weaving` 1, 6 root files.
- **Largest sub-apps.** **llm_caret 951/943** (claude_full 760), debug
  292/250, test_runner 269/149, mcp 212/174, cli 170/166, build 150/150,
  office 123/123, test 115/113, io 114/86, lsp 104, interpreter 98,
  test_runner_new 89, pkg 83, devhub 83, scv 79, bootstrap_builder 67,
  dap 65, llm_dashboard 65.
- **The rest.** 211 of the 305 sub-app directories with sources are imported
  by no other sub-app (one command each), and 94 have importers. `app.io` alone is imported by 144
  sub-apps.

## 2. The partition

56 units (55 populated; `c-scv` is empty, §7 Q3). Compiler units are named `c-<layer>`, app units `app-<domain>`; a
std unit keeps its Stage 0 name with a `std-` prefix.

Columns:

- **L**: level, the longest forward-dependency path; units of one level build
  concurrently.
- **files** / **code**: `.spl` files, and the ones that are not pure facades.
- **ext**: distinct modules of other units imported directly, std included.
- **closure**: modules in the transitive import closure over compiler, app
  and `src/lib`, back edges included. This is what a unit compile holds today,
  without interface-only reading.
- **back** / **up**: back-edge and compiler-to-app import lines the unit
  holds.
- **main sources**: the largest directories, with file counts.

Rows are in unit order, and an import from a unit to a later unit on the same
side is a back edge. The complete assignment is
`scripts/check/lib_unit_graph/compiler_app_unit_map.txt` (`path` lines,
longest match wins).

| L | unit | files | code | ext | closure | back | up | main sources |
|---|---|---|---|---|---|---|---|---|
| 0 | `c-common` | 252 | 235 | 69 | 743 | 19 | 0 | 00.common/cache_contract 63, 00.common (root) 61, 00.common/assurance 28, 00.common/data 22, 00.common/structural_contracts 14, 00.common/cache 12, 00.common/diagnostics 10 +11 more |
| 1 | `c-frontend` | 231 | 217 | 105 | 758 | 21 | 2 | 10.frontend/core 129, 10.frontend (root) 42, 10.frontend/desugar 12, 10.frontend/cache_artifact 11, 10.frontend/treesitter 8, 10.frontend/parser 6, 10.frontend/c_import 4 +6 more |
| 2 | `c-blocks` | 45 | 38 | 21 | 279 | 0 | 0 | 15.blocks/blocks 41, 15.blocks (root) 4 |
| 3 | `c-hir` | 144 | 134 | 96 | 527 | 30 | 0 | 20.hir/hir_lowering 62, 20.hir (root) 46, 20.hir/target_hir 12, 20.hir/inference 7, 20.hir/generated 6, 20.hir/exhaustiveness 5, 20.hir/archive 2 +2 more |
| 4 | `c-traits` | 11 | 9 | 8 | 444 | 0 | 0 | 25.traits (root) 11 |
| 5 | `c-types` | 73 | 63 | 34 | 527 | 6 | 0 | 30.types (root) 41, 30.types/type_infer 18, 30.types/type_system 4, 30.types/generic_subst 3, 30.types/_TypeLayout 3, 30.types/type_check 2, 30.types/units 2 |
| 6 | `c-semantics` | 253 | 235 | 117 | 823 | 1 | 0 | 35.semantics/lint 96, 35.semantics (root) 59, 35.semantics/perf 27, 35.semantics/param_effects 15, 35.semantics/union_normalize 10, 35.semantics/perf_facts 9, 35.semantics/enum_contract 8 +7 more |
| 7 | `c-mir` | 204 | 197 | 104 | 680 | 9 | 0 | 50.mir (root) 96, 50.mir/hwir 47, 50.mir/_MirLowering 34, 50.mir/_MirLoweringExpr 23, 50.mir/array_move 2, 50.mir/admission 1, 50.mir/mir 1 |
| 8 | `c-borrow` | 17 | 15 | 14 | 462 | 0 | 0 | 55.borrow/borrow_check 12, 55.borrow/gc_analysis 5 |
| 8 | `c-mir-opt` | 102 | 93 | 39 | 645 | 6 | 0 | 60.mir_opt/mir_opt 79, 60.mir_opt (root) 12, 60.mir_opt/hwir_opt 9, 60.mir_opt/_OptimizationPasses 2 |
| 6 | `c-backend-linker` | 186 | 183 | 77 | 793 | 9 | 1 | 70.backend/linker 186 |
| 9 | `c-backend` | 301 | 284 | 197 | 1765 | 10 | 1 | 70.backend/backend 226, 70.backend (root) 30, 70.backend/backend_plugin 19, 70.backend/lowering 6, 70.backend/processing 6, 70.backend/baremetal 5, 70.backend/irdsl 4 +3 more |
| 10 | `c-driver-cache` | 216 | 207 | 237 | 1681 | 54 | 0 | 80.driver/cache 183, 80.driver/smf 14, 80.driver/action_graph 9, 80.driver/shb 7, 80.driver/sif 3 |
| 11 | `c-driver-build` | 68 | 66 | 157 | 1487 | 19 | 0 | 80.driver/driver_build 68 |
| 12 | `c-driver` | 274 | 257 | 536 | 1921 | 1 | 1 | 80.driver (root) 229, bootstrap_admission (root) 16, 80.driver/libver 8, 80.driver/watcher 7, kernel_plugin_adapter (root) 5, bootstrap_admission/signature_owner_diagnostic 4, 80.driver/backend 2 +2 more |
| 11 | `c-mdsoc` | 163 | 121 | 14 | 603 | 0 | 0 | 85.mdsoc/feature 60, 85.mdsoc/transform 30, 85.mdsoc/types 15, 85.mdsoc/construct 12, 85.mdsoc (root) 11, 85.mdsoc/weaving 9, 85.mdsoc/adapters 7 +6 more |
| 10 | `c-tools-gen` | 84 | 78 | 23 | 611 | 0 | 2 | 90.tools/sffi_gen 73, 90.tools/header_gen 7, 90.tools/ffi_gen 2, 90.tools/sffi_audit 2 |
| 13 | `c-tools` | 251 | 231 | 226 | 2219 | 0 | 50 | 90.tools/lint 61, 90.tools/fix 44, 90.tools/verify 42, 90.tools/duplicate_check 24, 90.tools (root) 17, 90.tools/leak_check 13, 90.tools/stats 12 +7 more |
| 11 | `c-interp` | 23 | 16 | 38 | 789 | 0 | 1 | 95.interp/interpreter 10, 95.interp/execution 6, 95.interp (root) 6, 95.interp/load_facade 1 |
| 13 | `c-loader` | 89 | 79 | 86 | 1846 | 0 | 0 | 99.loader (root) 43, 99.loader/loader 22, 99.loader/completeness_seal 8, 99.loader/module_resolver 6, 99.loader/settlement 5, 99.loader/provider_admission 3, 99.loader/runtime 2 |
| 10 | `c-api` | 5 | 0 | 5 | 459 | 0 | 0 | (root) 5 |
| 13 | `c-fixtures` | 13 | 10 | 5 | 1498 | 0 | 0 | test (root) 7, test_pkg (root) 3, test_module (root) 2, (root) 1 |
| 14 | `app-io` | 126 | 96 | 180 | 2059 | 23 | 0 | io 114, protocol 5, utils 5, common 1, i18n 1 |
| 15 | `app-ui-render` | 27 | 24 | 22 | 838 | 7 | 0 | ui.render 23, ui.none 4 |
| 16 | `app-ui` | 293 | 240 | 222 | 1343 | 3 | 0 | wm_compare 47, ui 42, ui.web 33, wm_compare_host 24, ui_showcase 19, gui_perf 17, ui.chromium 14 +21 more |
| 15 | `app-compile` | 139 | 130 | 105 | 1885 | 4 | 0 | compile 24, startup 21, compiler_perf 19, compiler_entrypoint 15, desugar 14, optimize 12, compiler_schema 10 +13 more |
| 15 | `app-ffi-gen` | 56 | 54 | 16 | 238 | 0 | 0 | ffi_gen.specs 41, ffi_gen 10, wrapper_gen 3, ffi_gen.templates 1, sffi_gen.templates 1 |
| 15 | `app-scv` | 88 | 87 | 139 | 1956 | 0 | 0 | scv 79, jj 7, vcs 2 |
| 15 | `app-debug` | 294 | 251 | 67 | 921 | 0 | 0 | debug 293, (root) 1 |
| 16 | `app-test-runner` | 423 | 287 | 200 | 1538 | 4 | 0 | test_runner 269, test_runner_new 89, test_daemon 36, gpu_lane 17, test_audit 5, (root) 4, remote_test 2 +1 more |
| 17 | `app-spipe` | 201 | 175 | 135 | 2124 | 6 | 0 | spipe 42, traceability 40, spipe_knowledge_provider 39, doc_coverage 31, spipe_docgen 18, doc 15, feature_doc 8 +5 more |
| 18 | `app-tracking` | 48 | 46 | 39 | 1787 | 0 | 0 | stats 21, bug 11, query_error_pattern_gen 6, bug_resolve 3, bug_add 1, bug_closure_check 1, bug_gen 1 +4 more |
| 17 | `app-os` | 73 | 70 | 91 | 2098 | 0 | 0 | itf 26, nvme_spec_import 8, simpleos_gpu_host 6, hal_provider 5, isa_registry 3, qemu 3, sim 3 +15 more |
| 17 | `app-dap` | 158 | 131 | 105 | 2004 | 2 | 0 | dap 65, mcpgdb 24, debug_broker 22, cli_debug 17, leak_check 8, leak_finder 8, counterpart 6 +4 more |
| 16 | `app-lint` | 65 | 57 | 104 | 2156 | 1 | 0 | verify 17, check 16, lint 14, audit 5, any_audit 4, fix 2, ponytail 2 +5 more |
| 0 | `app-caret-commands` | 214 | 213 | 0 | 214 | 0 | 0 | llm_caret/claude_full/commands 214 |
| 0 | `app-caret-components` | 250 | 250 | 2 | 252 | 2 | 0 | llm_caret/claude_full/components 250 |
| 15 | `app-caret-core` | 296 | 296 | 23 | 455 | 0 | 0 | llm_caret/claude_full/utils 146, llm_caret/claude_full/bridge 31, llm_caret/claude_full/tools 28, llm_caret/claude_full/cli 19, llm_caret/claude_full/ink 18, llm_caret/claude_full/services 16, llm_caret/claude_full/constants 11 +12 more |
| 19 | `app-build` | 230 | 225 | 142 | 2473 | 4 | 0 | build 150, sj 13, sj_daemon 13, toolingd 10, cache_gateway 7, _cg 7, depgraph 5 +12 more |
| 19 | `app-bootstrap` | 114 | 113 | 164 | 1986 | 5 | 0 | bootstrap_builder 67, buildrunner 44, bootstrap_adhoc 3 |
| 18 | `app-mcp` | 219 | 181 | 128 | 1322 | 7 | 0 | mcp 212, serial_mcp 3, spipe_mcp 2, llm_diag_hook 1, t32_mcp_server 1 |
| 19 | `app-llm` | 32 | 31 | 47 | 651 | 0 | 0 | llm_runtime 14, slop 11, lms 2, svllm_pack 2, brief 1, llm_process_gen 1, lms_simple 1 |
| 20 | `app-orchestrator` | 80 | 76 | 173 | 2449 | 5 | 0 | orchestrator 47, simple_process_manager 14, provider_cli 5, daemon 2, macos_sandbox_worker 2, macos_xpc_bundle 2, proton_session_plan 1 +7 more |
| 15 | `app-servers` | 11 | 11 | 35 | 243 | 1 | 0 | mail_server 3, postgres_mimic_server 3, mail_credentials 1, redis_server 1, saml 1, ssecd 1, ssod 1 |
| 20 | `app-web` | 268 | 256 | 250 | 3219 | 6 | 0 | devhub 83, llm_dashboard 65, browser 28, portal 23, dashboard 18, dev_server 13, hosted_apps 9 +7 more |
| 21 | `app-pkg` | 166 | 164 | 112 | 2018 | 0 | 0 | pkg 83, spm 26, release 24, package 8, package.registry 8, domain_packs 3, slang_pack 3 +9 more |
| 0 | `app-enterprise` | 38 | 38 | 36 | 203 | 0 | 0 | enterprise 28, enterprise_store_app 10 |
| 17 | `app-game` | 30 | 30 | 78 | 663 | 0 | 0 | sfm_samples 11, game 7, simple_lab 6, game.breakout 2, game.rollball 1, model3d 1, spritesheet 1 +1 more |
| 18 | `app-interpreter` | 107 | 93 | 39 | 1890 | 0 | 0 | interpreter 98, jupyter_kernel 5, repl 3, js 1 |
| 22 | `app-tools` | 36 | 34 | 59 | 1906 | 0 | 0 | mem 4, perf 3, profiling 3, sdn 3, diff 2, env 2, item5_perf 2 +12 more |
| 23 | `app-test` | 193 | 186 | 241 | 2864 | 0 | 0 | test 115, zz_repro_classreg 17, sspec_maintain 16, spec_to_spipe 11, play 10, browser_qual 3, replay 3 +14 more |
| 24 | `app-cli` | 195 | 187 | 643 | 4369 | 9 | 0 | cli 170, tools 7, plugin 4, (root) 4, cli_composition 2, info 2, dev 1 +5 more |
| 25 | `app-caret` | 191 | 184 | 173 | 1783 | 5 | 0 | llm_caret 76, llm_caret/messaging 61, llm_caret/workbench 31, llm_caret/observer 10, llm_caret/auth 7, llm_caret/a2ui 6 |
| 26 | `app-office` | 139 | 139 | 95 | 829 | 0 | 0 | office 123, image_to_markdown 9, md_diagram_update 4, diagram 2, office_cli 1 |
| 27 | `app-ide` | 229 | 210 | 222 | 1709 | 0 | 0 | lsp 104, editor 45, ide 22, svim 21, simple_lsp_mcp 16, vscode_extension 12, md_lsp 6 +3 more |

Totals: 8,034 files, 7,333 code, 55 populated units (plus empty `c-scv`), 28 levels (L0-L27).

Grouping notes:

- **Compiler layers stay whole** where they fit: 00.common (already the
  `simple-compiler-common` manifest) through 60.mir_opt, 85.mdsoc, 95.interp,
  99.loader. Their numeric order is kept as the unit order. A local search
  that moves one unit at a time finds 182 back edges against 185 for the
  numeric order, which is not enough to justify reordering the layers.
- **70.backend** (467 code) splits along its two subsystems.
  `c-backend-linker` (`linker/`, 183 code; object writers, LLD/mold driving,
  SMF) sits below `c-backend` (codegen backends, plugins, lowering, the layer
  root). It costs 5 back edges, `linker/` into
  `backend/runtime_compiler` (4) and `backend/io_compat` (1).
- **80.driver** (506 code) splits in three by meaning:
  - `c-driver-cache`: the artifact caches (`cache/`, `smf/`, `sif/`, `shb/`,
    `action_graph/`);
  - `c-driver-build`: native/AOT build orchestration (`driver_build/`);
  - `c-driver`: the compile pipeline at the layer root, plus `perf/`,
    `session/`, `backend/`, `libver/`, `watcher/`, `bootstrap_admission/` and
    `kernel_plugin_adapter/`.

  The split costs 73 back edges. Most point at a few root type and cache
  files (`driver_hir_cache` 10, `driver_types` 9, `driver_hir_recovery` 6,
  `driver_compiler_type` 5). A greedy single-file re-homing inside `80.driver` removed 56 back
  edges (measured before the final resolver fix), but it moves files by count, not by meaning, so it is not
  applied here (§7, question 2).
- **90.tools** (309 code) splits into `c-tools-gen` (the SFFI/FFI/header
  generators, 78 code) and `c-tools` (lint, fix, verify, duplicate check, leak
  tools, stats, ...). No edge crosses the two.
- Outside the layers:
  - `c-api` is the five root facades (`__init__`, `backend_port`,
    `compiler_services`, `di`, `treesitter`);
  - `c-fixtures` is the compiler's own test packages (`test/`,
    `test_module/`, `test_pkg/`);
  - `weaving/` goes to `c-mdsoc`.
- **llm_caret** (943 code) splits by its own structure:
  - `app-caret-components` (`claude_full/components`, 250);
  - `app-caret-commands` (`claude_full/commands`, 213);
  - `app-caret-core` (the rest of `claude_full`: utils, bridge, tools, ink,
    services, 296);
  - `app-caret` (the caret product: root, messaging, workbench, observer,
    a2ui, auth; 184).

  Inside `claude_full`, only 26 imports cross these directories.
- **The other sub-apps** are grouped by domain:
  - `app-io`: the app.io library, plus `protocol`, `utils`, `common`, `i18n`;
  - `app-ui-render`: `ui.render`, `ui.none`, the renderers 33 sub-apps
    import;
  - `app-ui`: the frameworks and backends `ui`, `ui.*`, `ui_showcase`,
    `wm_*`, `gui_perf`;
  - `app-compile`: `compile`, `compiler_entrypoint`, `startup`, `optimize`,
    ...;
  - `app-build`, and `app-bootstrap` (`bootstrap_builder`, `buildrunner`);
  - `app-test-runner`: `test_runner`, `test_runner_new`, `test_daemon`,
    `gpu_lane` (the GPU lanes its hosted executor runs specs on), and the
    root `test_*_shared.spl` files;
  - `app-test`: qualification commands and spec tooling;
  - `app-debug`: the moved `debug` library;
  - `app-dap`: `dap`, `cli_debug`, `debug_broker`, `mcpgdb`, leak tools;
  - `app-ide`: `lsp`, `editor`, `ide`, `svim`, `vscode_extension`, the LSP
    bridges;
  - `app-mcp`, `app-web` (devhub, portal, dashboards), `app-pkg`,
    `app-spipe` (spipe, doc, traceability), `app-tracking`, `app-lint`,
    `app-scv` (`scv`, `jj`, `vcs`), `app-orchestrator`, `app-os` (SimpleOS
    host tools, ITF, HAL, QEMU), `app-servers`,
    `app-enterprise`, `app-game`, `app-llm`, `app-office`,
    `app-interpreter`, `app-ffi-gen`;
  - `app-tools`: single-command tools such as `log`, `tree`, `search`,
    `terminal`, `env`, `mem`;
  - `app-cli`: the `cli` dispatcher and the root `main.spl`, `cli_parser.spl`
    and `cli_util.spl`.

  Every sub-app directory has one line in the map.
- **First-pass corrections.** An `app-io` that also held the small command
  tools (`log`, `tree`, `terminal`, `search`) imported `ui.render` (32 back
  edges). Those tools now go to `app-tools`. The first-pass `app-test`,
  `app-debug` and `app-build` were 456, 382 and 338 code modules and were
  split along their sub-apps. `gpu_lane` went from `app-os` (by name) to
  `app-test-runner` (by its only importer, `test_runner_new`), which removed
  4 back edges net.
- **Why not one unit per sub-app.** The task brief named sub-apps as the
  natural units. Measured with one unit per layer and per sub-app directory
  (305 sub-apps with sources, plus 22 compiler units), the graph has one
  75-unit cycle (58 of them sub-apps) and two 3-unit cycles. 211 sub-apps
  would be one-command units nothing imports. The domain grouping above has
  33 app units and the same kind of cycle. It is a proposal (§7, question 1).
- **How sub-apps were assigned.** Each sub-app directory went to a domain by
  its name and its measured import edges, not by reading its files. The
  std review dropped re-homes made that way, and this map needs the same
  per-directory review before manifests are written. Assignments that are
  doubtful by name: `counterpart` and `inspect` (`app-dap`); `play`,
  `replay` and `record` (`app-test`); `gc` and `constr` (`app-compile`);
  `js` (`app-interpreter`); `plugin`, `tools` and `tooling` (`app-cli`);
  `context` (`app-tools`).

### Size against the 6 GB budget

The proxy is the std design's: about **339 modules** in one worker at
16,015 kB per module (`shard_mem_clamp.spl` price, 557 MB coordinator), with
300 as the soft cap.

- **Own modules.** Every unit is at or under 300 code modules. The largest are
  `app-caret-core` 296, `app-test-runner` 287, `c-backend` 284, `c-driver`
  257 and `app-web` 256. Two units are over 300 *files*: `c-backend` 301 and
  `app-test-runner` 423. Of the latter, 136 are facades from the moved
  `test_runner` tiers.
- **Closure.** Today, without interface-only reading, a unit compile holds its
  closure: 203 modules (`app-enterprise`) to 4,369 (`app-cli`). Six units
  have a closure under 339: `c-blocks` 279, `app-ffi-gen` 238,
  `app-caret-commands` 214, `app-caret-components` 252, `app-enterprise` 203
  and `app-servers` 243.
- **Back edges inflate closures.** `c-common`'s closure of 743 modules
  includes the layers above it, reached through its 19 back edges (`10.frontend`, `15.blocks`, `20.hir`,
  `30.types`, `70.backend`, ...).
- **Same prerequisites as std.** None of the per-unit numbers above is a
  memory claim until the compiler provides interface-only reading, one
  process per unit and a unit-sized admission price (std design §5, items
  1-3). Stage acceptance measures RSS.

## 3. Declared dependencies

The direct dependencies of each unit, after the back edges and compiler-to-app
imports are removed. These are the `project.dependencies` of each manifest,
std units included. `compiler_app_unit_deps.txt` holds them as 1,029 rows: 347
compiler/app pairs and 682 std pairs; 185 of them rest on a single import line. The checker fails on a pair that is not
listed, the same rule `LIBRARY_UNIT_IMPORT_UNDECLARED` (#15905) applies to a
unit with a source list.
The root-facade fix (§1) removed the five `-> c-api` pairs that only stale
spellings created and added the three real ones they hid (`app-debug -> c-backend-linker`, `app-ffi-gen -> c-tools-gen`, `app-tools -> c-loader`).

| unit | depends on (compiler / app) | std units (count: names, `std-` omitted) |
|---|---|---|
| `c-common` | - | 13: async, core, crypto, diagnostics, encoding, exec, io-fs, io-sffi, orch-contracts, rt-base, scv, spec, structural |
| `c-frontend` | c-common | 11: core, crypto, diagnostics, encoding, host-adapters, io-fs, io-sffi, rt-base, sosix, spec, structural |
| `c-blocks` | c-common, c-frontend | 7: core, crypto, database-store, diagnostics, encoding, io-fs, io-sffi |
| `c-hir` | c-common, c-frontend, c-blocks | 7: core, crypto, encoding, io-fs, io-sffi, orch-contracts, rt-base |
| `c-traits` | c-common, c-frontend, c-hir | 0: - |
| `c-types` | c-common, c-frontend, c-hir, c-traits | 3: core, io-sffi, rt-base |
| `c-semantics` | c-common, c-frontend, c-hir, c-traits, c-types | 9: core, crypto, encoding, io-fs, io-sffi, package, processing, rt-base, structural |
| `c-mir` | c-common, c-frontend, c-blocks, c-hir, c-types, c-semantics | 7: core, crypto, encoding, hardware-rtl, io-sffi, rt-base, spec |
| `c-borrow` | c-common, c-hir, c-semantics, c-mir | 1: rt-base |
| `c-mir-opt` | c-common, c-frontend, c-hir, c-types, c-semantics, c-mir | 7: core, crypto, encoding, hardware-rtl, io-sffi, rt-base, structural |
| `c-backend-linker` | c-common, c-hir, c-traits, c-types | 14: async, compress, core, crypto, diagnostics, encoding, exec, gpu, host-adapters, io-fs, io-sffi, rt-base, spec, structural |
| `c-backend` | c-common, c-frontend, c-hir, c-types, c-semantics, c-mir, c-borrow, c-mir-opt, c-backend-linker | 16: async, core, crypto, diagnostics, encoding, exec, gpu, hardware-rtl, host-adapters, io-fs, io-sffi, processing, rt-base, sosix, structural, ui-toolkit |
| `c-driver-cache` | c-common, c-frontend, c-hir, c-types, c-semantics, c-mir, c-backend-linker, c-backend | 15: async, core, crypto, database-sql, encoding, exec, host-adapters, io-fs, io-sffi, orch-contracts, orchestration, rt-base, scv, sosix, structural |
| `c-driver-build` | c-common, c-frontend, c-hir, c-mir, c-mir-opt, c-backend-linker, c-backend, c-driver-cache | 12: async, core, crypto, encoding, host-adapters, io-fs, io-sffi, orch-contracts, rt-base, scv, sosix, structural |
| `c-driver` | c-common, c-frontend, c-hir, c-traits, c-types, c-semantics, c-mir, c-borrow, c-mir-opt, c-backend-linker, c-backend, c-driver-cache, c-driver-build | 23: appfw, async, core, crypto, database-store, diagnostics, encoding, exec, gpu, hardware-rtl, host-adapters, io-fs, io-sffi, mcp, orch-contracts, processing, render2d, rt-base, scv, sosix, spec, structural, tooling |
| `c-mdsoc` | c-common, c-frontend, c-hir, c-mir, c-mir-opt, c-backend, c-driver-cache | 2: crypto, io-sffi |
| `c-tools-gen` | c-common, c-frontend, c-hir, c-types, c-semantics, c-mir, c-backend | 3: core, io-fs, io-sffi |
| `c-tools` | c-common, c-frontend, c-blocks, c-hir, c-types, c-semantics, c-mir, c-mir-opt, c-backend, c-driver-cache, c-driver, c-tools-gen | 14: core, crypto, database-store, diagnostics, encoding, host-adapters, io-fs, io-sffi, rt-base, spec, structural, tooling, traceability, ui-toolkit |
| `c-interp` | c-common, c-hir, c-mir, c-mir-opt, c-backend, c-driver-cache | 7: core, crypto, diagnostics, exec, io-fs, io-sffi, rt-base |
| `c-loader` | c-common, c-frontend, c-hir, c-backend-linker, c-backend, c-driver-cache, c-driver | 10: compress, core, crypto, editor, encoding, exec, io-fs, io-sffi, rt-base, structural |
| `c-api` | c-common, c-frontend, c-backend | 0: - |
| `c-fixtures` | c-frontend, c-backend-linker, c-driver | 1: io-fs |
| `app-io` | c-common, c-frontend, c-hir, c-semantics, c-mir-opt, c-backend-linker, c-backend, c-driver-build, c-driver, c-tools, c-loader | 16: core, crypto, database-sql, database-store, diagnostics, encoding, exec, host-adapters, io-fs, io-sffi, render2d, rt-base, scv, sosix, spec, tooling |
| `app-ui-render` | app-io | 4: core, io-sffi, ui-model, ui-toolkit |
| `app-ui` | c-backend, app-io, app-ui-render | 20: async, core, crypto, database-sql, diagnostics, encoding, gpu, io-fs, io-sffi, media, net, render2d, rt-base, security, skia, tooling, ui-model, ui-shell, ui-toolkit, web |
| `app-compile` | c-common, c-frontend, c-hir, c-mir, c-mir-opt, c-backend-linker, c-backend, c-driver-cache, c-driver-build, c-driver, c-interp, c-loader, app-io | 13: async, core, crypto, diagnostics, encoding, exec, io-fs, io-sffi, rt-base, scv, structural, tooling, ui-toolkit |
| `app-ffi-gen` | c-tools-gen, app-io | 5: core, io-fs, io-sffi, spec, tooling |
| `app-scv` | app-io | 11: core, crypto, database-store, encoding, http, io-fs, io-sffi, rt-base, scv, tooling, traceability |
| `app-debug` | c-frontend, c-backend-linker, app-io | 13: baremetal, core, crypto, debug, encoding, exec, hardware-rtl, io-sffi, net, orch-contracts, rt-base, spec, test-replay |
| `app-test-runner` | c-common, c-frontend, c-hir, c-mir, c-driver-cache, c-driver, app-io, app-debug | 28: async, baremetal, core, crypto, database-sql, debug, diagnostics, encoding, exec, gpu, host-adapters, io-fs, io-sffi, lsp, mcp, orch-contracts, package, render2d, rt-base, scv, sosix, spec, structural, test-runner, tooling, traceability, ui-model, ui-shell |
| `app-spipe` | c-common, c-frontend, c-semantics, app-io, app-test-runner | 13: core, crypto, database-sql, database-store, encoding, io-fs, io-sffi, mcp, net, spec, tooling, traceability, ui-toolkit |
| `app-tracking` | c-tools, app-io, app-ui-render, app-test-runner, app-spipe | 12: core, crypto, database-sql, encoding, io-fs, io-sffi, orch-contracts, package, rt-base, sosix, tooling, traceability |
| `app-os` | c-frontend, c-hir, c-mir, c-backend, c-driver, app-io, app-ui-render, app-test-runner | 22: baremetal, core, crypto, encoding, engine-core, game, gpu, hardware-rtl, http, io-fs, io-sffi, media, orch-contracts, processing, render2d, rt-base, security, sosix, structural, test-replay, tooling, ui-toolkit |
| `app-dap` | c-hir, c-backend, c-tools, app-io, app-ui-render, app-debug, app-test-runner | 16: core, crypto, debug, diagnostics, encoding, hardware-rtl, host-adapters, io-fs, io-sffi, lsp, mcp, orch-contracts, rt-base, spec, tooling, ui-toolkit |
| `app-lint` | c-common, c-frontend, c-hir, c-semantics, c-mir, c-backend, c-tools, c-loader, app-io, app-ui-render | 9: core, crypto, database-sql, encoding, io-fs, io-sffi, rt-base, tooling, ui-toolkit |
| `app-caret-commands` | - | 0: - |
| `app-caret-components` | - | 0: - |
| `app-caret-core` | app-io, app-caret-commands, app-caret-components | 4: core, crypto, encoding, io-sffi |
| `app-build` | c-common, c-hir, c-types, c-mir, c-backend, c-driver-cache, c-driver-build, c-driver, app-io, app-ui-render, app-tracking | 19: async, container, core, crypto, database-store, diagnostics, encoding, host-adapters, io-fs, io-sffi, mcp, orch-contracts, orchestration, processing, rt-base, scv, sosix, structural, tooling |
| `app-bootstrap` | c-common, c-frontend, c-hir, c-backend-linker, c-driver-cache, c-driver-build, c-driver, c-loader, app-io, app-compile, app-test-runner, app-tracking | 15: async, core, crypto, diagnostics, encoding, host-adapters, io-fs, io-sffi, mcp, orch-contracts, package, rt-base, scv, sosix, traceability |
| `app-mcp` | c-common, c-frontend, app-io, app-debug, app-test-runner, app-spipe, app-lint | 20: core, crypto, database-sql, database-store, debug, diagnostics, encoding, io-fs, io-sffi, mcp, orch-contracts, orchestration, rt-base, security, sosix, spec, tooling, traceability, ui-model, ui-shell |
| `app-llm` | app-io, app-ui-render, app-spipe, app-mcp | 12: core, diagnostics, encoding, gpu, io-fs, io-sffi, ml, render2d, tooling, traceability, ui-model, ui-toolkit |
| `app-orchestrator` | c-common, c-backend-linker, c-driver, app-io, app-dap, app-bootstrap | 17: container, core, crypto, encoding, host-adapters, io-fs, io-sffi, mcp, orch-contracts, orchestration, package, rt-base, security, sosix, structural, tooling, wine |
| `app-servers` | app-io | 12: auth, core, crypto, database-sql, encoding, io-sffi, messaging, rt-base, security, structural, tooling, ui-shell |
| `app-web` | app-io, app-ui-render, app-ui, app-scv, app-spipe, app-lint, app-build, app-mcp, app-llm, app-servers | 27: compress, core, crypto, database-sql, encoding, gpu, host-adapters, http, io-fs, io-sffi, mcp, media, net, orch-contracts, render2d, rt-base, scv, security, skia, sosix, structural, tooling, traceability, ui-model, ui-shell, ui-toolkit, web |
| `app-pkg` | c-common, c-loader, app-io, app-web | 16: compress, core, crypto, database-store, encoding, enterprise, gpu, host-adapters, http, io-fs, io-sffi, package, rt-base, tooling, ui-model, web |
| `app-enterprise` | - | 5: core, enterprise, http, io-sffi, net |
| `app-game` | app-io, app-ui | 18: core, crypto, debug, encoding, engine-physics, engine-render, game, http, io-fs, io-sffi, lsp, media, orch-contracts, render2d, render3d, tooling, ui-model, ui-toolkit |
| `app-interpreter` | c-frontend, c-types, app-io, app-ui-render, app-game | 11: core, diagnostics, exec, io-fs, io-sffi, lsp, rt-base, spec, structural, tooling, web |
| `app-tools` | c-semantics, c-loader, app-io, app-ui-render, app-test-runner, app-pkg | 14: core, crypto, database-sql, diagnostics, encoding, gpu, io-fs, io-sffi, rt-base, sosix, spec, tooling, ui-model, ui-toolkit |
| `app-test` | c-common, c-frontend, c-hir, c-driver-cache, c-driver, app-io, app-ui-render, app-ui, app-compile, app-test-runner, app-spipe, app-os, app-web, app-tools | 35: async, container, core, crypto, diagnostics, encoding, exec, gpu, host-adapters, http, io-fs, io-sffi, mcp, media, ml, net, orch-contracts, package, processing, render2d, render3d, rt-base, scv, security, skia, sosix, spec, structural, test-replay, tooling, traceability, ui-model, ui-shell, ui-toolkit, web |
| `app-cli` | c-common, c-frontend, c-blocks, c-hir, c-types, c-semantics, c-mir, c-borrow, c-mir-opt, c-backend-linker, c-backend, c-driver-cache, c-driver-build, c-driver, c-mdsoc, c-tools, c-interp, c-loader, app-io, app-ui-render, app-ui, app-compile, app-scv, app-debug, app-test-runner, app-spipe, app-tracking, app-dap, app-lint, app-build, app-bootstrap, app-orchestrator, app-web, app-pkg, app-test | 27: async, baremetal, compress, core, crypto, database-sql, database-store, diagnostics, encoding, exec, gpu, hardware-rtl, host-adapters, io-fs, io-sffi, orch-contracts, processing, rt-base, scv, security, sosix, spec, structural, test-replay, tooling, ui-model, ui-toolkit |
| `app-caret` | c-semantics, app-io, app-ui, app-spipe, app-caret-core, app-orchestrator, app-web, app-cli | 28: container, core, crypto, database-sql, diagnostics, editor, encoding, gpu, host-adapters, http, io-fs, io-sffi, mcp, messaging, orch-contracts, orchestration, render2d, rt-base, security, sosix, structural, test-runner, tooling, traceability, ui-model, ui-shell, ui-toolkit, web |
| `app-office` | app-io, app-ui-render, app-ui, app-cli, app-caret | 17: async, compress, core, crypto, editor, encoding, gpu, io-fs, io-sffi, media, ml, render2d, rt-base, tooling, ui-model, ui-toolkit, web |
| `app-ide` | c-common, c-frontend, c-blocks, c-semantics, c-tools, c-api, app-io, app-ui-render, app-ui, app-spipe, app-build, app-bootstrap, app-servers, app-cli, app-caret, app-office | 21: auth, core, crypto, database-store, diagnostics, editor, encoding, gpu, http, io-fs, io-sffi, render2d, rt-base, scv, skia, sosix, tooling, traceability, ui-model, ui-shell, ui-toolkit |

Std units most used: `rt-base` by 49 units, `core` 48, `io-sffi` 44, `crypto`
42, `io-fs` 41, `encoding` 41, `tooling` 28, `diagnostics` 23, `structural`
22. Four std units that Stage 1 is still emptying are used here:

- `std-scv` by 14 units, including `c-common` (3 lines), `c-driver-cache`
  (28) and `c-driver-build` (9);
- `std-mcp` by 11;
- `std-debug` by 5;
- `std-lsp` and `std-test-runner` by 4 and 2.

The files behind them are still under `src/lib` at the measured tip
(`nogc_async_mut/mcp`, `common/debug`, `nogc_sync_mut/debug/remote`, `scv/`).

## 4. Back edges, upward imports and cycles

| Measure | Value |
|---|---|
| back edges (import to a later unit on the same side) | 279 lines in 70 unit pairs: compiler 185, app 94. Two are new since the first measurement: `liquid_showcase/capture_all_suite.spl -> app.cli.theme_sync` and `cli_debug/debug_owner_main_v1.spl -> app.mcp_t32.worker_port_live` (through the `src/app/mcp_t32` symlink). Before the root-facade fix (§1) 85 more lines (67 of them `app-ffi-gen -> app-cli`) bound `src/app/__init__.spl` or `src/compiler/__init__.spl` because the module they named was missing |
| compiler -> app imports (upward) | 58 lines |
| files holding a back edge / files targeted | 188 / 148 |
| units in one cycle with these edges | 49 of 55. Outside: `c-fixtures`, `app-caret-commands`, `app-ffi-gen`, `app-enterprise`, `app-game`, `app-interpreter` |

Without the 279 + 58 edges the 55 units are a DAG (the order above is a
topological order). Worst pairs, as back / forward lines, with one site:

| Pair (importer -> imported) | back / fwd | Example |
|---|---|---|
| `c-driver-cache -> c-driver` | 44 / 147 | `compiler/80.driver/action_graph/demand_compile_integration.spl:11 -> compiler/80.driver/backend/demand_backend_plan` |
| `c-driver-build -> c-driver` | 19 / 92 | `compiler/80.driver/driver_build/aspect_pack_emitter_v1.spl:7 -> compiler/80.driver/driver_aot_optional_packaging_v1` |
| `c-hir -> c-types` | 15 / 48 | `compiler/20.hir/abi_interface.spl:8 -> compiler/30.types/type_layout` |
| `app-io -> app-cli` | 11 / 133 | `app/io/_CliCompile/compile_targets.spl:1 -> app/cli/bootstrap_focused_native_build_args` |
| `c-driver-cache -> c-driver-build` | 10 / 42 | `compiler/80.driver/cache/cold_full_index_producer_v1.spl:9 -> compiler/80.driver/driver_build/native_full_inventory_sources` |
| `c-frontend -> c-blocks` | 9 / 20 | `compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:61 -> compiler/15.blocks/blocks/value` |
| `app-io -> app-compile` | 8 / 25 | `app/io/_CliCompile/compile_opt_and_driver.spl:15 -> app/compile/native` |
| `app-cli -> app-ide` | 8 / 16 | `app/cli/_QueryVisibility/query_commands.spl:14 -> app/lsp/nogc_sync_mut/lsp_visibility_provider_v1` |
| `c-hir -> c-semantics` | 7 / 195 | `compiler/20.hir/hir_lowering/_Expressions/source_union_pattern_v1.spl:10 -> compiler/35.semantics/union_normalize/canonical` |
| `c-hir -> c-driver-cache` | 7 / 60 | `compiler/20.hir/archive/interface_action_archive.spl:1 -> compiler/80.driver/cache/package_tldr_metadata` |
| `c-common -> c-frontend` | 7 / 90 | `compiler/00.common/_Attributes/decl_attrs.spl:23 -> compiler/10.frontend/parser_types` |
| `app-mcp -> app-ide` | 7 / 0 | `app/mcp/main_lazy_dispatch.spl:62 -> app/simple_lsp_mcp/visibility_state` |
| `c-mir -> c-backend` | 6 / 218 | `compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:38 -> compiler/70.backend/gpu_intrinsics` |
| `c-types -> c-semantics` | 5 / 7 | `compiler/30.types/type_infer.spl:86 -> compiler/35.semantics/narrowing` |
| `c-mir-opt -> c-backend` | 5 / 18 | `compiler/60.mir_opt/mir_opt/_AutoVectorize/recipe.spl:37 -> compiler/70.backend/feature_caps` |
| `c-frontend -> c-hir` | 5 / 171 | `compiler/10.frontend/core/hir/lowering.spl:17 -> compiler/20.hir/hir_lowering/types` |
| `c-backend-linker -> c-backend` | 5 / 33 | `compiler/70.backend/linker/_LinkerWrapper/native_linking.spl:79 -> compiler/70.backend/backend/runtime_compiler` |
| `c-backend -> c-driver` | 5 / 69 | `compiler/70.backend/backend/llvm_native_link_orchestrator.spl:18 -> compiler/80.driver/perf/compiler_work_counters` |

Of the 185 compiler back edges, 107 are numeric-layer violations that exist
whether or not a layer is split (for example `c-hir -> c-types` 15, mostly
`30.types/type_layout`; `c-frontend -> c-blocks` 9, `15.blocks` value types;
`c-common -> c-frontend` 7, `parser_types`). The other 73 come from the
`80.driver` split and 5 from the `70.backend` split.

Files most back edges point at:

| Target file (unit) | back edges in | importing units |
|---|---|---|
| `compiler/30.types/type_layout` | 17 | `c-common`, `c-hir` |
| `compiler/80.driver/driver_hir_cache` | 10 | `c-driver-cache`, `c-driver-build` |
| `compiler/80.driver/driver_types` | 9 | `c-driver-cache`, `c-driver-build` |
| `compiler/80.driver/driver_hir_recovery` | 6 | `c-driver-build` |
| `app/editor/trace_view_host` | 6 | `app-web`, `app-caret` |
| `compiler/80.driver/driver_compiler_type` | 5 | `c-driver-cache`, `c-driver-build` |
| `compiler/80.driver/driver_build/native_full_inventory_sources` | 5 | `c-driver-cache` |
| `compiler/70.backend/feature_caps` | 5 | `c-mir-opt` |
| `compiler/35.semantics/narrowing` | 5 | `c-types` |
| `compiler/15.blocks/blocks/value` | 5 | `c-common`, `c-frontend` |

**Upward imports (compiler -> app), 58 lines:**

- 52 are `90.tools` importing `app.io` (`io/mod` 25, `io/__init__` 10,
  `io/cli_ops` 8, `utils/colors` 5): `verify` 20, `stats`, `leak_check`,
  `fix`, `lint`, `leak_finder`, `depgraph`, `sffi_gen`.
- `10.frontend/core/interpreter/eval_builtins` imports `app.debug`'s assert
  records (2 lines). This edge is new with the Stage 1 move of `debug`; it
  was a std edge before.
- 4 others: `70.backend/introspection/elf_artifact_gate` -> `app.io`,
  `95.interp/execution` -> `app.io.jit_sffi`, `80.driver/driver_unit_profile`
  -> `app.test_runner` config, and a linker spec -> `app.startup`.

The `app.io` imports are file and CLI helpers. The fix is to read them from
std (`std-io-fs` has the same operations) or to move the tool front-ends to
the app side (§7).

**Cycles that the app order hides:**

- `app-io -> app-cli` (11), `app-compile` (8), `app-build` (4): `app.io` holds
  the CLI command bodies `io/_CliCompile/` and `io/_CliCommands/` (18 files),
  which call the commands they implement.
- `app-cli -> app-ide` (8) and `app-mcp -> app-ide` (7): LSP visibility
  providers.

## 5. The checker

`scripts/check/check-compiler-app-unit-graph.shs`, a sibling of Stage 0 with
the same verdict convention and a fatal `--selftest` (28 fixtures). It is
wired as row `ci-compiler-app-unit-graph` in the non-required extended job
(`code-idiom-gates.yml`, beside `ci-lib-unit-graph`), for the same reason as
Stage 0: it compares the whole tree with tip-exact baselines.

It recomputes the graph and fails on any of these:

- a new back edge (`compiler_app_back_edge_baseline.txt`, 279 rows);
- a new compiler -> app import (`compiler_app_upward_import_baseline.txt`,
  58);
- an undeclared unit dependency (`compiler_app_unit_deps.txt`, 1,029);
- a new unresolved import (`compiler_app_unresolved_baseline.txt`, 126);
- a stale row in any of the four (an unresolved row that now resolves is
  stale);
- an unmapped file under `src/compiler` or `src/app`;
- an unmapped `src/lib` file (an ERROR: the std unit of a target cannot be
  named).

Rows carry repository-relative paths and no line numbers.

Measured on the tip:

```
PASS — 8034 file(s), 34785 import line(s) checked (34437 resolved, 126 unresolved vs
126 baselined, 222 external); 279 back edge(s) vs 279 baselined, 58 upward import(s)
vs 58 baselined, 1029 unit dependenc(ies) vs 1029 declared; 0 new, 0 stale, 0 undeclared, 0 unmapped
```

The run took 25 s wall at 59 MB max RSS under `systemd-run --user --scope
-p MemoryMax=6G -p MemorySwapMax=0`. About 21 s of that is the selftest,
which runs the Stage 0 emit, and with it the Stage 0 selftest, once per
fixture; the scan itself takes about 3 s. gawk and mawk give the same
result. Stage 0's verdict on the same tip is
261 back edges, 139 upward imports (release drift; this change does not
alter it).

## 6. Staged migration (compiler and app half of std §6 Stage 3)

1. **Graph gate** (this change): map, baselines, checker.
2. **Manifests.**
   - Add one `simple.sdn` per unit with `type: library`,
     `project.source_paths` from the map, and the dependencies of §3.
     `simple-compiler` and `simple-app` become umbrellas;
     `simple-compiler-common` already exists and becomes `c-common`.
   - Remove back edges by meaning: move a file's map line, invert an import,
     or move the piece that is shared. Every map move is reviewed per file, as
     in the Stage 1 review of the std map.
   - Acceptance: `library_unit_plan_v1` over std, compiler and app manifests
     returns `Ok` with no cycle, and an import outside a unit's dependencies
     fails with `LIBRARY_UNIT_IMPORT_UNDECLARED` (fixture).
3. **Per-unit builds** (after std §5 items 1-3).
   - Each unit builds in its own process inside the 6 GB cgroup, with peak
     RSS recorded per unit.
   - Then the `compiler_cli_build` row and the Stage 3 full-CLI build each
     finish inside `MemoryMax=6G` with `--jobs=1`, and the linked binary
     passes the Stage 3 fixpoint check (std §6 Stage 3).

## 7. Open questions for the owner

1. **Granularity of the app. DECIDED 2026-12-10 (owner): 33 domain units
   are the chosen default.** The grouping is by meaning and avoids the
   75-unit cycle that one unit per sub-app gives (305 manifests, 211 of them
   one command with no importer). Domain units keep the planner and link set
   small; per-sub-app units would give the finest rebuild. Revisit only if
   rebuild granularity is measured to matter.
2. **80.driver.** Three units as proposed (73 back edges, 30 of them into 4
   root files)? Then Stage 3 decides per file whether `driver_types`,
   `driver_compiler_type`, `driver_hir_cache` and `driver_hir_recovery` belong
   to `c-driver-cache` by meaning. The alternative is one 506-code unit, over
   the 339 proxy.
3. **Where `scv` lands. DECIDED 2026-12-10 (owner):** `src/lib/scv` moves to
   `src/compiler/80.driver/scv` in a follow-up lane and becomes its own
   compiler unit `c-scv`. The map already carries it (order line after
   `c-backend`, so after `c-hir`, `c-types` and `c-semantics`, and before
   `c-driver-cache` and `c-driver-build`; path `src/compiler/80.driver/scv`);
   it is empty at this tip, so every measured table counts 55 populated
   units. When the move lands:
   - the `c-driver-cache` (28 lines) and `c-driver-build` (9) imports of it
     are forward edges, not back edges;
   - the `c-common` imports (3 lines) become back edges and must be cut;
   - its `app.*` imports stay (60 lines at this tip, `grep` over
     `src/lib/scv`; std §3 counts 79 because it adds the `compiler.*` lines,
     which become in-compiler edges), listed as compiler -> app upward imports
     in `compiler_app_upward_import_baseline.txt`. **Recorded debt:** they
     are removed only when the `app.io` surface `scv` uses moves below the
     compiler (std or `c-common`); until then they stay baselined.
   The moving lane runs `--generate-baseline` and reviews the diff.
4. **`app.io` command bodies.** Move `io/_CliCompile/` and `io/_CliCommands/`
   (18 files) to `app-cli` by a map line, which removes 23 back edges, or
   split them out in code?
5. **`90.tools` and `app.io`.** 52 compiler -> app imports. Switch the tools
   to std file and CLI helpers, or move the tool front-ends (`verify`,
   `stats`, `leak_*`) to app units?
6. **External roots.** `src/os` (168 lines, from 40+ app files: `test`, `wm_compare_host`,
   `hosted_apps`, `llm_caret`, `lint`, `startup`, ...) and `src/plugins` (43, mostly `70.backend` and `cli`) are neither std, compiler nor app.
   Do they become their own unit families, or move under one of the three?
7. **Std below compiler.** The std side still has 139 imports of `app.*` /
   `compiler.*` at this tip (Stage 0 upward baseline). Std units are below
   every compiler and app unit only once that baseline is empty. Confirm the
   order: std, then compiler, then app.
8. **Order.** Keep the numeric layer order (185 back edges) rather than the
   locally better order (182)?
9. **Dependency rows.** `compiler_app_unit_deps.txt` fails on a new unit pair
   AND on a pair whose last import is removed. 185 of the 1,029 rows rest on
   one import line, so deleting one import can fail the gate until the row is
   removed. Should stale dependency rows fail (the table stays exact), or only
   undeclared ones?

## 8. Limits of this analysis

- **Reading imports.** Imports are read one line at a time from source text,
  as in Stage 0; the same export-list limit applies.
- **Three resolvers disagree.** The gate models the native-build closure
  resolver (§1). The seed (`path_resolution.rs`: importer directory,
  ancestors, `src/`, `compiler.*`, `src/lib` last, with numbered-sibling and
  dotted-directory fallbacks) and `99.loader` `resolution.spl` (with
  `stdlib_root` set, `src/lib` as written comes right after the importer
  directory; no stripping, no numbered-compiler table) bind some spellings
  differently. The instances that touch these units are listed in
  `doc/08_tracking/bug/std_tier_resolver_orders_disagree_2026-12-01.md`
  (2026-12-10 section):
  - 12 `compiler.<x>` spellings (`compiler.linker.*`, `compiler.dependency.*`,
    `compiler.sffi_gen.*`, `compiler.transform.*`, `compiler.di_*`, ...) outside
    the numbered-compiler table:
    the closure resolver bound `src/compiler/__init__.spl`; this checker's
    previous model of the seed's fallbacks found the real file for 7 of them
    (the other 5 were not traced); `resolution.spl` fails. Fixed 2026-12-10:
    all 12 now use the layer-qualified spelling (`compiler.backend.linker`,
    `compiler.common.*`, `compiler.tools.*`, `compiler.mdsoc.transform`,
    `compiler.loader.module_resolver`), which every resolver binds the same;
  - 8 `compiler.mir_opt.{optimization_passes,optimizer_manifest}` lines: the
    closure resolver and the seed bind `60.mir_opt/<name>.spl`;
    `resolution.spl` with `stdlib_root` binds the `src/lib/compiler/mir_opt`
    copy (unit `std-structural`);
  - 10 `common.string_builder` lines in `src/app`: the closure resolver and
    `resolution.spl` bind `src/lib/common/string_builder.spl`; the seed's
    ancestor climb binds `src/app/common/string_builder.spl` (review trace);
  - 50 `use compiler.core.{..}` lines: the closure resolver binds
    `10.frontend/core/__init__.spl`; `resolution.spl` fails; the seed's
    ancestor climb may stop at `src/compiler/__init__.spl` first (review
    trace, not executed).
  The source-root layer in front of the closure resolver is not modelled; by
  its own rule it defers to the checkout resolver except for a
  root-prefixed hit. Directories are known only through the `.spl` files
  under them, and an external target is counted by its root.
- **Root-facade fallback (fixed 2026-12-10).** 94 lines named a module that
  did not exist under that spelling and stripped down to a root facade: 68
  `app.ffi_gen.*` (the generator is `compiler.tools.sffi_gen`), 9 `app.mcp.*`
  Stage 1 leftovers, 12 `compiler.<x>` spellings outside the numbered table,
  `app.package.types`, and four with no target anywhere. 91 were re-pointed;
  the resolver now leaves a stale spelling unresolved. Four remain unresolved
  rows with no module to point at: `app.build.quality`
  (`app/check/render_adapter.spl`, `app/lint/render_adapter.spl`),
  `app.build.baremetal` (`app/composite_test_entry.spl`) and
  `sdn.serializer` (`app/sdn/commands.spl`; `src/lib/sdn/__init__.spl` does
  not define it and no `to_sdn` exists). None of the four files has an
  importer. The facade check follows one level of glob re-export (`export m.*`).
  Still open, one level down (measured 2026-12-10, model over src/ and test/):
  530 lines strip onto a multi-segment package facade; in 454 of them (283
  files; 64 lines in src/, 390 in test/) the facade does not name the dropped
  item even through one glob level, top facades `50.mir/hwir` 98,
  `70.backend` 42, `80.driver/cache` 36, `app/ui` 27. Not fixed yet. Stripping
  onto a module FILE (`rules.helpers.X`
  binding `fix/rules/rules.spl`) is not covered either. Tracked directory symlinks under `src/`
  (`src/app/t32_cli`, `mcp_t32`, `cmm_lsp`, `t32_lsp_mcp` -> `examples/`)
  are followed, as the resolver follows them; the files behind them are not
  scanned as importers.
- **Code modules.** The count uses the loose facade rule of the std design
  (blank, comment, docstring and import/export lines only). Two empty files
  count as facades.
- **Closures.** Closures follow back edges and count std modules. Std files
  that import compiler or app modules do not add those to a closure.
- **The order.** The app order is a local optimum found by moving one unit at
  a time. A meaning-first order (`app-io` at the bottom, the caret units
  together) measured 96 app back edges on an earlier version of the map,
  against 92 real ones here; it was not re-measured on this map.
- **The size price.** 16,015 kB per module is an admission price, not a
  measured RSS.
- **Sub-app assignment.** Sub-apps were assigned by directory name and
  measured edges (§2, grouping notes).

### Release 1.0.0 dependency corrections, 2026-12-14

The optimizer owns the three target capability modules used by both optimization
and emission. The app I/O unit owns collection profile loading, encoding and
publication for both run and compile commands. Mold queries startup files through
the linker’s CRT discovery module, which caches by object, compiler and PATH.
The compiler/app graph now records 255 backward imports, 118 upward imports,
1,038 forward dependencies and 101 unresolved imports. Seven prior backward
import exemptions were removed.
