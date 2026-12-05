# Slim-Core Static Source Closure Baseline (R0)

**Date:** 2026-12-02 (Korea)  
**Target branch / pinned commit:** `origin/release/1.0.0` at `d05e0bbe784dbe9a9e50fef243a8be90d4ed79c1`  
**Host profile evaluated:** `linux-x86_64` (`os=linux`, `family=unix`, `arch=x86_64`, `compiled=true`, `debug=true`)  
**Method:** Static transitive closure BFS matching `src/compiler/80.driver/driver_entry_closure_core.spl` (`_pp_preprocess_conditionals`, `_driver_entry_import_module_paths` across `use` / `pub use` / `export use` / `import` / `from ... import` / `export ... from` / `export sibling.{...}` / named `use lazy M.{...}` while skipping nameless `use lazy M`, `_driver_entry_sibling_module_paths`, `driver_resolve_closure_import_v1` with `src/app/{cmm_lsp,mcp_t32,t32_cli,t32_lsp_mcp}` symlink resolution to `examples/10_tooling/trace32_tools/*`).  
**Plan reference:** [slim_core_1000_frontend_backend_plugin_plan_2026-12-02.md](../../03_plan/compiler/frontend/slim_core_1000_frontend_backend_plugin_plan_2026-12-02.md)

---

## 1. Executive Summary (R0 Baseline)

| Metric | `src/app/cli/main.spl` (`P4` full CLI) | `src/app/cli/bootstrap_main.spl` (`P3` bootstrap producer) |
|---|---:|---:|
| **Composition / source roots** | `src/compositions/kernel_llvm_cranelift`, `src/compositions/cuda_disabled`, `src/compositions/backends_host_only`, `src/compiler`, `src/app`, `src/lib`, `src/os` | `src/compositions/kernel_llvm_cranelift`, `src/compositions/backends_host_only`, `src/compiler`, `src/app`, `src/lib`, `src/os` |
| **Selected unique physical `.spl` files** | **4,318** | **1,756** |
| **Total source bytes (UTF-8)** | **68,058,717** (64.91 MiB) | **31,536,811** (30.08 MiB) |
| **Resolved directed import/sibling edges** | **23,576** | **10,652** |
| **Unresolved specs** | **9** (all `type_infer_types` in `30.types/type_infer/*.spl`) | **9** (all `type_infer_types` in `30.types/type_infer/*.spl`) |
| **Target budget (§2.2)** | **1,000** (R1 target: ≤1,200; R2 target: ≤1,000) | — (`bootstrap-min` transitional producer) |
| **Gap to 1,000-file target** | **-3,318 files (-76.8%)** | **-756 files** (if also trimmed) |

### Repository `.spl` Inventory at `d05e0bbe784dbe9a9e50fef243a8be90d4ed79c1`

| Tree scope | Tracked `.spl` files | Notes |
|---|---:|---|
| Entire repository (`git ls-tree -r HEAD`) | **50,545** | Excludes symlink dir double-counting (`120000` entries) |
| `src/` total | **20,710** | All files under `src/` |
| `src/compiler/` | **2,917** | Up slightly from 2,873 in §1.1 earlier snapshot |
| `src/app/` | **3,980** | Regular files under `src/app/` (excludes 4 T32 symlinks) |
| `src/lib/` | **10,156** | All stdlib families and domain packages |
| `src/os/` | **2,282** | SimpleOS kernel/apps/drivers/compositor |
| `src/compositions/` | **11** | Thin overlay profiles |

---

## 2. Top-Level Root & Subsystem Breakdown

### 2.1 Top-Level Root Distribution

| Source Root | `P4` (`main.spl`) | `P4` Share | `P3` (`bootstrap_main.spl`) | `P3` Share | `P4 - P3` Delta |
|---|---:|---:|---:|---:|---:|
| `src/lib/` | 1,953 | 45.2% | 401 | 22.8% | +1,552 |
| `src/compiler/` | 1,542 | 35.7% | 1,265 | 72.0% | +277 |
| `src/app/` | 566 | 13.1% | 82 | 4.7% | +484 |
| `src/os/` | 220 | 5.1% | 6 | 0.3% | +214 |
| `examples/10_tooling/trace32_tools/` (via `src/app` symlinks) | 34 | 0.8% | 0 | 0.0% | +34 |
| `src/compositions/` | 3 | 0.1% | 2 | 0.1% | +1 |
| **Total** | **4,318** | **100.0%** | **1,756** | **100.0%** | **+2,562** |

### 2.2 Breakdown by Plan §2.2 Ownership Bucket

Note: Under R0 baseline, several §2.2 target buckets still contain non-core/optional code (e.g. `src/lib/*` contains 1,789 files including UI/GPU/editor/orchestration/contracts; `src/compiler/70.backend` mixes host and non-host emitters; `src/app/*` and `src/os/*` contain full desktop/OS applications). Counts sum exactly to **4,318** (`P4`) and **1,756** (`P3`).

| §2.2 Ownership Bucket / R0 Grouping | §2.2 Target | `P4` (`main.spl`) | `P3` (`bootstrap_main.spl`) |
|---|---:|---:|---:|
| Essential stdlib/runtime bindings & leaked stdlib (`src/lib/*`) | 65 | 1,789 | 383 |
| Optional/app modules in CLI closure (`src/app/*`, non-CLI) | 0 | 505 | 46 |
| Driver/cache/SCV/parallel workers & `00.common` | 65 | 433 | 414 |
| SimpleOS modules leaked into closure (`src/os/*`) | 0 | 220 | 6 |
| Core semantics/effects/safety/borrow (`35.semantics`, `55.borrow`) | 90 | 167 | 97 |
| Simple lexer/parser/Core AST/source (`10.frontend` non-SDN) | 115 | 157 | 156 |
| MIR/lowering (`50.mir`) | 95 | 148 | 148 |
| SSpec + test execution (`lib/*/spec`, `lib/*/test_runner`) | 25 | 136 | 6 |
| Compiler `90.tools` (`lint`, `fix`, `duplicate_check`, `leak_check`, `header_gen`, `stats`, `formatter`) | 0 | 127 | 0 |
| HIR/lowering (`20.hir`) | 85 | 111 | 111 |
| Selected host & non-host codegen/backends (`70.backend` non-linker) | 65 | 111 | 110 |
| Native linker and selected object formats (`70.backend/linker`) | 45 | 93 | 92 |
| Core MIR optimization (`60.mir_opt`) | 45 | 67 | 67 |
| Core CLI/startup (`src/app/cli/*`) | 15 | 61 | 36 |
| Types/traits/inference (`25.traits`, `30.types`) | 85 | 39 | 37 |
| SMF/native loader and dynamic linking (`99.loader`) | 35 | 34 | 2 |
| Optional/app trace32 symlink modules (`examples/10_tooling/trace32_tools/*`) | 0 | 34 | 0 |
| Generic profile/provider/wire contracts and admission (`00.common/{backend_plugin,extension_sdk}`, `85.mdsoc`) | 20 | 31 | 8 |
| Blocks / DSL framing & builtins (`15.blocks`) | 0 (generic only) | 21 | 20 |
| SHS/CLI/shell support in stdlib (`lib/*/shell`, `lib/*/cli`) | 40 | 16 | 6 |
| Passive SDN (`10.frontend/*sdn*`, `lib/*/sdn`) | 20 | 12 | 6 |
| Interpreter / JIT runtime coordination / hotspot (`95.interp`) | 50 | 3 | 3 |
| Composition overlays (`src/compositions/*`) | — | 3 | 2 |
| Generic macro/AOP/DI/attribute machinery | 40 | (in `20.hir`/`35.semantics`/`80.driver`) | (in `20.hir`/`35.semantics`/`80.driver`) |
| **Total** | **1,000** | **4,318** | **1,756** |

### 2.3 Major Subsystem Directory Breakdown (Top 35 in `P4`)

| Subsystem Directory | `P4` (`main.spl`) | `P3` (`bootstrap_main.spl`) | `P4 - P3` |
|---|---:|---:|---:|
| `src/compiler/80.driver` | 303 | 288 | +15 |
| `src/compiler/70.backend` | 204 | 202 | +2 |
| `src/lib/nogc_sync_mut/io` | 182 | 58 | +124 |
| `src/lib/common/contracts` | 165 | 3 | +162 |
| `src/compiler/10.frontend` | 157 | 156 | +1 |
| `src/compiler/35.semantics` | 155 | 85 | +70 |
| `src/compiler/50.mir` | 148 | 148 | 0 |
| `src/lib/gc_async_mut/gpu` | 147 | 0 | +147 |
| `src/compiler/00.common` | 135 | 131 | +4 |
| `src/compiler/90.tools` | 127 | 0 | +127 |
| `src/compiler/20.hir` | 111 | 111 | 0 |
| `src/lib/nogc_sync_mut/orchestration` | 105 | 0 | +105 |
| `src/lib/nogc_async_mut/container` | 96 | 0 | +96 |
| `src/lib/common/ui` | 91 | 0 | +91 |
| `src/os/apps` | 91 | 0 | +91 |
| `src/lib/editor` | 83 | 0 | +83 |
| `src/app/office` | 79 | 0 | +79 |
| `src/lib/nogc_sync_mut/test_runner` | 70 | 2 | +68 |
| `src/compiler/60.mir_opt` | 67 | 67 | 0 |
| `src/app/cli` | 61 | 36 | +25 |
| `src/app/devhub` | 61 | 0 | +61 |
| `src/app/io` | 47 | 26 | +21 |
| `src/lib/nogc_sync_mut/database` | 44 | 8 | +36 |
| `src/app/orchestrator` | 42 | 0 | +42 |
| `src/lib/nogc_sync_mut/sffi` | 42 | 34 | +8 |
| `src/lib/nogc_sync_mut/container` | 39 | 0 | +39 |
| `src/lib/nogc_async_mut/test_runner` | 38 | 2 | +36 |
| `src/os/kernel` | 37 | 1 | +36 |
| `src/lib/scv` | 36 | 30 | +6 |
| `examples/10_tooling/trace32_tools` | 34 | 0 | +34 |
| `src/compiler/99.loader` | 34 | 2 | +32 |
| `src/lib/common/traceability` | 33 | 0 | +33 |
| `src/app/editor` | 32 | 0 | +32 |
| `src/compiler/30.types` | 31 | 29 | +2 |
| `src/lib/nogc_async_mut/io` | 30 | 13 | +17 |

Note on `src/os/` in `P3`: `bootstrap_main.spl` pulls exactly **6** `src/os/` files (`src/os/smf/provider_loader.spl`, `src/os/smf/provider_query_wire.spl`, `src/os/posix/dynlib.spl`, `src/os/posix/dynlib_sffi.spl`, `src/os/posix/host_dynlib_sffi.spl`, `src/os/kernel/errno.spl`) via `src/app/cli/bootstrap_driver_provider_client_v1.spl`. In contrast, `P4` (`main.spl`) pulls **220** `src/os/` files (including `os/apps`, `os/kernel`, `os/compositor`, `os/drivers`, `os/port`, `os/installer`, `os/_QemuRunner`) via `app.cli._CliMain.args_and_os_commands`, `app.cli._CliMain.main_and_help`, `app.orchestrator`, and `app.llm_caret`.

---

## 3. Top-20 Exclusive Marginal Cut Groups (`P4` `main.spl`, base = 4,318)

Each row measures the **exclusive marginal** reduction when removing only that candidate root/cut group from the `P4` reachability graph (never summing overlapping transitive closures).

| Rank | Cut Group (Root / Subsystem Edge Cut) | Marginal Files Saved | Direct Nodes in Group | Remaining `P4` Closure | Marginal Source Bytes Saved | Primary Importer Boundary |
|---:|---|---:|---:|---:|---:|---|
| 1 | `app.cli._CliMain.main_and_help` (full CLI dispatch hub) | **-2,185** | 1 | 2,133 | -31,099.7 KiB | `src/app/cli/main.spl` -> `main_and_help.spl` (hub importing ~45 optional apps/tools) |
| 2 | `app.orchestrator` + `lib.nogc_sync_mut.orchestration` | **-738** | 147 | 3,580 | -8,236.6 KiB | `app.cli.orchestrator_entry_v1` (`main_and_help.spl`) |
| 3 | `src/os` (SimpleOS kernel/apps/compositor/drivers, keeping `os.smf.provider_loader` leaf separately) | **-328** | 220 | 3,990 | -3,805.0 KiB | `main_and_help.spl` (`os.cli`), `args_and_os_commands.spl` (`os.qemu_runner`), `app.orchestrator`, `app.llm_caret` |
| 4 | `lib.{gc_async_mut,nogc_sync_mut,nogc_async_mut,common}.gpu` | **-230** | 181 | 4,088 | -7,955.7 KiB | `app.ide`, `app.office`, `app.editor` (`engine2d`) |
| 5 | `compiler.tools` (`src/compiler/90.tools/*` + `app.io.cli_lint_commands`) | **-212** | 128 | 4,106 | -2,478.2 KiB | `main_and_help.spl` (`duplicate_check`, `leak_check`), `app.cli.check`, `app.cli.query_rich_common`, `handler_commands.spl` |
| 6 | `app.editor` + `lib.editor` | **-174** | 115 | 4,144 | -1,909.6 KiB | `app.ide`, `app.office` |
| 7 | `app.ide` (`src/app/ide/*`) | **-172** | 20 | 4,146 | -1,851.1 KiB | `main_and_help.spl` -> `app.ide.main` |
| 8 | `app.test_daemon` + `app.test_runner_new` + `app.cli.test_entry` | **-128** | 17 | 4,190 | -1,374.8 KiB | `main_and_help.spl` -> `app.test_runner_new.test_runner_main` |
| 9 | `app.cli.query*` + `90.tools/lint` (LSP/query/lint CLI) | **-121** | 59 | 4,197 | -1,577.8 KiB | `app.cli.check`, `app.io.cli_commands`, `handler_commands.spl` |
| 10 | `app.devhub` (`src/app/devhub/*`) | **-108** | 61 | 4,210 | -1,383.2 KiB | `main_and_help.spl` -> `app.devhub.main` |
| 11 | `app.office` (`src/app/office/*`) | **-100** | 79 | 4,218 | -1,600.3 KiB | `main_and_help.spl` -> `app.office.mod`, `app.ide` |
| 12 | `app.cli.debug_ui` + `app.ui.*` (UI frameworks & renderers) | **-95** | 29 | 4,223 | -1,502.2 KiB | `main_and_help.spl` -> `app.ui.cli_entry`, `app.cli.debug_ui` |
| 13 | `app.build` + `app.buildrunner` + `app.package*` + `app.pkg` + `app.lock` | **-70** | 46 | 4,248 | -609.4 KiB | `main_and_help.spl` -> `app.build.cli_entry`, `app.lock.main` |
| 14 | `app.traceability` + `lib.common.traceability` | **-60** | 58 | 4,258 | -426.0 KiB | `main_and_help.spl` -> `app.traceability.query_main` |
| 15 | `app.io.cli_commands` + `app.io._CliCommands/*` | **-59** | 4 | 4,259 | -729.0 KiB | `main_and_help.spl` |
| 16 | `app.llm_caret` (`src/app/llm_caret/*`) | **-42** | 26 | 4,276 | -503.2 KiB | `app.cli._CliMain.args_and_os_commands` (`run_llm_dashboard`) |
| 17 | `app.buildrunner` (remote container buildrunner -> `lib.common.contracts`) | **-35** | 19 | 4,283 | -292.0 KiB | `app.build.cli_entry` |
| 18 | `app.cli.check` + `check_capsule` + `check_dbs` + `fix_dbs` | **-35** | 4 | 4,283 | -217.9 KiB | `main_and_help.spl` |
| 19 | `app.t32_cli` + `trace32_tools` (T32 / CMM symlinks) | **-34** | 34 | 4,284 | -527.9 KiB | `main_and_help.spl` -> `app.t32_cli.mod` |
| 20 | `app.cli.browser` + `app.ui.browser` | **-31** | 4 | 4,287 | -899.8 KiB | `main_and_help.spl` -> `app.cli.browser` |

### 3.1 Additional Requested Optional Group Cuts (Ranks 21+)

| Cut Group | Marginal Files Saved (`P4`) | Direct Nodes (`P4`) | Remaining `P4` | Marginal Saved (`P3`) | Notes |
|---|---:|---:|---:|---:|---|
| `app.cli.native_build_main` | **-27** | 1 | 4,291 | — (P3 root) | Self-host build orchestration in P4 |
| `lib.skia` (`src/lib/skia/*`) | **-25** | 24 | 4,293 | 0 | Pulled by GUI/office/editor |
| `80.driver/driver_aot_native_output.spl` | **-24** | 1 | 4,294 | **-26** | Large AOT/shared-output monolith (~110 imports) |
| `70.backend` non-host / alt targets (`cranelift`, `riscv`, `simpleos`, `gpu_*`, `hwir_to_vhdl`, `driver_compile_vhdl*`) | **-22** | 18 | 4,296 | **-22** | Plus non-host `llvm`/`c`/`wasm` adapters embedded in shared backend files |
| `app.counterpart` + `app.bug` + `app.optimize` | **-21** | 14 | 4,297 | **-4** | Ancillary dev tools |
| `app.io._CliCompile.compile_targets` | **-15** | 1 | 4,303 | **-19** | Target dispatch fan-out |
| `app.io._CliCommands.handler_commands` | **-15** | 1 | 4,303 | 0 | Command handler fan-out |
| `app.stats` + `app.doc` + `app.leak_check` | **-13** | 11 | 4,305 | 0 | Repo stats & doc coverage |
| `15.blocks/builtin_blocks_*` + `10.frontend/domain/*` | **-12** | 8 | 4,306 | **-14** | Builtin DSL block handlers |
| `app.play` (`src/app/play/*`) | **-11** | 7 | 4,307 | 0 | Playwright/UI automation tool |
| `app.jj` (`src/app/jj/*`) | **-6** | 6 | 4,312 | 0 | Jujutsu VCS wrapper |
| `70.backend/backend/cranelift*` | **-5** | 5 | 4,313 | **-5** | Non-default backend when host uses LLVM |
| `35.semantics/gpu_checker.spl` + `simd_check.spl` + `30.types/simd_*` | **-3** | 2 | 4,315 | **-3** | GPU/vector target-specific checkers |
| `app.cli.arch_check` | **-1** | 1 | 4,317 | 0 | Shares dependencies with `app.cli.arch_cli` |
| `app.lsp` + `lib.*.{lsp}` | **-1** | 1 | 4,317 | 0 | Direct LSP server edge (`query*` pulls shared code) |
| `app.mcp` + `app.simple_lsp_mcp` + `lib.*.mcp` | **0** | 0 | 4,318 | 0 | Already excluded from `main.spl` closure |

---

## 4. Key Architectural Observations for R1–R2 Execution

1. **`main_and_help.spl` is the primary P4 bloat amplifier (+2,562 files over P3):** `bootstrap_main.spl` (`1,756` files) proves that the full compiler + driver + linker + core CLI fits in `~1,756` files today, whereas `main.spl` (`4,318` files) pulls `+2,562` extra files because `src/app/cli/_CliMain/main_and_help.spl` statically imports ~45 optional applications and tools (`app.orchestrator`, `app.ide`, `app.office`, `app.devhub`, `app.ui`, `app.t32_cli`, `app.play`, `app.jj`, `app.stats`, `os.cli`, `90.tools/*`, `app.test_runner_new`).
2. **Transitive stdlib amplification (`src/lib/` = 1,953 files in P4 vs 401 in P3):** Cutting the top optional apps (`orchestrator`, `ide`, `office`, `editor`, `devhub`, `os.cli`, `gpu`, `90.tools`) immediately eliminates most of the `1,552` extra `src/lib/` files (`contracts`, `gpu`, `orchestration`, `container`, `common/ui`, `editor`, `skia`, `test_runner`).
3. **Why P3 (`1,756` files) is still above `1,000`:** Even in `bootstrap_main.spl`, `src/compiler/` (`1,265` files) + `src/lib/` (`401` files) = `1,666` files. Reaching the `≤1,000` target requires **both** (a) splitting `main_and_help.spl` optional apps/tools out of P4 (bringing P4 down toward ~1,500–1,750), **and** (b) trimming `80.driver` (`288` files in P3), `70.backend` (`202` files in P3 — including non-host targets, dual ELF/COFF/Mach-O/SMF writers, runtime object caches), `15.blocks` / `10.frontend` DSLs, `35.semantics` (`85`->`155` files), and broad `src/lib/` facades (`401` files in P3).
