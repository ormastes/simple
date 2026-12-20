<!-- carbon-coordinator-coauthored -->
# Agent Task Breakdown — Interpreter, Web, CLI & Module Loader Optimization (`release/1.0.0`)

**Feature:** `interp-web-cli-loader-opt`
**Authors:** Carbon (Lane P-Loader) + Coordinator
**Target Release Branch:** `release/1.0.0` (host validation on macOS ARM64)
**Detail Design:** `doc/05_design/compiler/interp_web_cli_loader_opt.md`

---

## 1. Scope & Disjoint Parallel Lanes

Three parallel optimization lanes target interpreter, CLI, web runtime, and module-loader asymptotic bottlenecks without cross-lane file contention:

| Lane | Worktree / Branch | Disjoint Ownership | Primary Optimization Focus |
|---|---|---|---|
| **P-Loader** | `rel100_opt_loader` (`work/perf-loader-opt-20261203`) | `module_loader_core.spl`, `module_loader_resolve.spl`, `module_loader_lazy.spl`, `load_session_cache.spl`, `compiled_module_adapter.spl`, `test/01_unit/compiler/frontend/module_loader_perf_opt_spec.spl`, plus co-authored plan/design docs | $O(1)$ indexed deferred forcing, $O(1)$ module unload/reload, memoized `SIMPLE_LIB` & dir listings, lazy family pre-index, slot-arena lazy registry, single-pass byte-offset outline scanner, epoch-tombstoned session cache, free-list `CompiledModuleRegistry` |
| **P-CLI-Interp** | `rel100_opt_cli_interp` | `eval_state.spl`, `eval_stmts.spl`, `eval_ops.spl`, `eval_builtins.spl`, `hashmap.spl`, `env.spl`, `value.spl`, `resolve.spl` (sibling interpreter core) | Inline caching (IC), struct/value Shape fast paths, scope/env lookup optimization, and local-slot dispatch |
| **P-Web-Interp** | `rel100_opt_web_interp` | Web interpreter & DOM/layout script dispatch modules | Web-facing script evaluation hot paths, DOM/style binding caches, and frame-epoch cache invalidation |

### Cross-Lane Merge & Boundary Rules

1. **Strict File Disjointness:** Each lane edits only its assigned files. Shared public signatures (`resolve_module_path`, `load_module*`, `force_deferred_module`, `try_force_any_deferred_for`, `interp_unload_module`, `module_resolve_cache_reset`, `lsc_*`, `cmr_*`, `lazy_*`) remain ABI/signature-compatible across all three lanes.
2. **Simple Language Safety Invariants:**
   - Never assign `d = d.remove(k)` (divergent behavior between interpreted and native `rt_dict_remove` lanes); use boolean/epoch tombstones or `Dict` key overwrites with threshold compaction.
   - Mutate nested arrays strictly through their owning container (`owner[i].push(x)` or full slot replacement), never via copied local bindings (`var row = owner[i]; row.push(x)`).
   - Never mix `byte_len()` with `[ ]` code-point slicing on the same `text` receiver (`scripts/check/check-text-len-unit-mix.shs`).
3. **Host Resource Discipline:**
   - Worker lanes avoid concurrent `native-build` or `cargo` runs while `M2` bootstrap artifacts settle (preserve 24 GiB host RAM).
   - Worker lanes verify parse/HIR/MIR/type checks per file with the staged Phase 3 compiler (`compile <file> --format=smf`) and run all shell-level repository gates before opening non-draft PRs against `release/1.0.0`.

---

## 2. `{LLVM, Cranelift} × {mold, pure-Simple}` Build & Verification Matrix

Once the three parallel lane PRs pass Carbon Pro review and merge into `release/1.0.0` (or an integration branch off `release/1.0.0`), the coordinator executes the 2×2 backend/linker build matrix sequentially under memory budget:

| Matrix Cell | Codegen Backend | Linker Path | Target Verification Scope |
|---|---|---|---|
| **M1: LLVM × mold** | `--backend=llvm` | `mold` (ELF / hosted Mach-O adapter) | Full release optimization profile, LTO/inlining parity, native-build of CLI & MCP binaries |
| **M2: LLVM × pure-Simple** | `--backend=llvm` | Pure-Simple linker (`src/compiler/70.backend/linker/`) | Self-hosted pure-Simple linker parity, relocation & SMF/Mach-O/ELF emission without external `mold` |
| **M3: Cranelift × mold** | `--backend=cranelift` | `mold` | Fast developer/JIT-aligned native codegen with `mold` link latency checks |
| **M4: Cranelift × pure-Simple** | `--backend=cranelift` | Pure-Simple linker | Minimal dependency self-hosted toolchain closure (zero external linker, Cranelift JIT/AOT parity) |

### Matrix Acceptance Gates

Each cell `{M1, M2, M3, M4}` must satisfy:
1. Clean `simple check` / `compile` across `src/compiler`, `src/lib`, `src/app/mcp`, `src/app/simple_lsp_mcp`.
2. Unit & integration test parity for:
   - `test/01_unit/compiler/frontend/module_loader_perf_opt_spec.spl`
   - `test/01_unit/compiler/interpreter/module_registry_lookup_o1_spec.spl`
   - `test/01_unit/compiler/interpreter/module_loader_lazy_spec.spl`
   - `test/01_unit/compiler/interpreter/load_session_cache_spec.spl`
   - `test/01_unit/compiler/interpreter/compiled_module_adapter_spec.spl`
   - `test/01_unit/compiler/interpreter/module_resolver_file_exists_spec.spl`
   - `test/01_unit/compiler/interpreter/cross_module_owned_fn_resolution_spec.spl`
3. Repository static gates green:
   - `sh scripts/audit/direct-env-runtime-guard.shs --working`
   - `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD`
   - `sh scripts/check/check-private-import-baseline.shs --range origin/release/1.0.0..HEAD`
   - `sh scripts/check/check-text-len-unit-mix.shs --changed origin/release/1.0.0..HEAD`
   - `sh scripts/check/check-vacuous-specs.shs`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`

---

## 3. Agent Ownership & Review Workflow

| Role | Owner | Responsibility |
|---|---|---|
| **P-Loader Author** | Lane P-Loader Subagent | Implement loader/resolver/lazy/session-cache/adapter optimizations, author unit spec & co-authored docs, run compile + static gates, open PR to `release/1.0.0` |
| **P-CLI-Interp Author** | Lane P-CLI-Interp Subagent | Implement interpreter core IC/Shape/env optimizations in disjoint `eval_*` / `env` / `value` / `hashmap` / `resolve` files |
| **P-Web-Interp Author** | Lane P-Web-Interp Subagent | Implement web interpreter optimizations |
| **Merge Owner & Matrix Runner** | Coordinator | Sequence Carbon Pro review slot, run `{LLVM, Cranelift} × {mold, pure-Simple}` matrix after host RAM settles, merge approved PRs |
| **Final Reviewer** | Carbon (Pro) | Cross-lane invariant audit (IC/Shape/loader cache invalidation, Simple native-vs-interp hazards, zero P0/P1 regressions) |
