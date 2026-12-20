# Carbon Architecture v1 — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Status:** Approved Carbon Architecture (`release/1.0.0`, 2026-12-11, synced `f53641eedff`)
**Source Decision Plan:** [plan4_common_bootstrap_linux_plan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md)
**Carbon Replan:** [plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md)
**Carbon Detail Design:** [plan4_common_bootstrap_linux_carbon_design_2026-12-11.md](../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md)

---

## 1. System Topology (Four Layered Carbon Pillars)

```mermaid
flowchart TD
  subgraph P1["Pillar 1: 5-Plan Precedence Router and Tracker Hygiene Gate"]
    SRC["Canonical Trackers (todo_db.sdn and bug/db/*.sdn)"] --> AUDIT["DB-vs-MD Status and Claim Audit (bug-claim.shs)"]
    AUDIT --> ROUTE["First-Match Precedence Router (Plans 1 to 5, 386 Open Rows)"]
    ROUTE --> P4Q["Plan 4 Linux Common Bootstrap Queue (26 TODOs + 50 Bugs = 76 Rows)"]
    RECON["Daily Reconciliation (Zero Drops, Zero Double Assignment)"] --> ROUTE
  end

  subgraph P2["Pillar 2: Linux x86-64 7-Phase Shared Producer Pipeline (bootstrap.shs)"]
    PH1["Phase 1: Frozen Rust Seed + Runtime (Single Crossover Batch)"] --> PH2["Phase 2: Trusted Stage-2 Admission + Compiler Tests + Hello Gate"]
    PH2 --> PH3["Phase 3 / P4a: Debug/XRay Host-Only + Debug Backend Dynlibs"]
    PH3 --> PH4["Phase 4b: Release CLI + Static/Dynlib + Stage-5 Tools + Lint"]
    PH4 --> PH5["Phase 5: Essential Executables (4 Tools + 4 Apps)"]
    PH4 --> PH67["Optional Phase 6 (Cranelift) and Phase 7 (SIMPLE_LINKER=internal)"]
  end

  subgraph P3["Pillar 3: Producer-Pinned Cache Lineage and Cohort Scheduler"]
    CACHE["Isolated Worktree Caches (/tmp + StaticUnits .lib.sdn iface_digest)"] --> MEM["Cgroup v2 MemoryMax=64G + Measured 12 GiB Worker Pricing"]
    MEM --> BISECT["Batched Regressions + O(log N) Cohort Bisection"]
    BISECT --> SPECS["Executable SPipe Reproducer + Prevention Specs (doc/06_spec Mirrors)"]
  end

  subgraph P4["Pillar 4: Stage Receipt Publication and Closure Contract"]
    RCPT["simple.plan4.stage-receipt/v1 (Timing, Peak RSS, Disk, SHA-256)"] --> XPLAN["Published Receipts for Plan 2 (P0/P1) and Plan 3 (Special Env)"]
    RCPT --> XHOST["Platform-Owner Cross-Host Tail Delegation (Vulkan, RV64, SimpleOS, Win)"]
    SPECS --> CLOSE["Canonical Tracker Closure + CRC32 / .csm Seal + PR Merge to release/1.0.0"]
  end

  P4Q --> PH1
  PH2 --> CACHE
  PH3 --> CACHE
  PH4 --> CACHE
  PH5 --> RCPT
  PH67 --> RCPT
```

---

## 2. Carbon 16-Pack, `lib-split` & Slim-Core Closure Boundary

All pure-Simple code fixes executed under Plan 4 obey the live 16-pack acyclic DAG in `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`, waves `0..8`, `0` cycles) and the slim-core ceilings (`CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`):

| Pack / Capsule | Plan 4 Fixes & Owners | Permitted Dependencies | Prohibited Dependencies / Actions |
|---|---|---|---|
| `simple_common` (Wave 0) | `TODO 440` large-literal helpers, `TODO 957` common contracts, `TODO 171` shared frontend contract types | None | Heap/scheduler/OS sync I/O; unbumped `pub` ABI changes. |
| `simple_nogc_sync_mut` (Wave 3) | `platform_module_shadowing_and_unknown_import_segv_2026-09-01` (`platform.spl` / `platform/__init__.spl` unification) | `simple_common`, `simple_nogc_sync_immut`, `simple_nogc_async_mut` | Leaving duplicate file+dir modules unmigrated without baseline justification. |
| `simple_nogc_async_mut` (Wave 2) | `TODO 957` IO/transient SFFI boundaries, `TODO 1129` `primary_attach_v1.spl` compatibility | `simple_common`, `simple_nogc_async_immut` | Direct `rt_env_get`/`rt_process_run` outside owner leaves. |
| `compiler_front` (Wave 4) | `parser_parity_if_expression_else_indent_2026-11-15`, `char_literal_lexer_switch_staged_2026-11-03`, `TODO 923` parser parity, `TODO 171` | `simple_common`, `simple_nogc_sync_mut`, `simple_nogc_async_mut` | Breaking Stage-2 frozen compilation by enabling staged lexer/text flags prematurely. |
| `compiler_hir` (Wave 5) | `undeclared_imported_symbols_census`, `resolve_methods_never_runs_on_real_compile_path_2026-09-01`, Stage-2/3 HIR typecheck | `compiler_front`, `simple_common` | Sync file I/O in compiler hot paths. |
| `compiler_mir` (Wave 6) | `TODO 1142` `borrow_check/mod.spl`, `TODO 1138` `module_lowering.spl` + `provider_metadata.spl`, Stage-3 MIR lowering/SEGV fixes | `compiler_hir`, `compiler_front`, `simple_common` | Suppressing real short-borrow escape errors or loosening NLL soundness. |
| `compiler_codegen` (Wave 7) | `TODO 895` `sffi_audit/`, `src/compiler/70.backend/backend/sdn.spl` (`TODO 1129`), Stage-4 symbol/link owners | `compiler_mir`, `compiler_hir`, `compiler_front`, `simple_common` | Emitting unattributed `rt_*` symbols in `v2-pure-simple`. |
| `compiler_driver` (Wave 8) | `TODO 1142` `verified_cas_store.spl`, `TODO 437`/`439`, `TODO 990` `hot_swap_pin.spl`, `driver_public_compile_backends.spl` | Waves `0..7` | Expanding `src/app/cli/main.spl` closure past `1669`. |
| `app-cli` / `app-test` / `scripts` | `TODO 881` `file_worker_pool_refusal.spl` / `shard_mem_clamp.spl`, `TODO 510`, `TODO 324` `scripts/check/*.shs` | Declared `simple_*` / `compiler_*` packs | Raw `uname` in `.shs` scripts (`scripts/lib/host.shs` required); seed identity masquerading. |
| Phase-1 Seed & Runtime C/Rust | `src/compiler_rust/**` (4 `seed_*_2026-12-10` bugs, `TODO 1121/1134/1141`, `jit_error_paths_followups_2026-12-03`), `src/runtime/runtime_native.c` (`rt_string_char_code_at`) | Rust workspace / C11 | Substituting Rust seed results for Stage-2+ self-hosted proof. |

---

## 3. Stage-Admission, Cache-Lineage & Cross-Plan Handoff Architecture

1. **Pre-Production Verification (`bootstrap.shs`):** Every production bootstrap run starts by running `sh scripts/bootstrap/bootstrap.shs --dry-run` and `--path-check` on Linux `x86_64` and checking `sh scripts/check/fast-verify-bootstrap-scripts.shs`.
2. **Minimum-Stage Admission Gate:**
   - **Phase 1 (`phase1.shs`):** Builds `src/compiler_rust` seed + runtime archives once per wave touching `src/compiler_rust/**`.
   - **Phase 2 (`phase2.shs`):** Produces Stage-2 trust root, executes `Hello` compile+run smoke check, and runs Stage-2 compiler tests under `MemoryMax=64G`.
   - **Phase 3 / P4a (`phase3.shs` -> `phase4.shs --debug-only`):** Produces host-only `one-binary` debug/XRay compiler + debug backend dynlibs + `G-P4A-DYN-SPY-SANITY`.
   - **Phase 4b (`phase4.shs --release-only`):** Produces static release `simple`, release backend dynlibs, Stage-5 essential tool binaries, and in-CLI `simple lint` check.
   - **Phase 5 (`phase5.shs`):** Qualifies `P5_TOOLS` (`4` mandatory) and `P5_APPS` (`4` base apps).
   - **Optional Phases 6 & 7 (`phase6.shs`, `phase7.shs`):** Invoked only for Cranelift aggregate (`P6`) or `SIMPLE_LINKER=internal` (`P7`, `TODO 804`) rows.
3. **Cross-Plan & Cross-Host Boundaries:**
   - **Plan 2 & Plan 3 Handoff:** Linux `x86_64` writes `simple.plan4.stage-receipt/v1` artifacts (`source_sha`, `producer_sha256`, `target`, `backend`, `timing_sec`, `peak_rss_kib`, `disk_bytes`, `test_summary`) so Plan 2 (`P0/P1`) and Plan 3 (`Special environment`) consume identical verified stage binaries without rebuilding.
   - **Cross-Host Acceptance:** When an open Plan 4 row requires Vulkan RenderDoc hardware, RISC-V 64 target execution, SimpleOS guest booting, or Windows cold-init verification, Plan 4 retains primary tracker ownership and records an explicit cross-host qualification request rather than forging Linux-only closure.

---

## 4. Seven Fail-Closed Architectural Invariants

1. **Exact Producer Binding:** Every test/build claim records the exact compiler SHA-256 and source commit; Rust seed binaries never satisfy Stage-2+ self-hosted gates (`require-self-hosted.shs`).
2. **Phase-1 Seed Freeze:** No `src/compiler_rust/**` edit is slipped into an active Phase-2/3/4 cohort without a clean Phase-1 rebuild and receipt refresh.
3. **Protected Bootstrap Immutability:** `phase3.shs`, `phase4.shs`, `phase5.shs`, `build-phase3-phase4.*`, and `bootstrap_protected_scripts.sdn` stay sealed and unmodified unless explicitly user-authorized.
4. **Two-Spec Bug Closure Gate:** Every closed bug shard carries `close_evidence reproducer=..._spec.spl prevention=..._spec.spl` pointing to two distinct existing specs with real assertions and mirrored `.md` manuals.
5. **Non-Compensating Resource Budgets:** `MemoryMax >= 31 GiB` (`64G` recommended), worker RSS pricing (`12 GiB`), warm `.o` latency (`<= 10 s`), and tiny-spec RSS (`<= 3.5 GiB`) cannot trade off against correctness.
6. **Concurrent Workspace Isolation:** Active sibling worktrees (`/home/yoon/dev/simple`) remain strictly read-only; all Plan 4 edits and PR branches live in an isolated `work/*` worktree with `/tmp` build caches.
7. **6-Cycle Runaway Cap:** Every Plan 4 record has a strict `<= 6` verify/fix cycle ceiling; green checks run once per wave and converge to immediate PR landing on `release/1.0.0`.
