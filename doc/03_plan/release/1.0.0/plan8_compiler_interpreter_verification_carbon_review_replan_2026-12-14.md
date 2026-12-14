# Carbon Review & Replan — Plan 8: Simple Compiler & Interpreter Verification Completion (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Synchronized Baseline:** `origin/release/1.0.0` @ `87a02954c01285e2d0e30d6c5e6dc80b6ba0d8d8`
**Source Decision Plan:** [plan8_compiler_interpreter_verification_completion_2026-12-14.md](plan8_compiler_interpreter_verification_completion_2026-12-14.md)
**Carbon Architecture v1:** [compiler_interpreter_verification_completion_carbon.md](../../../04_architecture/compiler/compiler_interpreter_verification_completion_carbon.md)
**Carbon Detail Design v1:** [compiler_interpreter_verification_completion_carbon_2026-12-14.md](../../../05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md)
**System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/plan8_compiler_interpreter_verification_carbon.md) · [Agent Tasks](../../agent_tasks/plan8_compiler_interpreter_verification_carbon.md)
**Machine-Readable M0 Inventory:** [plan8_verification_inventory_2026-12-14.sdn](plan8_verification_inventory_2026-12-14.sdn)
**Master Plan Linkage:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)

---

## 1. Live `release/1.0.0` Carbon Baseline & Concurrent Lane Partition

- **Carbon 16-Pack DAG (`config/build/carbon_lib_packs.sdn`, `simple.carbon-lib-packs/v1`, `0` cycles):**
  - Wave 0: `simple_common` `2.9.0` (`2.9`)
  - Wave 1: `simple_nogc_sync_immut` `1.0.0` (`1.0`), `simple_nogc_async_immut` `1.0.1` (`1.0`), `simple_nogc_noalloc` `1.1.0` (`1.1`), `simple_gc_sync_immut` `1.0.0` (`1.0`), `simple_gc_async_immut` `1.0.0` (`1.0`)
  - Wave 2: `simple_nogc_async_mut` `1.24.2` (`1.24`), `simple_gc_sync_mut` `1.5.1` (`1.5`), `simple_gc_async_mut` `2.2.0` (`2.2`)
  - Wave 3: `simple_nogc_sync_mut` `1.40.0` (`1.40`)
  - Wave 4: `compiler_front` `1.17.2` (`1.17`)
  - Wave 5: `compiler_hir` `2.0.1` (`2.0`)
  - Wave 6: `compiler_mir` `1.16.1` (`1.16`)
  - Wave 7: `compiler_codegen` `1.19.5` (`1.19`), `compiler_interp` `1.5.0` (`1.5`)
  - Wave 8: `compiler_driver` `1.33.2` (`1.33`)
- **Verified Host Producers & SHA-256 Receipts (`87a02954c012`):**
  - **Admitted Pure-Simple P3 Compiler (`rc.75`):** `build/rc-qualified/rc75/simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe` (`SHA-256: 7E957CF7999B891DE91709F8F5B3837059BF17A4894A63A462D470315E20386A`, supports `compile` & `native-build`; does not expose `test` or `run`).
  - **Phase-1 Diagnostic / Source-SSpec Runner (`Dec-14 release seed`):** `build/plan6-seed-target/release/simple.exe` (`build-commit: 8d766cedcf38`, `SHA-256: 4A8C8C2A52FC91711F2C009DA9FB967BEFD1FCE99F2D17189F84AABCD9B89571`, supports `test`, `run`, `lint`, `spipe-docgen`, `sspec-maintain`; always labeled `P1-seed-interpreter`).
  - **Stage-4 (`rc.71`) Status:** `build/rc-qualified/rc71/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe` reports `Core commands unavailable: generated CLI surface is stale` and performs a `652s` cold SCV decode on test dispatch; retained as `P4-artifact-pending (TODO 1238/1223/1445)`.
  - **Lean 4 / Lake:** `Lean 4.30.0` (`x86_64-w64-windows-gnu`, `d024af099ca4`) + `Lake 5.0.0`.
  - **Java / TLC (`tla2tools.jar`):** Absent on Windows host and WSL; live `--exec-tlc` truthfully returns `ToolUnavailable` (exit `2`), while `.tla`/`.cfg` specs, guard mutants, and `TlaActionMappingV1` SSpec trace replays run locally.
- **Live Merged Bug DB Counts (`sh scripts/check/bug-db-shard.shs count` at `87a02954c012`):**
  - `228 open` (`11 P1`, `69 P2`, `148 P3`), `10 blocked` (`3 P2`, `7 P3`), `627 verification_pending` (`1 Important`, `7 P0`, `179 P1`, `319 P2`, `119 P3` + `1 P1` & `1 P2` `fix-implemented-verification-pending`), `1 deferred` (`P1`), `2,645 closed`.
- **Concurrent Lane Partition:**
  - `C:\dev\simple\.worktrees\rc-carbon-fixes` actively executes a Stage-4 build (`22 simple.exe` worker processes); Plan 8 executes exclusively inside `C:\dev\wt\plan8-verification-20261214` with `--threads 2` and never touches `.worktrees/rc-carbon-fixes` or `C:\dev\simple` directly.
  - Companion plans `plan4`–`plan7` own broader tool closures (`SCV`, `Container`, `Orchestrator`, `Caret`, `Browser`); Plan 8 owns the compiler/interpreter/borrow/MIR/ABI/Lean/TLA+/FV2 verification completion matrix without duplicating existing trackers.

---

## 2. Zero-Duplication Carbon Ownership Mapping

| Plan 8 Area | Canonical Source / Package Owners | Carbon Pack | Existing Specs / Models Reused |
|---|---|---|---|
| Frontend & AST (`FE-01..06`) | `src/compiler/10.frontend/**`, `src/compiler/15.blocks/**` | `compiler_front` | `test/01_unit/compiler/10.frontend/*`, `test/02_integration/compiler/parser_integration_spec.spl` |
| HIR, Types & Effects (`HIR-01`, `TY-01..05`, `EF-01..02`) | `src/compiler/20.hir/**`, `25.traits/**`, `30.types/**`, `35.semantics/**` | `compiler_hir` | `test/01_unit/compiler/{20.hir,types,semantics}/*`, `35.semantics/param_effects/*` |
| Short Borrow, Pinning & Lease (`BOR-01..30`) | `src/compiler/55.borrow/borrow_check/**`, `src/lib/nogc_sync_mut/ptr/{lease,weak,unique}.spl` | `compiler_mir`, `simple_nogc_sync_mut` | `hir_ownership_preflight_spec.spl`, `resource_borrow_pinning_spec.spl`, `borrowing_spec.spl`, `verified_cas_short_borrow_non_escape_spec.spl` |
| MIR & Optimizers (`MIR-01..10`, `OPT-01..10`) | `src/compiler/50.mir/**`, `src/compiler/60.mir_opt/**` | `compiler_mir` | `test/01_unit/compiler/mir/*`, `test/02_integration/compiler/mir/*` |
| Native ABI & Codegen (`CG-01..18`) | `src/compiler/70.backend/**` | `compiler_codegen` | `test/02_integration/compiler/backend/*`, `test/fixtures/native/*` |
| Interpreter & JIT (`INT-01..10`, `JIT-01..06`) | `src/compiler/95.interp/**`, `src/compiler/70.backend/backend/jit*` | `compiler_interp`, `compiler_codegen` | `test/01_unit/compiler/interp/*`, `test/helpers/backend_mode_probe.spl` |
| Runtime, Loader & Cache (`RT-01..04`, `LD-01..02`, `CACHE-01..02`, `BUILD/RES`) | `src/compiler/80.driver/**`, `99.loader/**`, `src/runtime/**`, `src/app/cli/**` | `compiler_driver`, runtime C/Rust | `test/01_unit/compiler/driver/*`, `test/02_integration/compiler/*cache*` |
| Lean 4 Obligations (`L-FE-01..L-CACHE-01`) | Existing **44** `src/verification/*` Lake packages | Verification (zero runtime dep) | `ownership_flow`, `manual_pointer_borrow`, `gc_manual_borrow`, `mir_{opt,dce,cse,algsimp,isel,regalloc}_tv`, `module_resolution`, `type_{inference_compile,value_semantics}`, `result_tagged_abi`, `cache_identity`, `async_compile`, `ffi_contract`, `nogc_compile` |
| TLA+ Models (`TLA-01..12`) | `spec/tla/*.{tla,cfg}`, `src/compiler/90.tools/verify/{tlc_runner,tlc_trace_replay}.spl` | `compiler_codegen` (`verify` CLI) | `BuildRunner{,Prod}`, `ProviderLoader`, `FileLockProtocol` + 10 new finite models |
| FV2 Bindings & Tooling (`§3`, `§13`) | `src/app/verify/**`, `src/lib/nogc_sync_mut/spec/property_link.spl`, `src/compiler/50.mir/scenario_property_binding_v1.spl` | `simple_nogc_sync_mut`, `compiler_mir`, `app/verify` | `scenario_property_binding_spec.spl`, `tlc_provider_and_replay_spec.spl`, `mutation_check_harness.spl` |

---

## 3. Twelve Empirical Carbon Findings & Mandatory Corrections (`P8C-1`–`P8C-12`)

| ID | Empirical Finding on `release/1.0.0 @ 87a02954c012` | Mandatory Carbon Correction |
|---|---|---|
| **P8C-1** | Admitted P3 (`rc.75`) exposes `compile` and `native-build`, not `test`/`run`; P4 (`rc.71`) has stale generated CLI surface and a 652s cold SCV decode. | Run dual-lane evidence: compile & run real standalone native executables via P3 `rc.75 native-build`, run SSpec suites via Dec-14 seed (`P1-seed-interp` explicitly labeled), and classify P4 umbrella gates as `P4-artifact-pending`. |
| **P8C-2** | `TODO 1142` is already `closed` in `todo_db.sdn` (`verified_cas_short_borrow_non_escape_spec.spl` 3/3 pass). | Preserve closure; do not reopen or bypass; add formal `L-BOR-05/06` & `record_call_result_loans` coverage. |
| **P8C-3** | `test/03_system/feature/usage/borrowing_spec.spl` contains 4 `skip` stubs and zero assertions. | Rewrite into real executable SSpec scenarios (`BOR-01..15`) with `# @cover` and positive/negative controls in `P8-W2`. |
| **P8C-4** | `owned_lease_short_view_static_contract_gap_2026-10-21.md` exists without a `bug/db/*.sdn` shard, while `callback_contracts.spl` & `imported_callback_receipts.spl` landed partial source progress. | Verify & complete imported callback contracts + fresh-epoch lease checks across import/alias boundaries; reconcile tracker shard presence honestly in `P8-W7`. |
| **P8C-5** | `resource_borrow_pinning_not_enforced_2026-08-07` has 20/20 static 55.borrow passes, but lacks call-scoped runtime pin/unpin counting & P3 native lifecycle evidence. | Implement/verify call-scoped runtime pin accounting (`PinGuard` / `CallPinRegistryV1`), reentrant callback blocking, and P3 native execution in `P8-W2`. |
| **P8C-6** | `rc76_borrowed_slice_len_bootstrap_compat_2026-12-13` workarounds in `cache_host_authority_v1.spl` and weak `rt_package_chmod` are still required while `rc.74`/`rc.76` are active bootstrap builders. | Verify `BOR-25` on current P3 without deleting bootstrap-compat shims prematurely. |
| **P8C-7** | `src/verification/` already has 44 Lake packages and host has `Lean 4.30.0` / `Lake 5.0.0`. | Extend existing packages rather than creating duplicates; run `lake build` + `#print axioms` (`0 sorryAx`) + unprovable mutants in `P8-W5`. |
| **P8C-8** | Host lacks `java`/`tla2tools.jar`. | Author & register `TLA-01..12`, guard-removal counterexample fixtures, and `TlaActionMappingV1` SSpec replay; verify `--exec-tlc` reports truthful `ToolUnavailable` (exit 2). |
| **P8C-9** | `src/compiler/90.tools/verify/mutation_check_harness.spl` hardcodes Linux path `/home/ormastes/dev/pub/simple` and POSIX `timeout`. | Make `mutation_check_harness.spl` portable (`SIMPLE_BINARY`, `process_run_timeout`) in `P8-W1`. |
| **P8C-10** | `src/app/verify/main.spl` has stub `verify_status` (`Verified: 0`), blind `return 0` for `--model`/`--backend`, and hardcoded `bin/simple`. | Add lazy-loaded `model_registry.spl`, `--backend lean` / `--model` validation, and `SIMPLE_BINARY` dispatch in `P8-W1`. |
| **P8C-11** | Unbumped `pub` symbols in `src/lib`/`src/compiler` or unsealed `.sdn` files break CI (`#17172`/`#17173`). | Run `build-carbon-libs.shs --check-versions` and `check-sdn-crc32-sealed.shs` / `bug-db-shard.shs check` on every wave before PR push. |
| **P8C-12** | Concurrent `rc-carbon-fixes` Stage-4 build shares the host (`22 simple.exe` workers) and `.spipe/spipe` is dirty in main checkout. | Work strictly inside `C:\dev\wt\plan8-verification-20261214` (`--threads 2`), land wave PRs via `work/plan8-*` -> `release/1.0.0`, and sync main checkout only at Wave 7 completion. |

---

## 4. Eight-Wave Execution Blueprint (`P8-W0` – `P8-W7`)

| Wave | Branch (`work/plan8-...`) | Scope & Owners | Carbon Pack Impact | Exit Gate |
|---|---|---|---|---|
| **P8-W0** | `w0-carbon-plan-inventory-20261214` | Save Plan 8, Carbon Replan, Arch/Design/SysTest/AgentTasks, M0 SDN Inventory + inventory spec | None (`0` code edits) | Inventory spec PASS, `0` `_spec.spl` in `doc/06_spec`, PR merged |
| **P8-W1** | `w1-verify-tooling-diff-runner-20261214` | Portable `mutation_check_harness.spl`, `model_registry.spl`, `verify` CLI fixes, `engine_differential_runner.spl` | `compiler_codegen` (if `pub` changed) | Unit + P3/P1 differential integration specs PASS, manuals `0 stubs`, PR merged |
| **P8-W2** | `w2-borrow-pinning-lease-20261214` | `borrowing_spec.spl` rewrite, call-scoped runtime pinning, imported callback/lease contracts, `BOR-01..30` | `simple_nogc_sync_mut`, `compiler_hir`, `compiler_mir` (if `pub` changed) | All borrow/pin/lease specs + P3 native probes PASS, manuals `0 stubs`, PR merged |
| **P8-W3** | `w3-frontend-hir-types-effects-20261214` | `FE-01..06`, `HIR-01`, `TY-01..05`, `EF-01..02` matrices + seeded AST property/perturbation suite | `compiler_front`/`compiler_hir` only if bugfix needed | Unit + P3 differential checks PASS, manuals `0 stubs`, PR merged |
| **P8-W4** | `w4-mir-abi-interp-runtime-20261214` | `MIR-01..10`, `OPT-01..10`, `CG-01..18` (`clang` + P3 opt-level parity), `INT/JIT`, `RT/LD/CACHE` | Only if compiler/runtime bugfix needed | Unit + P3 native ABI/opt parity + cache mismatch specs PASS, PR merged |
| **P8-W5** | `w5-lean4-proofs-axiom-audit-20261214` | Extend `src/verification/*` for `L-FE-01..L-CACHE-01`, live `Lake`/`Lean 4.30.0`, `#print axioms` (`0 sorryAx`), mutant rejection | None (verification packages only) | `lake build` + `#print axioms` + mutant rejection integration spec PASS, PR merged |
| **P8-W6** | `w6-tla-models-fv2-bindings-20261214` | `spec/tla/*` (`TLA-01..12`), guard-mutant traces, `TlaActionMappingV1` replay, truthful `ToolUnavailable`, FV2 SDN sidecars | None / `app/verify` | TLA structural/replay & FV2 binding specs PASS, PR merged |
| **P8-W7** | `w7-tracker-reconcile-final-receipts-20261214` | Reconcile §2.1 shards/TODOs, mandatory repo audits & MCP smoke, Completion Report & Plan 8 checklist update, main sync | None | All gates PASS, PR merged, `C:\dev\simple` synced (`0 0`), worktree removed |


---

## Execution Completion Note — 2026-12-14 (`P8-W0`–`P8-W7`)

- **Merged waves (`origin/release/1.0.0`):** `P8-W0` (`#17185`), `P8-W1` (`#17201`), `P8-W2` (`#17227`), `P8-W3` (`#17235`), `P8-W4` (`#17240`), `P8-W5` (`#17243`), `P8-W6` (`#17248`), finalized by `P8-W7`.
- **Carbon status:** `compiler_hir`, `compiler_mir`, `compiler_driver`, and `simple_nogc_sync_mut` bumped and `config/build/carbon_lib_packs.sdn` resealed (`xxh3_713de9935a2a5672`; `16 packs, 0 version_bump_required`).
- **Open external/deferred items:** `P4-artifact-pending` (`rc.71` stale CLI) and live JVM TLC execution (`ToolUnavailable` exit `2` on Windows host without Java/`tla2tools.jar`). See [completion report](../../../09_report/compiler_interpreter_verification_completion_2026-12-14.md).
