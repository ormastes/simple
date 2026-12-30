# Whole Essential TODO Close Plan (`release/1.0.0`, 2026-12-30)

- **Target Branch:** `release/1.0.0`
- **Baseline Snapshot:** `origin/release/1.0.0` @ `49a05b9e930db` (`2026-12-30 09:15 KST`; branch cut from `aeedca3981b5`)
- **Companion Plan:** [essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md](essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md)
- **Order of Execution:** Special feature development and open compiler/tracking fixes FIRST (**Phase A**), then post-feature pure-Simple compiler bootstrap & admission (**Phase B**), then perf / memory / storage bugs & TODOs (**Phase C**), then remaining Linux `verification_pending` sweep and honest off-host / owner-decision ledger (**Phase D**).

---

## 1. Live Baseline Snapshot (`49a05b9e930db`)

| Scope | Total | `closed` | `verification_pending` | `open` | `blocked` | Remaining |
|---|---:|---:|---:|---:|---:|---:|
| Essential Plan — Appendix A Bugs | 83 | 83 (100%) | 0 | 0 | 0 | **0** |
| Essential Plan — Appendix B TODOs | 92 | 10 (10.9%) | 54 (58.7%) | 28 (30.4%) | 0 | **82** |
| All Repo `P0`/`P1` Bugs | 565 | 544 (96.3%) | 19 | 2 | 0 | **21** |
| All Repo `P0`/`P1` TODOs | 248 | 110 (44.4%) | 95 | 42 | 1 | **138** |
| Whole Bug DB (`doc/08_tracking/bug/db/*.sdn`) | 1,649 | 1,550 (94.0%) | 54 | 43 | 2 | **99** |
| Whole TODO DB (`doc/08_tracking/todo/todo_db.sdn`) | 1,344 | 919 (68.4%) | 141 | 275 | 9 | **425** |

---

## 2. Strictly Ordered Closure Phases

### Phase A — Special Feature-Dev & Open Compiler/Tracking Fixes (FIRST)

| Slice | Items | Scope & Primary Files | Gate / Notes |
|---|---|---|---|
| **A1** | `#341` (Item 7 Adaptive Containers) | Implement **AC05** (ordered map literal membership lowering for `9..=64` `i64` keys + `>64` refusal + O0/O2 differential MIR tests) in `src/compiler/50.mir/_MirLoweringExpr/collection_literal_membership.spl` and extend **AC07** (hot-path zero-I/O & zero feedback-table search checks + single-traversal/reconfig invalidation verification) in `test/01_unit/app/optimize/sprof_collection_admission_bound_spec.spl`. | AC08 Linux host join executes in Phase C/D with admitted post-feature pure-Simple CLI. |
| **A2** | `#581`, `#583`, `#588` (Browser Page-Script JIT Sandbox) | Close Linux-actionable `src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs` gaps (`>8` args / `>128` host fns, `f64`, hybrid JIT lookup, deadline/heap cleanup) once peer `cargo` processes exit. | Record `#585` pure-Simple `rt_jit_sandbox_*`, `#589` hostile-page trust, and Windows fault-exit limits honestly. |
| **A3** | `#716` (WASM Step 4 Native Cranelift JIT) | Evaluate/implement in-process Cranelift JIT bridge (replacing `src/runtime/runtime_cranelift_bridge_stub.c` stub or documenting exact bridge contract) plus `src/lib/nogc_sync_mut/js/wasm/wasm_exec.spl` tier-1 lowering hook and differential test vs tier-0 interpreter. | Must preserve tier-0 fallback semantics and pass WASM core specs. |
| **A4** | `native_undeclared_return_call_tail_is_unit_2026-12-30` (P1 bug), `#339`, `#955`, `#952` | Fix untyped call-tail return inference (`Doc(...)` constructor & known non-Unit function calls) in `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` while keeping void/procedure tails `Unit`; advance `#339` (Option pattern on non-Option scrutinees), `#955` (strict warning/lint root causes), and `#952` (tracking-doc registration malformed rows & reconciliation). | Bug moves honestly `open -> verification_pending` until verified on post-feature Stage-2 LLVM IR / binary in Phase B/D. |

### Phase B — Post-Feature Pure-Simple Compiler Bootstrap & Admission

- Items: `#508`, `#725`, `#770`, `#880`, `#882`, `#1143`, `#509`, `#885`.
- Host precondition: `>= 30 GiB` free RAM, `>= 70 GiB` free disk, and `0` competing peer `bootstrap-from-scratch` / `native-build` processes.
- Actions:
  1. Fresh Stage-2 LLVM bootstrap from post-Phase-A `origin/release/1.0.0`.
  2. Clean Phase 3a → 3b → 4 build and admission (`#508`, `#725`, `#770`, `#880`, `#882`).
  3. Reproduce and verify P4 array-handle SIGSEGV closure (`#1143`).
  4. Retire `@workaround` backports and hand lanes once clean Phase 4 lands (`#509`, `#885`).

### Phase C — Perf / Memory / Storage Bugs & TODOs (AFTER Feature Dev)

| Cluster | Items | Acceptance / Verification Focus |
|---|---|---|
| **Memory / RSS** | `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17` (8G OOM fix), `#1468` (escape-aware seed site-J copy, target `<= 2 KB/call`), `#1532` (6 GiB tree RSS cap), plus 5 Stage-2 matrix/RSS P1 bugs: `stage2_compiler_cli_build_rss_exceeds_63gib_cap_aarch64_2026-12-19`, `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24`, `stage2_whole_program_mir_memory_growth_2026-11-01`, `mir_builder_take_window_whole_copy_superlinear_lowering_rss_2026-12-20`, `per_file_worker_rss_runaway_stage2_producer_2026-12-17` | Cold matrix run on post-feature Stage-2 with `SIMPLE_PHASE_RSS=1`; `MemoryMax=8G` / `6G` bounds verified without OOM kills. |
| **Performance** | `#727` (M00–M30 size/startup), `#738` (Hello `<500ms`), `#755`–`#758` (hot-file waves & proxies), `#728`–`#730`, `#745`, `#762`, `#791`, `#347`, `#1521` | Admitted post-feature Stage-4 measurements against explicit latency/size/RSS budgets. |
| **Storage / DB / Package / Security** | `#447` (SQLCipher4 native), `#782`/`#784`/`#785`/`#786` (safe archive extract, resolver, durable store, binary streaming), `#965` (credential hardening), `#771`–`#774` (package filesystem & manual specs), `#1257` (keyed executable rollback & backup disk cost) | Executable native & filesystem SSpecs on admitted post-feature FullCLI; no seed-only closure. |

### Phase D — Remaining Linux `verification_pending` Sweep & Off-Host / Owner-Decision Ledger

1. **Linux VP sweep on admitted post-feature pure-Simple CLI:**
   - TODOs: `#65`, `#441`–`#449`, `#719`–`#720`, `#731`, `#739`–`#744`, `#751`–`#753`, `#759`, `#761`, `#763`–`#766`, `#787`, `#795`, `#1216`, `#1321`, `#1514`, `#1534`.
   - New `2026-12-30` VP P1 bugs: `native_field_arithmetic_to_int_parses_as_text_2026-12-30`, `native_text_to_i32_casts_the_text_handle_2026-12-30`.
   - Umbrella audit / closure sweep: `#953`, `#954`, `#963`.
2. **Honest Off-Host / External-Infra / Owner-Decision Ledger (never fabricated):**
   - **Cosmos+ hardware:** `#185` (`blocked`).
   - **FreeBSD:** `#319`, `#345`, `#374`.
   - **macOS:** `#320`, `#342`.
   - **Windows / WSL:** `#344`, `#986`, `#1596`.
   - **SimpleOS hardware:** `#346`.
   - **Multi-OS qualification:** `#365`, `#746`.
   - **Two-node distributed build:** `#359`, `#361`, `#364`, `#366`, `#372`.
   - **Trusted HTTPS registry infrastructure:** `#775`–`#779`, `#781`.
   - **Codex/Kimi MCP host auth:** `#1503`.
   - **Ubuntu GNOME GUI desktop:** `#1604`, `#1605`.
   - **Owner decision required:** `text_char_at_unit_differs_between_engines_2026-12-30` (bytes vs characters for `text.char_at`).
   - **Release tag confirmation required:** `v1.0.3` (do not bump/tag/push without explicit user approval).
