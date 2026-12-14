# Feature Requirements — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Source Decision Baseline:** [plan4_common_bootstrap_linux_plan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md) (`7dfdc5d890`, synced to `f53641eedff`)

---

## Normative Feature Requirements (`REQ-P4L-001`–`REQ-P4L-016`)

| ID | Requirement | Source Plan Section | Acceptance Criterion |
|---|---|---|---|
| **REQ-P4L-001** | **Exclusive 5-Plan Precedence Routing** | Exclusive assignment (`386` open rows; `76` in Plan 4) | Every open unreserved record routes deterministically by first-match precedence across Plans 1–5; zero records are dropped or assigned to two plans (`26` TODOs + `50` Bugs = `76` in Plan 4). |
| **REQ-P4L-002** | **Queue Hygiene & Status Pre-Check** | Queue policy | Before claiming any Plan 4 ID, verify current `todo_db.sdn` / `bug/db/*.sdn` + companion `.md` notes and `bug-claim.shs list-active`; eject rows that are `blocked`, `fixing` by another live session, `verification_pending`, `closed`, or `stale` while preserving canonical tracker state. |
| **REQ-P4L-003** | **Linux x86-64 Shared Producer & Dry-Run Gate** | Execution §1 | Pin source SHA, target `x86_64-unknown-linux-gnu`, backend, and toolchain; run `scripts/bootstrap/bootstrap.shs --dry-run` and `--path-check` before production builds; coordinate with Phase-1 producer receipts. |
| **REQ-P4L-004** | **Phase-1 Seed Crossover Batching** | Execution §1, §3 | Batch `src/compiler_rust/**` Plan 4 fixes (the 4 `seed_*_2026-12-10` E1003/closure bugs, `TODO 1121`, `TODO 1134`, `TODO 1141`, `jit_error_paths_followups_2026-12-03`) ahead of Phase-2 admission so Stage-2/3/4 producer fingerprints remain invariant. |
| **REQ-P4L-005** | **Phase-2 Trusted Compiler Admission** | Execution §2 | Admit Stage-2 via `phase2.shs`, verify `Hello` compilation + execution, resolve `TODO 1129` HIR aggregate crash/fail/timeout, `TODO 881` worker RSS pricing, `TODO 439` per-module memory, and Stage-2 parser/borrow/ABI parity rows. |
| **REQ-P4L-006** | **Phase-3 / P4a Debug & Spy Producer Qualification** | Execution §2 | Qualify `phase3.shs` (`one-binary` + debug backend dynlibs + `G-P4A-DYN-SPY-SANITY` + GPU dynload registry) and Stage-3 self-host HIR/MIR/borrow repairs (`TODO 1142`, `TODO 440`, `TODO 923`, Stage-3 SEGV/RSS/spin rows). |
| **REQ-P4L-007** | **Phase-4b Release Full-CLI & Symbol Closure** | Execution §2 | Qualify `phase4.shs --release-only`, full-CLI link closure (`579` runtime/peer symbols), in-CLI `simple lint`, and retired bootstrap spec restoration (`TODO 976..979`). |
| **REQ-P4L-008** | **Phase-5 Essential Executables & Tool Regressions** | Execution §2 | Build and qualify Phase-5 mandatory tools (`simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`) and base apps, `TODO 510` tiny-spec RSS gate, and `TODO 324` fail-open check script hardening. |
| **REQ-P4L-009** | **Conditional Phase-6 & Phase-7 Execution** | Execution §2 | Run `phase6.shs` (Cranelift) and `phase7.shs` (`SIMPLE_LINKER=internal`, `TODO 804`) only when backend/linker obligations require them, recording explicit PASS or typed `SKIP` receipts. |
| **REQ-P4L-010** | **Deterministic `TBD` Phase Resolution** | Complete work register | Resolve all `25` `TBD`-referenced rows (`13` Bugs + `12` TODOs) to concrete minimum admitted stages (`P1`, `P2`, `P3`, `P4`, `P5`, or `Blocked/Cross-Host`) prior to build dispatch. |
| **REQ-P4L-011** | **Producer-Matched Cache Reuse & Stage Telemetry** | Execution §3 | Reuse matching frontend/HIR/native/Carbon-pack objects under sole-writer locks; retain stage artifacts and record `timing`, `peak_rss_kib`, `disk_bytes`, `first_failure`, and `test_results` without rebuilding all stages per record. |
| **REQ-P4L-012** | **Batched & Concurrent Focused Regressions** | Execution §4 | Start independent unit/integration/tool regressions as soon as their minimum stage is admitted; reject source-only edits as runtime closure evidence. |
| **REQ-P4L-013** | **Cross-Plan Stage Receipt Publication** | Execution §5 | Publish immutable Linux x86-64 stage receipts (`simple.plan4.stage-receipt/v1`) for consumption by Plan 2 (`P0/P1`) and Plan 3 (`Special environment`). |
| **REQ-P4L-014** | **Cross-Host Qualification Delegation** | Execution §5 | Coordinate platform-owner runs for rows requiring non-Linux/GPU/RV64/Windows/SimpleOS hardware (`gui_web_2d_vulkan_renderdoc_blockers_2026-06-23`, `starfive_dtb_policy_rv64_object_link_2026-08-20`, `windows_scv_inventory_cold_init_memory_2026-11-07`, etc.) while keeping primary Plan 4 ownership intact. |
| **REQ-P4L-015** | **Per-Record Closure Contract Enforcement** | Closure contract | Close each record via canonical tooling (`bug-claim.shs`, `bug-db-shard.shs`, `reseal-sdn-crc32.shs`) with named owner, preserved criterion, commit SHA, artifact SHA-256, host/backend, positive test counts, and distinct `reproducer`/`prevention` `*_spec.spl` paths. |
| **REQ-P4L-016** | **Daily Precedence Reconciliation** | Closure contract | Reconcile newly opened or reopened records daily using the exact 5-plan precedence table so zero records are dropped or double-assigned. |
