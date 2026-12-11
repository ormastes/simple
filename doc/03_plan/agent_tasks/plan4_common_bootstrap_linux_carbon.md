# Agent Task Breakdown — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Target Branch:** `release/1.0.0` (synchronized `f53641eedff`)
**Sidecar Lanes:** Bounded mechanical read-only census sidecars (tracker DB-vs-MD diffing, nonexistent spec path scanning, symbol-list diffing) are permitted **only** after the primary high-capability pass freezes the shared schemas and helper contracts below; `N/A` for Rust-seed HIR, pure-Simple borrow/parser/MIR, C runtime, and bootstrap-critical lanes (executed directly with full reviewer accountability). High-capability final review is **mandatory** before accepting any sidecar census, exclusion, generated manual, or bug/TODO closure.
**Merge Owner:** Primary execution session (`work/plan4-*` branches in `/home/yoon/dev/simple-plan4-bootstrap-20261211`)
**Final Reviewer:** High-capability exact-head review against `gh pr diff`, SPipe test results, `check-bug-close-evidence.shs`, `build-carbon-libs.shs --check-versions`, and `check-sdn-crc32-sealed.shs` (`P0=0`, `P1=0` required before `--admin --merge`)
**Carbon Replan:** [plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md](../release/1.0.0/plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md)

---

## 1. Pre-Sidecar Shared Interface & Fail-Fast Helper Freeze

Before any sidecar census or parallel SPipe authoring starts, all lanes target these exact frozen contracts:
- **SDN Schemas (`sdn_parse_strict_v1`):**
  - `Plan4StageReceiptV1` (`schema: "simple.plan4.stage-receipt/v1"`)
  - `Plan4RowClosureReceiptV1` (`schema: "simple.plan4.row-closure/v1"`)
  - `Plan4DailyReconcileV1` (`schema: "simple.plan4.daily-reconcile/v1"`)
- **Manual-Facing SPipe Helper & Step Names:**
  - `step("...")` narrative steps covering primary verification flows (`Verify 76-row Plan 4 register`, `Reproduce defect on target producer`, `Verify prevention regression`, `Validate tracker close_evidence`).
  - Placeholder setup/checker helpers (`plan4_verify_stage_receipt`, `plan4_check_close_evidence_pair`) must fail explicitly (`assert(false)` or `expect(...).to_equal(...)` on real mismatch) — silent no-op helpers are forbidden.

---

## 2. Wave-by-Wave Agent Assignment (`P4L-W0`–`P4L-W7`)

| Wave | Scope | Parallel? | Owner Lane | Concrete Deliverables | Verification & Landing Gate |
|---|---|---|---|---|---|
| **P4L-W0** | Plan 4 Docs + Governance SPipe | Sequential Gate | Primary Plan & Release Lead | 10 Plan 4 Carbon docs + 3 additive ledger addenda + `plan4_common_bootstrap_linux_governance_spec.spl` + `.md` manual. | `76/76` IDs mapped, `broken_links=0`, governance spec PASS, `16/16` Carbon packs valid, PR merged to `release/1.0.0`. |
| **P4L-W1** | Phase-1 Rust Seed Batch | Parallel-safe (`src/compiler_rust` only) | Seed HIR Owner (`N/A` sidecar) | Fix 4 `seed_*_2026-12-10` bugs + `TODO 1134` (+ `1141` if consistent), distinct `reproducer`/`prevention` SPipe specs + manuals, close 4 shards + TODOs. | `cargo test -p simple-compiler --lib` + bootstrap seed SPipe specs PASS, `check-bug-close-evidence.shs` PASS, PR merged. |
| **P4L-W2** | Pure-Simple Borrow, Parser & MIR | Parallel-safe with W3 | Pure-Simple Compiler Owner (`N/A` sidecar) | Fix `TODO 1142` (`borrow_check`/`verified_cas_store`), `parser_parity_if_expression_else_indent_2026-11-15` (`parser_stmts.spl`), `TODO 1138` (`module_lowering`/`provider_metadata`), SPipe specs + manuals. | Stage-2 `simple` SPipe specs PASS, `check-bug-close-evidence.shs` PASS, Carbon pack bumps PASS, PR merged. |
| **P4L-W3** | Worker Pricing, Stage-2 HIR & `std.platform` | Parallel-safe with W2 | CLI/Stdlib Owner (`N/A` sidecar) | Fix `TODO 881` worker RSS pricing, probe/fix `TODO 1129` Stage-2 targets, unify `platform.spl` / `platform/__init__.spl`, SPipe specs + manuals. | `file_worker_pool_*` + new SPipe specs PASS, `check-module-file-dir-ambiguity.shs` PASS, shard closed, PR merged. |
| **P4L-W4** | Check Hardening & Stale/Superseded Shards | Mechanical census sidecar permitted (high-cap review) | Check/Tracking Owner | Wire `require-self-hosted.shs` + `scripts/lib/host.shs` (`TODO 324`), close already-superseded/stale shards (`bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02`, `docker_cross_language_profile_native_link_2026-06-08`) with specs. | Seed refusal (`exit 2`), `check-shs-host-constructs.shs` PASS, `check-bug-close-evidence.shs` PASS, PR merged. |
| **P4L-W5** | Runtime UTF-8 Cursor, Spec Paths & Settlement | `N/A` sidecar for C/Rust; census sidecar OK for broken paths | Runtime + Release Lead | Fix `rt_string_char_code_at` O(1) cursor cache in C + Rust, repair nonexistent-path specs (`specs_assert_against_nonexistent_product_paths_2026-08-10`), update Plan 4 execution ledger. | `check-c-runtime-compiles-push.shs` + `cargo test -p simple-runtime` + SPipe specs PASS, `check-bug-close-evidence.shs` PASS, PR merged. |
| **P4L-W6** | Full Stage-3..5 Linux Bootstrap Cohort | Sequential Stage Chain (`MemoryMax=64G`) | Linux Bootstrap Producer Lead | Run `phase2..phase5`, fix remaining Stage-3/4/5 compiler/linker/RSS rows (`TODO 437/439/440/510/895/923/976..979`, Stage-4 579 symbols), publish stage receipts to Plans 2 & 3. | `simple.plan4.stage-receipt/v1` PASS for P2..P5, `G-P4A-DYN-SPY-SANITY` PASS, Stage-5 essentials PASS. |
| **P4L-W7** | Optional P6/P7 & Cross-Host Tails | Conditional / Platform-Owner | Backend/Linker & Platform Owners | Run `phase6.shs` & `phase7.shs` (`TODO 804`); delegate hardware/non-Linux tails (`Vulkan/RenderDoc`, `RV64`, `SimpleOS`, `Windows`) preserving Plan 4 ownership. | `phase7.shs` internal-linker smoke PASS or explicit platform-owner receipts archived. |

---

## 3. Runaway & Cache Safety Rules

- **Hard 6-Cycle Cap:** Stop and report after `<= 6` verify/fix cycles on any single record; never reset counters by switching worktrees.
- **Exclusive Build Cache Ownership:** Never point two live writers at the same `--cache-dir` or `--output` root; inspect `<out>.lock/pid` before touching any lock.
- **Tmpfs Build Hygiene:** Direct temporary `CARGO_TARGET_DIR` and test scratch directories to `/tmp/plan4-goal/` and clean up after each merged wave.
