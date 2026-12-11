## SPipe home routing

Reusable core lives at `{home}/.spipe` (`SPIPE_HOME`); private/local knowledge lives
at `{home}/spipe` (`SPIPE_WORKSPACE`). `{home}/spipe/common` links to core and project
`.spipe/common` routes through it. Keep private wiki, credentials, mounts, and
runtime state out of core. Preserve existing reversed layouts and pinned legacy
submodules until explicit migration; never overwrite an occupied route.
See `doc/07_guide/app/llm/spipe_local_knowledge_setup.md` for setup and ownership.

# Feature: plan3_special_env_bootstrap

## Raw Request
Execute Plan 3 (Special Environment & Bootstrap Gap Closure) across parallel worker lanes on host `thor` (`aarch64` Linux), producing:
- Live host inventory, test/census measurements, and 25-row Wave 1-4 work register (`5 TODOs + 20 Bugs`)
- Next-wave technical design for SFFI receipt-to-handle lifetime binding (`#913`), checked-byte BCE/lowering (`#759`), Cranelift SimpleOS SSP alignment (`simpleos_ssp_codegen_feature_lag`), and integration/audit/MCP remediation (`#74`, `#75`, `check_script_wiring_orphans`, `simple_pipe_codebase_duplicate_scan`)
- Feature expert skill routing for `thor` host toolchains, Stage-3 vs Rust seed binary distinctions, and fail-closed Wave 4 dispositions.

## Task Type
todo

## Refined Goal
Establish the verified 2026-12-11 `thor` host baseline, 25-row Wave 1-4 disposition register, next-wave technical design, and Plan 3 operational skill routing so Waves 1-3 execute cleanly and Wave 4 hardware/host-gated items fail closed with exact resume commands.

## Acceptance Criteria
- AC-1: `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md` records the verified 2026-12-11 `thor` (`aarch64`) host capability matrix (`bin/simple` SHA `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, `bin/local/simple` SHA `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `/home/yoon/.local/simpleos-tools/bin/` `clang-18`/`ld.lld-18`/`qemu-system-*` v8.2.2, Vulkan 1.4.321 `NVIDIA Thor`, `DISPLAY=<unset>`, and missing host tools `qemu-img`, `xorriso`, `mcopy`, `ghdl`, `ovmf-ia32`).
- AC-2: All 25 Plan 3 items (`5 TODOs`: `#759`, `#913`, `#501`, `#74`, `#75`; `20 Bugs`: 2 Wave 2, 2 Wave 3, 16 Wave 4) are indexed in `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md` with exact wave assignment, owner lane, current status, and either live verification receipts/integrator placeholders (Waves 1-3) or exact missing capability + resume command (Wave 4).
- AC-3: Live 2026-12-11 read-only host measurements are captured verbatim for Wave 2/3 items: `wm_glass_theme_evidence_spec.spl` (`7/7 PASS`), `wm_glass_theme_host_simpleos_spec.spl` (`6/7 PASS, 1 FAIL` fail-closed on `simpleos-qemu-guest-not-executed-on-host-runner`), `/usr/bin/grep` + `check-guard-wiring.shs` orphan census (`2198` tracked guard scripts, `578` direct basename hits across `86` workflows + `pre-commit`, `2196` checked / `990` invoked / `1181` orphaned / `7` NEW unwired), and `handle_simple_pipe_codebase` inspection in `src/app/mcp/main_lazy_query_tools.spl:556` and `src/app/mcp/nogc_async_mut/main_lazy_query_tools.spl:577`.
- AC-4: `doc/05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md` specifies concrete contracts, invariants, and verification gates for all 5 technical pillars: (1) SFFI receipt-to-handle binding & post-retire `E-SFFI-021`/`E-SFFI-019`, (2) checked-byte BCE `mem_version` & `rt_bytes_u8_set` guard order, (3) Cranelift SimpleOS SSP policy alignment with `resolve_hardening`, (4) ELF64 `e_machine` / `MirModule` integration specs & orphan/simple_pipe remediation, and (5) T0-T3 verification tiers with private cache/worktree isolation.
- AC-5: Knowledge-update AC (mandatory per `.claude/agents/spipe/dev.md` & `.claude/rules/vcs.md`):
  - `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md` and `doc/05_design/release_1_0_0_plan3_next_wave_design_2026-12-11.md` created and committed on `work/plan3-docs-20261211`.
  - `doc/00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md` created and committed in the same change.
  - `doc/07_guide/`: `N/A` in Lane 5 (no user-facing CLI capability added or advertised; Wave 4 hardware/host blockers are explicitly recorded as unavailable rather than advertised).
  - `doc/00_llm_process/layer_expert/*/skill.md`: `N/A` in Lane 5 docs/inventory worktree (owned by Lanes 1-4 for any source-layer behavior updates).
  - `doc/08_tracking/bug/` & `doc/08_tracking/todo/`: `N/A` in Lane 5 due to `CONCURRENT GUARD` forbidding edits to `todo_db.sdn` and `bug_db.sdn`; integrator updates tracker status rows and must-check ledger v3 rows after merging Lanes 1-4.
- AC-6: Only the 4 owned files exist in the commit diff on `work/plan3-docs-20261211`, with zero changes to `build/bootstrap/`, `.claude/worktrees/`, `todo_db.sdn`, or `bug_db.sdn`.

## Scope Exclusions
- No edits to `src/`, `test/`, `scripts/`, `doc/08_tracking/todo/todo_db.sdn`, `doc/08_tracking/bug/bug_db.sdn`, or shared bootstrap artifacts in `/home/yoon/dev/simple/build/bootstrap/`.
- No execution of Wave 4 external-hardware or foreign-OS tasks on `thor` (`DISPLAY` physical 8K monitor, `ovmf-ia32`, `mtools`, `GHDL`/KV260, VisionFive2 board, macOS/ES signing, Windows host, FreeBSD media, Stage-4 Full CLI `#508/#882/#725`, `resource` WP-B..H).
- No merging of Lanes 1-4 branches or altering PR receipts that belong to the integrator.

## Cooperative Review
- **Worker Lanes:**
  - Lane 1: Wave 1 TODO `#759` (checked-array/checked-byte lowering & BCE) — `work/plan3-todo759-20261211`
  - Lane 2: Wave 1 TODO `#913` (SFFI receipt-to-handle native Linux e2e verification) — `work/plan3-todo913-20261211`
  - Lane 3: Wave 2 (`simpleos_ssp_codegen_feature_lag_2026-06-28`, `cargo_test_lib_129_failures_triage_2026-08-10`, `TODO 501`) — `work/plan3-simpleos-ssp-20261211` / `work/plan3-e2e-cargo-20261211`
  - Lane 4: Wave 3 (`TODO 74`, `TODO 75`, `check_script_wiring_orphans_2026-08-01`, `simple_pipe_codebase_duplicate_scan_2026-08-24`) — `work/plan3-e2e-cargo-20261211`
  - Lane 5 (this lane): Docs, Audits & Host Inventory (`work/plan3-docs-20261211`)
- **Lower-model sidecars:** `N/A` — Lane 5 is a bounded 4-file documentation, census, and host-inventory deliverable executed directly inside `/tmp/wt-plan3-docs`.
- **Merge owner & Final normal/highest-capability reviewer:** Plan 3 Parent Coordinator / Integrator (`6db15ff4-5010-4c85-b27b-a5ad931d3ecf`) fills final Lane 1-4 PR receipts in `plan3_special_environment_bootstrap_2026-12-11.md` and reviews the integrated diff before landing.
- **Shared interfaces & helpers:** `SignatureVerifiedExactArtifactDynLib.load_signed_linux` / `_signed_binding_check_v1` / `dynlib_lifetime_bind_admission_v1`, `_bce_checked_byte_proof_key` / `rt_bytes_u8_at` / `rt_bytes_u8_set`, `resolve_hardening` / `native_stack_protector_flags_for_preset`, `read_elf_header` / `MirModule` / `LlvmBackend`, `handle_simple_pipe_codebase`, and `scripts/check/check-guard-wiring.shs`.
- **Fail-fast placeholders & generated-manual review:** `N/A` in Lane 5 (no `.spl` spec files authored or modified here; generated-manual review remains with Lanes 1-4 / integrator).

## Phase
dev-done

## Log
- dev: Created `.spipe/plan3_special_env_bootstrap/state.md` with 6 acceptance criteria (type: `todo`), verified 2026-12-11 `thor` host measurements, and Wave 1-4 cooperative review routing.
