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
- AC-1: `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md` records the verified 2026-12-11 `thor` (`aarch64`) host capability matrix (`bin/simple` `simple-bootstrap 1.0.0-rc.1` SHA `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, `bin/local/simple` Rust seed `Simple Language v1.0.0-rc.1` SHA `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `/usr/lib/llvm-23/bin/` `llc`/`clang-23`/`lld`, `/home/yoon/.local/simpleos-tools/bin/` `clang-18`/`ld.lld-18`/`qemu-system-*` v8.2.2, Vulkan 1.4.321 `NVIDIA Thor`, `DISPLAY=<unset>`, and missing host tools `qemu-img`, `xorriso`, `mcopy`, `ghdl`, `ovmf-ia32`).
- AC-2: All 25 Plan 3 items (`5 TODOs`: `#759`, `#913`, `#501`, `#74`, `#75`; `20 Bugs`: 2 Wave 2, 2 Wave 3, 16 Wave 4) are indexed in `doc/03_plan/release/1.0.0/plan3_special_environment_bootstrap_2026-12-11.md` with exact wave assignment, owner lane, current status, and live 2026-12-11 verification receipts (Waves 1–3) or exact missing capability + resume command (Wave 4).
- AC-3: P1 items verified first (`TODO 913` Stage-3 native `sffi_e2e_probe` `failures=0` exit `0` + post-retire `E-SFFI-021` + 4 specs `7/7`, `3/3`, `2/2`, `13/13`; `TODO 759` `bounds_check_elim_spec` `19/19`, `llvm_bounds_guard_spec` `2/2`, `mir_interp_bounds_check_spec` `6/6` + Stage-3 native `checked_array_loop` all 21 mode checks passing).
- AC-4: Locally actionable Wave 2–3 lanes verified (`simpleos_ssp_codegen_spec` `8/8` + `native_hardening_spec` `7/7` + `hardening_preset_policy_spec` `12/12` + Clang-18 probe; `cargo test -p simple-compiler --lib -- opens_a_real_root primitive_field_method_call_is_builtin_qualified` `2 passed, 0 failed`; `TODO 501` `7/7` and `6/7`; `TODO 74` `native_backend_e2e_spec` `12/12`; `TODO 75` `llvm_backend_e2e_spec` `27/27, 0 skipped` with `llvm_backend.spl` header-order fix and `/usr/lib/llvm-23/bin` on `PATH`; `check-guard-wiring.shs` `2,196` checked / `1,181` orphaned / `7` new unwired).
- AC-5: Knowledge-update AC satisfied: `plan3_special_environment_bootstrap_2026-12-11.md`, `release_1_0_0_plan3_next_wave_design_2026-12-11.md`, `doc/00_llm_process/feature_expert/plan3_special_env_bootstrap/skill.md`, `doc/08_tracking/todo/todo_db.sdn`, `doc/08_tracking/bug/bug_db.sdn`, and touched bug/perf docs updated cleanly.
- AC-6: Mandatory audits (`direct-env-runtime-guard.shs --working`, `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`) pass and PR lands on `release/1.0.0`.

## Cooperative Review
- **Worker Lanes:** Lane 1 (`TODO 913`), Lane 2 (`TODO 759`), Lane 3 (`simpleos_ssp_codegen_feature_lag`), Lane 4 (`TODO 74/75` + Cargo), Lane 5 (Plan 3 Docs & Host Inventory).
- **Lower-model sidecars:** `N/A` — executed across bounded parallel `self` subagent lanes with disjoint file ownership.
- **Merge owner & Final reviewer:** Plan 3 Parent Coordinator / Integrator (`6db15ff4-5010-4c85-b27b-a5ad931d3ecf`).

## Phase
done

## Log
- dev: Created `.spipe/plan3_special_env_bootstrap/state.md` with 6 acceptance criteria (type: `todo`), verified 2026-12-11 `thor` host measurements, and Wave 1-4 cooperative review routing.
- integrate: Cherry-picked Lanes 1–5 onto `origin/release/1.0.0` (`b68f6670075`), fixed `LlvmBackend.compile_module` IR header ordering (`2609f166710`), verified `llvm_backend_e2e_spec` (`27/27, 0 skipped`) with `/usr/lib/llvm-23/bin`, verified targeted `cargo test` (`2/2 PASS`), reconciled all 25 Plan 3 rows + `todo_db.sdn` + `bug_db.sdn`.
