# Carbon Review & Replan – Simple Bootstrap Redesign and GitHub Release Plan

**Date:** 2026-12-06  
**Branch / Audited Commit:** `release/1.0.0` at `0644d43c9b3`  
**Source Proposal:** [bootstrap_redesign_and_github_release_plan_2026-12-06.md](bootstrap_redesign_and_github_release_plan_2026-12-06.md)  
**Companion Design:** [bootstrap_redesign_carbon_architecture_v1.md](../../../05_design/infra/bootstrap_redesign_carbon_architecture_v1.md)

---

## 1. Carbon Architecture Review Findings

Auditing the 6 December bootstrap redesign proposal against the **live Carbon infrastructure on `release/1.0.0` (`0644d43c9b3`)** shows that four major foundations are already built and verified, changing the execution plan from a greenfield rewrite into a targeted **Carbon-aligned cutover**:

| Proposal Area | Live Carbon State on `release/1.0.0` (`0644d43c9b3`) | Carbon Replan Decision |
|---|---|---|
| **§2 Compiler library packs & static archives** | `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`) already declares **16 packs (0 cycles, 8 waves)** verified PASS by `scripts/build/build-carbon-libs.shs --check-versions` — including **6 compiler packs**: `compiler_front` (524), `compiler_hir` (475), `compiler_mir` (321), `compiler_codegen` (817), `compiler_interp` (23), `compiler_driver` (763). `src/compiler/80.driver/driver_build/library_unit_static_v1.spl` (500 LOC) already implements `static-units` (`lib<unit>.a`, `objects/*.o`, `iface.sdn`, `receipt.sdn`, ELF/Mach-O/MSVC whole-archive flags). | **Reuse & extend `carbon_lib_packs.sdn` + `library_unit_static_v1.spl`.** Do NOT invent a parallel library manifest. First flip `library_unit_select_build_mode_v1` in `library_unit_link_v1.spl` so `--mode one-binary` can opt into `StaticUnits` (`lib<unit>.a`) without falling back to `FlatObjects`; then split `compiler_common` / `backend_api` leaves from `compiler_front` / `compiler_codegen` once SCC edges are verified acyclic. |
| **§3 Fiber/thread/process async pipeline** | `src/lib/common/task_runner/fiber_scheduler.spl` (`FiberSchedV1` dense flat SoA, 6 lanes: `IO_FILE`, `IO_CACHE`, `CPU_PARSE`, `CPU_LOWER`, `HEAVY`, `NET`, LPT ordering, `simple-carbon-fiber-sched-v1` SDN telemetry) and `src/compiler/80.driver/driver_build/file_fiber_v1.spl` already exist and add **0 files** to `main.spl`'s closure. | **Extend `FiberSchedV1` in place.** Add a 7th dense lane (`FIBER_WORK_IO_WRITE`) for async staged object writes/digest validation, byte-bounded queue backpressure (`max_queued_bytes`), per-file dependency-ready completion events (removing global stage barriers in `--build-mode=file`), and crashed-worker lease reaping — preserving zero closure growth on `main.spl`. |
| **§4 One main script (`bootstrap.shs`) + 2 Phase 1 launchers** | `scripts/bootstrap/bootstrap.shs` already owns `--full`, `--from`, `--to`, `--with-p6`, `--with-p7`, `--build-mode=file\|phased`, `--jobs`, `--dry-run`, `--path-check`, `--bootstrap-receipt`. However, `scripts/bootstrap/` currently holds **203 entries** (including `phase1.shs..phase7.shs`, legacy wrappers, Python/Perl/PS1 helpers, and sealed `config/check/bootstrap_protected_scripts.sdn`). | **Add typed product selection first (`--product=slim-compiler\|all-libs\|all-tools\|all`), build an automated caller inventory & 3-script allowlist check, then migrate phase owners into compiled Simple modules before deleting legacy scripts and resealing `bootstrap_protected_scripts.sdn` in one atomic cutover.** |
| **§5–§6 Split CI & independent `compiler-v*` / `tools-v*` tags** | `platform-wide-rc.yml` and `platform-wide-tools-rc.yml` already separate compiler RC vs. tools RC. `slim_core_1000_replan_2026-12-05.md` already enforces `1,460` (`main.spl` = `1,443`) and `1,490` (`bootstrap_main.spl` = `1,475`) ceilings. `QualificationReceiptV2`, `qualification_receipt_v2_io.spl`, and `promote_matrix_v2_cli.spl` already enforce fail-closed multi-target union promotion. | **Bind split release tags (`compiler-v*`, `tools-v*`) directly to `QualificationReceiptV2` + `promote_matrix_v2_cli.spl` + `release/dependency_license_inventory_v1.sdn`**, add tag-family validator & draft-then-publish serialization, and enforce closure ceilings (`≤1,460 → ≤1,200 → ≤1,000`) independently of archive object counts. |

---

## 2. Measured Carbon Baseline (`0644d43c9b3`)

Live measurements collected before replanning:
- **`scripts/build/build-carbon-libs.shs --check-versions`:** `PASS — 16 pack(s) verified (0 cycles, versions valid)` across 8 waves (`9,412` stdlib `.spl` files + `2,923` compiler `.spl` files = `12,335` pack-owned files).
- **Slim-core closure (`slim_core_1000_replan_2026-12-05.md`):** `main.spl` = `1,443` files (ceiling `1,460`), `bootstrap_main.spl` = `1,475` files (ceiling `1,490`); remaining gap to R1 (`≤1,200`) = `-243`, to R2 (`≤1,000`) = `-443`.
- **Bootstrap script surface:** `scripts/bootstrap/` contains **203 entries** vs. target **3 production scripts** (`bootstrap.shs`, `phase1.sh`, `phase1.bat`).
- **Carbon DOD constraint (mandatory for every wave):**
  - Zero new files added to `main.spl` / `bootstrap_main.spl` slim closure (ratchet enforced by `slim_core_closure_ratchet_spec.spl`).
  - Dense flat SoA arrays in scheduler hot paths (zero per-lookup hash maps).
  - Body-only edits inside Carbon library packs require `0` semver/ABI bumps; interface changes require explicit bump verified by `build-carbon-libs.shs --check-versions`.

---

## 3. Carbon-Reviewed Delivery Sequence (M1–M6)

| Milestone | Scope | Concrete Owners | Carbon Exit Criterion |
|---|---|---|---|
| **M1 · Inventory, Selector & Typed Product Selection** | (a) Generate live compiler pack + `scripts/bootstrap/` 203-entry caller inventory SDN; (b) allow `library_unit_select_build_mode_v1` to select `StaticUnits` (`lib<unit>.a`) for `--mode one-binary --library-units` instead of forcing `FlatObjects`; (c) add `--product=slim-compiler\|all-libs\|all-tools\|all` to `bootstrap.shs` (`--dry-run` / `--path-check` parity). | `src/compiler/80.driver/driver_build/library_unit_link_v1.spl`, `scripts/bootstrap/bootstrap.shs`, `doc/03_plan/infra/bootstrap/bootstrap_caller_inventory_2026-12-06.sdn` | Unit + SPipe specs PASS (`0 stubs`); `build-carbon-libs.shs --check-versions` PASS; zero closure increase on `main.spl`. |
| **M2 · Carbon Compiler Library Cutover Slice (`compiler_front` + `compiler_common`)** | Verify single-file dirty rebuild inside a multi-hundred-file library (`compiler_front`), single publication + 3 consumer edges (`CLI`, `BuildRunner`, `TestRunner`), zero redundant compiles on warm repeat, private-body `RELINK_ONLY` vs. exported-type invalidation. | `src/compiler/80.driver/driver_build/library_unit_static_v1.spl`, `config/build/carbon_lib_packs.sdn`, `scripts/build/build-carbon-libs.shs` | Cold/warm/private-edit/interface-edit cutover SSpec PASS + `build-carbon-libs.shs --selftest` PASS. |
| **M3 · Complete Compiler Partition & Slim-Core Closure Ratchet (≤1,200 → ≤1,000)** | Split `compiler_common` and `backend_api` leaves once import-graph SCCs are verified acyclic; execute WP-1..WP-6 from `slim_core_1000_replan_2026-12-05.md` while validating static slim, shared hosted, debug/spy, and release self-host ABI parity. | `config/build/carbon_lib_packs.sdn`, `src/compiler/80.driver/`, `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` | All compiler packs acyclic; `main.spl` closure ≤1,200 (R1) then ≤1,000 (R2); `build-carbon-libs.shs --check-versions` PASS. |
| **M4 · Carbon `FiberSchedV1` Full Pipeline (`IO_WRITE` + Byte Backpressure + Crash Reap)** | Add `FIBER_WORK_IO_WRITE` lane, byte-bounded queue ceiling (`max_queued_bytes`) pausing prefetch under memory pressure, per-file dependency completion events removing global barriers in `--build-mode=file`, crashed-worker lease reaping, and SDN stage-overlap telemetry (`read/parse` + `write/codegen` overlap). | `src/lib/common/task_runner/fiber_scheduler.spl`, `src/compiler/80.driver/driver_build/file_fiber_v1.spl` | Controlled slow-read / slow-write / cycle / `jobs=1,2,4,8` SPipe proof PASS; `--build-mode=file` vs. `--build-mode=phased` artifact equivalence PASS. |
| **M5 · Three-Script Bootstrap Consolidation (`bootstrap.shs`, `phase1.sh`, `phase1.bat`)** | Introduce canonical `phase1.sh` / `phase1.bat` launchers and compiled Simple bootstrap manager for P2+; switch all 203-entry callers; delete legacy bootstrap scripts & reseal `config/check/bootstrap_protected_scripts.sdn`; enforce 3-script CI allowlist + standalone minimal distribution test. | `scripts/bootstrap/bootstrap.shs`, `scripts/bootstrap/phase1.sh`, `scripts/bootstrap/phase1.bat`, `src/app/bootstrap_manager/` | Zero legacy caller references; 3-script allowlist CI check PASS; POSIX & Windows argument/receipt parity PASS. |
| **M6 · Split GitHub Release Tags (`compiler-v*` / `tools-v*`) & Qualification Gate** | Add tag-family validator (`compiler-vX.Y.Z[-rc.N]`, `tools-vX.Y.Z[-rc.N]`), tools-to-compiler digest compatibility manifest, draft-verify-publish serialization, and wire `promote_matrix_v2_cli.spl` into `platform-wide-rc.yml` + `platform-wide-tools-rc.yml`. | `src/app/release/split_release_policy_v1.spl`, `.github/workflows/platform-wide-rc.yml`, `.github/workflows/platform-wide-tools-rc.yml` | Disposable-tag dry-run (failed tool blocks stable; interrupted draft retry succeeds; mismatched content rejected) SPipe PASS. |

---

## 4. Parallel Execution Map (Ready Immediately)

M1, M2, M4, and M6 have **zero file overlap** and can execute in parallel right after this replan lands:
- **Wave 4A (M1):** `library_unit_link_v1.spl` (`one-binary` `StaticUnits` selector) + `bootstrap.shs` typed `--product=` option + `scripts/bootstrap/` 203-entry caller inventory SDN + SPipe spec.
- **Wave 4B (M4):** `FiberSchedV1` `FIBER_WORK_IO_WRITE` lane + `max_queued_bytes` memory-pressure backpressure + stage-overlap telemetry & controlled slow-read/slow-write/cycle SPipe spec.
- **Wave 4C (M6):** `src/app/release/split_release_policy_v1.spl` (`compiler-v*` / `tools-v*` tag validator, tools-manifest compiler-digest binding, draft-verify-publish state machine) + SPipe dry-run spec.
- **Wave 4D (M2):** `scripts/build/build-carbon-libs.shs --selftest` verification + compiler library cutover spec (`CLI` / `BuildRunner` / `TestRunner` single publication + 3 consumer edges + body-only `RELINK_ONLY` vs. interface invalidation).

---

## 5. 2026-12-10 Pure-Simple Runtime & Genuine SHS Bootstrap Alignment

Aligned with the 10 December 2026 [Pure-Simple Runtime, Startup & Bootstrap Plan](../../release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md), [Carbon Review & Replan](../../release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md), [Carbon Architecture v1](../../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md), and [Carbon Detail Design](../../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md): M5 (`bootstrap.shs`, `phase1.sh`, `phase1.bat`) explicitly preserves `phase1.shs` for SHS-equipped hosts, binds `phase1.sh`/`phase1.bat` seed verification to an external trust anchor, converts `bootstrap.shs` from `#!/bin/sh` to genuine SHS dispatching compiled Simple P2–P7 modules, and replaces `bootstrap-session-exec.c` (MSYS `sh.exe` + Perl `ps` guard) with SOSIX `ProcessSessionSupervisorV1`.

## 6. 2026-12-11 Plan 4 Common Bootstrap on Linux Queue & Stage-Receipt Alignment

Plan 4's `76` open Linux common bootstrap items (`26` TODOs + `50` Bugs pinned at `7dfdc5d890`, synced to `f53641eedff`) are governed by [Plan 4 Decision Plan](../../release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md), [Plan 4 Carbon Review & Replan](../../release/1.0.0/plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md), [Plan 4 Carbon Architecture v1](../../../04_architecture/infra/plan4_common_bootstrap_linux_carbon_v1.md), and [Plan 4 Carbon Detail Design v1](../../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md), aligning `bootstrap.shs` (`phase1..phase7`, including live `phase7.shs` `SIMPLE_LINKER=internal`) with `simple.plan4.stage-receipt/v1` cross-plan publication for Plans 2 and 3.

