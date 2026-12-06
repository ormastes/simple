# Design – Carbon-Aligned Bootstrap Redesign & Split GitHub Releases (v1)

**Date:** 2026-12-06  
**Status:** Active  
**Branch:** `release/1.0.0` (`0644d43c9b3`)  
**Proposal:** [bootstrap_redesign_and_github_release_plan_2026-12-06.md](../../03_plan/infra/bootstrap/bootstrap_redesign_and_github_release_plan_2026-12-06.md)  
**Carbon Review & Replan:** [bootstrap_redesign_carbon_review_replan_2026-12-06.md](../../03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md)

---

## 1. Context

The Simple bootstrap and GitHub release pipeline must simultaneously deliver:
1. Per-file incremental compilation inside independently reusable compiler static archives (`lib<unit>.a`),
2. Non-blocking fiber/thread/process pipelining across disk reads, cache checks, parsing, lowering, and object writes under bounded memory,
3. Consolidation of 203 scripts under `scripts/bootstrap/` down to `bootstrap.shs`, `phase1.sh`, and `phase1.bat` backed by compiled Simple owners, and
4. Independent `compiler-v*` and `tools-v*` GitHub releases bound by immutable SHA-256 digests and `QualificationReceiptV2`.

This design builds directly on Simple's existing **Carbon DOD** owners rather than creating parallel subsystems.

---

## 2. Component Architecture

### 2.1 Static Library Units for One-Binary Mode (`library_unit_link_v1.spl` + `library_unit_static_v1.spl`)
- **Current behavior:** `library_unit_select_build_mode_v1` returns `FlatObjects` when `--mode one-binary` is passed, bypassing cached static archives even when `--library-units` is requested.
- **Design change:** Decouple packaging (`one-binary` vs. `dynload`) from library-unit artifact caching (`FlatObjects`, `StaticUnits`, `DynLibUnits`):
  - `--mode one-binary` + `--library-units` (or `SIMPLE_NATIVE_LIBRARY_UNITS=1` / `SIMPLE_LIBRARY_UNITS_STATIC_EXPLICIT=1`) selects **`LibraryUnitBuildModeV1.StaticUnits`**, linking the single executable from cached `lib<unit>.a` archives via `library_unit_static_whole_archive_flags_v1`.
  - `--no-library-units` always opts out cleanly to `FlatObjects`.
  - `--mode dynload` retains `DynLibUnits` default for Phase 3 (`SIMPLE_STAGE3_LIB_DYNLIB` unset or `"1"`).
- **Pack alignment:** `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`, 16 packs, 0 cycles) remains the single source of truth for pack ownership, semver, ABI major/minor, and topological build waves.

### 2.2 Carbon 7-Lane Async Fiber Scheduler (`fiber_scheduler.spl` + `file_fiber_v1.spl`)
- Extend `FiberSchedV1`'s dense flat SoA arrays (`0..6`, zero per-lookup hash maps) with:
  - **`FIBER_WORK_IO_WRITE = 6`** (default cap `max(16, W * 4)`): dedicated lane for async object staging, digest verification, and atomic rename publication so CPU threads start the next file's parse/codegen while I/O writes complete.
  - **Byte-bounded queue backpressure:** track `queued_bytes` and `max_queued_bytes` (default `0` = unbounded for backward compatibility). When `max_queued_bytes > 0` and `queued_bytes >= max_queued_bytes`, `fiber_sched_admit` pauses prefetch (`FIBER_WORK_IO_FILE` / `FIBER_WORK_NET`) and prioritizes finishing lanes (`FIBER_WORK_IO_WRITE`, `FIBER_WORK_CPU_LOWER`) that release memory.
  - **Stage-overlap telemetry (`simple-carbon-fiber-sched-v1`):** extend SDN receipt with `io_write` peak/completed, `max_queued_bytes`, `peak_queued_bytes`, and `backpressure_pauses` so controlled slow-read / slow-write tests prove real overlap.

### 2.3 Bootstrap Product Selection & 3-Script Consolidation (`bootstrap.shs`, `phase1.sh`, `phase1.bat`)
- Add `--product=<slim-compiler|all-libs|all-tools|all>` (default `all` for backward compatibility) to `scripts/bootstrap/bootstrap.shs` and include `product=<value>` in `PHASE_PLAN` / `PATH_ACTION` output so CI can build a slim compiler without incidentally building all tools.
- Maintain `doc/03_plan/infra/bootstrap/bootstrap_caller_inventory_2026-12-06.sdn` tracking all 203 current `scripts/bootstrap/` entries, their callers, and their migration owner (`phase1_launcher`, `bootstrap_manager_spl`, `retired`).
- Enforce a 3-script production allowlist (`bootstrap.shs`, `phase1.sh`, `phase1.bat`) once caller counts reach `0` and `config/check/bootstrap_protected_scripts.sdn` is updated in the same PR.

### 2.4 Independent Split Release Policy (`split_release_policy_v1.spl`)
- **Tag families (mutually exclusive ownership):**
  - Compiler candidate: `compiler-v<semver>-rc.<n>` (prerelease; requires slim debug + slim release + compiler qualification manifest)
  - Stable compiler: `compiler-v<semver>` (promotion of already-qualified candidate digest after full downstream tools + libraries pass)
  - Tools candidate: `tools-v<semver>-rc.<n>` (prerelease; requires complete tool/library inventory passing against an exact `compiler_tag` + `compiler_digest`)
  - Stable tools: `tools-v<semver>` (requires clean-install pass against a designated stable `compiler-v<semver>` digest)
- **Draft-verify-publish invariants:**
  - Serialize per `(product, tag)`.
  - Idempotent retry allowed only when existing draft has identical `artifact_digest` and `source_commit`.
  - Fail closed on any published tag bound to a different digest (`TAG_DIGEST_CONFLICT`), any failed tool blocking stable compiler promotion, or any tools manifest missing exact `compiler_digest` / `runtime_abi`.

---

## 3. Failure Handling

| Failure Scenario | Fail-Closed Response |
|---|---|
| `one-binary` requested with `--no-library-units` | Resolves deterministically to `FlatObjects` without touching static archives. |
| Carbon pack public interface edited without semver/ABI bump | `scripts/build/build-carbon-libs.shs --check-versions` exits `1` (`VERSION_BUMP_REQUIRED`). |
| Memory pressure exceeds `max_queued_bytes` in `FiberSchedV1` | Pauses `IO_FILE`/`NET` prefetch while prioritizing `IO_WRITE`/`CPU_LOWER` completions; never deadlocks reserved write capacity. |
| Unknown `--product=` passed to `bootstrap.shs` | Exits `2` with explicit usage error before launching any phase. |
| Re-publishing existing `compiler-v*` or `tools-v*` tag with different bytes | `split_release_policy_v1` rejects with `TAG_DIGEST_CONFLICT`; never overwrites an existing release digest. |
| Any tool fails in downstream matrix | Blocks `qualify-distribution` and stable `compiler-v*` promotion while leaving `compiler-v*-rc.*` prerelease intact. |
