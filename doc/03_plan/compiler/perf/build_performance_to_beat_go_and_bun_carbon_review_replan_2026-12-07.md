# Carbon Review & Replan – Build Performance to Beat Go and Bun

**Date:** 2026-12-07 (KST)  
**Branch / Audited Head:** `release/1.0.0` at `afa23c9799ae` (37 commits ahead of audit snapshot `df3c02f05a6c`)  
**Source Proposal:** [build_performance_to_beat_go_and_bun_2026-12-07.md](build_performance_to_beat_go_and_bun_2026-12-07.md)  
**Carbon Architecture v1:** [build_performance_to_beat_go_and_bun_carbon_architecture_v1.md](../../../05_design/compiler/perf/build_performance_to_beat_go_and_bun_carbon_architecture_v1.md)  
**Carbon Agent Tasks:** [build_performance_to_beat_go_and_bun_carbon.md](../../agent_tasks/build_performance_to_beat_go_and_bun_carbon.md)  
**Related Qualification Replan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)  
**Wave 4/5 Ledger:** [carbon_wave4_gap_and_architecture_ledger_2026-12-07.md](../../../09_report/perf/carbon_wave4_gap_and_architecture_ledger_2026-12-07.md)

---

## 1. Live Carbon Infrastructure & Post-Audit Delta (`df3c02f05a6c` → `afa23c9799ae`)

Auditing **Simple — build performance to beat Go and Bun** against live `origin/release/1.0.0` (`afa23c9799ae`) confirms all 16 Section-12 owner paths exist and maps cleanly onto the 16-pack Carbon library DAG ([carbon_lib_packs.sdn](../../../../config/build/carbon_lib_packs.sdn)) and the slim-core closure ratchets ([slim_core_closure_ratchet_spec.spl](../../../../test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl)).

### 1.1 Verified Section-12 Owner Paths on `afa23c9799ae`

- **SCV:** `src/lib/scv/compile_source_inventory.spl`, `src/app/compiler_entrypoint/source_authority.spl`, `src/app/cli/native_build_warm_receipt.spl` — all present.
- **Build Runner & Task Scheduler:** `src/app/buildrunner/runner.spl`, `src/app/buildrunner/cli.spl`, `src/app/buildrunner/stage_trace_v1.spl`, `src/lib/common/task_runner/scheduler.spl`, `src/lib/common/task_runner/analysis_single_flight.spl` — all present.
- **Prebuilt Libraries, Driver & Harness:** `scripts/build/build-carbon-libs.shs`, `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`, `src/compiler/80.driver/cache/package_tldr_metadata.spl`, `src/compiler/80.driver/cache/package_scc_scheduler.spl`, `src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl`, `src/compiler/80.driver/driver_build/native_file_worker_reuse_v1.spl`, `scripts/check/profile-cross-language-full-matrix.shs`, `scripts/check/lib/cross_language_hello_build.py` — all present.

### 1.2 Relevant Commits Landed Since Audit Reference (`df3c02f05a6c` → `afa23c9799ae`)

| PR / Commit | Area | Verified Landed Change | Remaining Gap Targeted by This Plan |
|---|---|---|---|
| `#15165` (`8c8d661e51d6`) | Startup / Linker (`W5-A`) | Wired `spl_init_args` native entry, `--as-needed`, and runtime section-splitting (`exit` stripped `7,096 B` `lld`). | Measure full warm-library fresh-app build `≤500 ms`, link-recipe cache, and Windows COFF/LLD parity. |
| `#15161` (`1395bba317e2`) | PureDB (`W5-B`) | In-place PK index maintenance and single-`fsync` WAL/checkpoint. | Integrate DB + HTTP routes into full-app Bun comparator workload. |
| `#15166` (`7b94b2a478ba`) | HTTP Server (`W5-C`) | Persistent HTTP/1.1 keep-alive loop and `1 KiB` vector parser crossover. | Promote `.data.rel.ro*` for full-app `.smf`/native startup and compare end-to-end against Bun. |
| `#15162` (`0e87585dc337`) | CUDA / DB (`W5-D`) | Resident raw u32 staging, bulk readback, and bitmap crossover. | Retain as optional profile-selected GPU path; keep compiler entry closure unaffected. |
| `#15163` (`7940fc69e423`) | SCV Gateway | Verified live overlay SCV gateway landing on `release/1.0.0`. | Cut redundant Git execs, repeated hash/decode passes, and add early exact-artifact return (`W1`). |
| `#15154` (`4527701dca5d`) | Release CI / MSVC | Fixed incremental cache save crash, added 300m deadline, dynload for Windows MSVC debug. | Qualify warm incremental generation reuse and direct vs buildrunner routes on Windows and Linux. |
| `#15168` (`b6f4a4dfe078`) | Wave 4/5 Ledger | Published consolidated Wave 4/5 profile rollup and `>10%` opponent-gap ledger. | Close build-time, prebuilt Carbon library reuse, async pipeline, and Bun/Go matrix gaps. |

---

## 2. Carbon Replan Matrix Across Waves `BP-W0` – `BP-W6`

To prevent duplicate caches, parallel manifests, or slim-core closure bloat (`CLI_MAIN_CLOSURE_CEILING = 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`), every wave maps directly onto the 16 Carbon packs and existing infrastructure:

| Wave / Lane | Source Plan Sections | Owning Carbon Packs & Modules | Carbon DOD Principle | Acceptance Gate |
|---|---|---|---|---|
| **W0** (`BP-W0`) | §§1–12 Planning & Audit | Docs only (`doc/03_plan/`, `doc/05_design/`, `doc/03_plan/agent_tasks/`) | Zero code/closure delta; align waves with `carbon_lib_packs.sdn` | `build-carbon-libs.shs --check-versions` PASS; `direct-env-runtime-guard.shs` PASS; `0` `.spl` in `doc/06_spec/` |
| **W1** (`BP-W1-SCV`) | §5 SCV Near-Zero Cost | `simple_common`, `src/lib/scv/`, `src/app/compiler_entrypoint/source_authority.spl`, `src/app/cli/native_build_warm_receipt.spl` | Lockless immutable generation handle; reuse generation & witnesses; zero `file_lock` | Unchanged exact hit = `0` compile/link & `0` Git execs; missing output restores artifact; mtime/concurrent-edit/commit-only SPipe specs PASS |
| **W2** (`BP-W2-PREBUILT`) | §4 Prebuilt Carbon Libraries | `compiler_driver` (`libver/`), `compiler_front` (`frontend_shared_parse_cas_v1.spl`), `scripts/build/build-carbon-libs.shs`, `src/app/build/targets/`, `src/app/io/_CliCompile/` | Reuse `carbon_lib_packs.sdn`; strict separation of parse CAS vs semantic iface vs MIR vs archive vs final exe | Two distinct apps reuse same immutable library with `parsed=0, typed=0, lowered=0, emitted=0`; API/private/macro/AOP/generic/target mutations invalidate exact subset |
| **W3** (`BP-W3-FASTPATH`) | §§6–7, §9 Direct Fast Path, Worker & Variants | `compiler_driver` (`driver_build/`, `cache/`), `compiler_codegen` (`linker/`) | Auto direct-dispatch after cache lookup; wire Tarjan `package_scc_scheduler` into build path; retain `ON`/`OFF`/`AUTO` variants | Direct vs worker parity; correlated phase spans (`<=5%` unattributed); SCC scheduling + link-recipe cache + variant reason-code SPipe specs PASS |
| **W4** (`BP-W4-RUNNER`) | §6 Runner API & Bounded Async Pipeline | `src/app/buildrunner/`, `simple_common` (`src/lib/common/task_runner/`) | Shared compiler service API orthogonal to runner; append-only batched journal; byte-token backpressure | Runner `ON`/`OFF` parity; sequential vs pipelined parity; bounded queue/memory; crash recovery & cancellation cleanup SPipe specs PASS |
| **W5** (`BP-W5-BUN-WEB`) | §§8, 10 Factorial Matrix & Bun/Go Comparators | `scripts/check/profile-cross-language-full-matrix.shs`, `scripts/check/lib/cross_language_hello_build.py`, `test/05_perf/build_go_bun/` | Extend existing harness (no duplicate profiler); label absent peers `unavailable` (never `0`); SDN-first | Factorial matrix + Bun (`build`, `build --compile`, `run`, web app) & Go (or explicit `unavailable`) + SPipe oracle specs PASS |
| **W6** (`BP-W6-CARBON-VERIFY`) | §11 Host Verification & Final Receipt | `doc/09_report/perf/build_performance_go_bun_results_2026-12-07.md`, `doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md` | Real physical host measurements only; honest provenance & gap ledger | Cold-app/warm-lib acceptance updated; consolidated median/p95/max + RSS + storage receipt report landed; all Carbon & SPipe gates PASS |

---

## 3. Carbon Rules & Verification Gates

1. **Zero Parallel Infrastructure:** Extend `config/build/carbon_lib_packs.sdn`, `src/lib/scv/`, `src/app/buildrunner/`, `src/lib/common/task_runner/`, `src/compiler/80.driver/`, and `scripts/check/profile-cross-language-full-matrix.shs` directly.
2. **Pack Semver / ABI Discipline:** Run `sh scripts/build/build-carbon-libs.shs --check-versions` on every branch before PR creation. Any additive `pub` symbol in a pack owned by `carbon_lib_packs.sdn` bumps that pack's `semver` (and `abi_minor` where ABI additive).
3. **Zero Slim-Core Closure Growth:** `DEFAULT_COMPOSITION_CLOSURE_CEILING` (`26`) and `CLI_MAIN_CLOSURE_CEILING` (`1669`) must not increase.
4. **SPipe Discipline:** Executable `.spl` specs live only under `test/`; `doc/06_spec/` holds Markdown manuals only (`find doc/06_spec -name '*_spec.spl' | wc -l` = `0`). Use built-in matchers only; no `pass_todo`, no `expect(true).to_equal(true)`, no stubs.
5. **Direct Env/Runtime Guard:** `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` must pass on every lane.
6. **Honest Measurement & Provenance:** Record exact compiler/runtime SHA-256 and `bun`/`go`/`clang`/`lld` versions; never fabricate numbers; mark absent peers `unavailable`.

## 4. Go-Competitive Native Build Plan Addendum (2026-12-07)

- **Primary plan:** [Making Simple Competitive with Go on Native Builds](making_simple_competitive_with_go_native_builds_2026-12-07.md) (audited at `aa3759c3c31a`).
- **Carbon integration addendum:** [Making Simple Competitive with Go on Native Builds — Carbon Addendum](making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md).
- **Root-cause driver & SCV analysis:** [3 SCV Issues Report](../../../09_report/perf/3_scv_issues.md).
- **Extended waves integrated into this roadmap:**
  - `BP-W0B-GO-NATIVE-PLAN` (Wave 0B): Plan preservation + Carbon addendum + agent-task linkage.
  - `BP-W4B-COMP-LINK-OPT` (Wave 4B): Real `iface_digest` prebuilt sidecars, early warm restore + 1-dirty-file inline path, explicit native no-Git SCV mode, 3-way compiler/linker/runtime packaging orthogonality + `PhaseSpanTrackerV1`, `rt_core` vs `rt_glfw` archive split, link replay manifest + `latency|throughput` mode + cached ELF GC.
  - `BP-W5-BUN-WEB` (Wave 5, extended): 2x2x2 static/shared factorial sweep, isolated compile-only & link-only replay lanes, and Go/Bun native parity matrix.
  - `BP-W6-CARBON-VERIFY` (Wave 6, extended): Matched rebuilt Stage 3/4 compiler+linker verification vs Go & Bun + Phase 2 follow-ups (`release/1.0.0` baseline gates and cross-app library proof).
