# Agent Task Breakdown — Spy Sessions & LLVM-Independent Sanitizers (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Carbon Review & Replan:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)
**System Test Plan:** [spy_sessions_and_sanitizers_carbon.md](../sys_test/spy_sessions_and_sanitizers_carbon.md)

---

## 1. File-Disjoint Wave Assignments, Sidecars & Reviewers

| Wave | Primary Owner (Best / Pro Model) | Owned Files (Strict Write Partition) | Lower-Model Sidecar Lane (`Spark` / `Haiku` / `Sonnet` or `N/A`) | Merge Owner & Final Reviewer |
|---|---|---|---|---|
| **WP-0A · Contracts, `std-rt-base` & Pilot Fixtures** | Primary Compiler/Lib Architect (`pro`) | `src/lib/common/rt_base/{semantic_origin_v1,checked_ops_v1}.spl`, `scripts/check/lib_unit_graph/unit_map.txt`, `src/lib/common/trace/{spy_session_contract_v1,sanitizer_profile_v1,spy_evidence_codec_v1,observer_config_v1}.spl`, `src/lib/common/plugin/aspect_params.spl` | **Sidecar (`Sonnet` / `Spark`):** Generate `strict_v1` negative-profile corpus (`SPY-14`), exact-integer extent/i64 boundary vectors (`S03`, `S05`), and `assert(false)`-guarded unit spec scaffolds after primary owner freezes public signatures. | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `std-rt-base` DAG, `d.keys().len()`, zero `primitive_api`). |
| **WP-1A · Sanitizer Pack Inversion & Bug Fixes** | Primary Runtime/Sanitizer Owner (`pro`) | `src/lib/nogc_async_mut/{sanitizer,mem_tracker}/**`, `src/lib/{nogc_sync_mut,gc_async_mut,gc_sync_mut}/{sanitizer,mem_tracker}/**` | **Sidecar (`Haiku` / `Sonnet`):** Audit existing callers of `std.*.sanitizer.*` and `mem_tracker` across `src/` and `test/`, and write `S01`/`S03`/`S05`/`S09`/`S30` dynamic specs against pre-locked interfaces. | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `build-carbon-libs.shs --check-versions` & zero `nogc_async_mut -> nogc_sync_mut` edge). |
| **WP-0B + 1B · Checked Interp Pilot & `@sanitize` Tags** | Primary Interp & Frontend Owner (`pro`) | `src/compiler/00.common/_Attributes/{decl_attrs,attribute_schema_v1}.spl`, `src/compiler/80.driver/driver_xray_policy.spl`, `src/compiler/95.interp/{mir_interpreter,spy_checked_dispatch_v1}.spl`, `src/app/spy/**`, `src/app/cli/{command_registry,help_surface_generated_data}.spl` | **Sidecar (`Sonnet`):** Author `@sanitize` / `@no_sanitize` lint/EasyFix (`SPL-TAG-001`) unit specs (`S22`, `S23`) and `simple spy` CLI golden SDN/JSON parsing fixtures. | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `CLI_MAIN_CLOSURE_CEILING <= 1669`, `S02` zero physical read on stale handle, `S19` no-LLVM pass, `S28` `ExecIR` isolation). |
| **WP-0C · Broker IPC, Partial Attach & Binary Evidence** | Primary Debug/Spy Systems Owner (`pro`) | `src/app/cli_debug/{debug_broker_adapter_v1,spy_broker_endpoint_v1}.spl`, `src/lib/common/trace/spy_evidence_writer_v1.spl`, `src/app/spy/control_v1.spl` | **`N/A`** *(Protocol idempotency `(request_id, request_sha256)`, `O_EXCL \| O_NOFOLLOW` binary fd framing `<= 4,032 B`, and torn-tail crash recovery stay single-owner on `pro`.)* | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `SPY-04`, `SPY-05`, `SPY-08`, `SPY-15`, `S21` 1,000-session soak, `compiler-sync-io-audit.shs`). |
| **WP-1D · History Engines (MSan, TSan, LSan)** | Primary Concurrency & Shadow Owner (`pro`) | `src/lib/nogc_async_mut/sanitizer/{msan_two_plane_v1,tsan_fasttrack_v1,lsan_reachability_v1}.spl` | **Sidecar (`Sonnet`):** Implement slow explicit vector-clock reference oracle and snapshot-copy `memmove` oracle inside `test/01_unit/lib/sanitizer/` (`S26`, `S27`). | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `S14`–`S17`, `S26`–`S27`, `S29`, `SPY-10` pre-attach disclosure). |
| **WP-0D + 1C · Prepared Native Provider & AOT/JIT Parity** | Primary Loader/Backend Owner (`pro`) | `src/compiler/99.loader/{joinpoint_slots,hot_swap_pin}.spl`, `src/compiler/70.backend/**`, `src/lib/common/trace/observer_resident_admission_v1.spl` | **`N/A`** *(Lockless 8-slot `HotSwapSlot` atomics, `JoinpointSlotTable` cutover, and FFI summary verification require single-owner `pro` precision.)* | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `SPY-03`, `SPY-06`, `SPY-11`, `S10`–`S13`, `S20` `<= 2%` / `<= 5%` bootstrap CI). |
| **WP-0E + 1E · Cross-Track Joint Demo & UI/Manual Gate** | Primary Integration & UI Owner (`pro`) | `test/03_system/app/spy/feature/**`, `doc/06_spec/03_system/app/spy/feature/**`, `src/app/ui/**` (Spy Inspector) | **Sidecar (`Sonnet`):** Generate initial `doc/06_spec/03_system/app/spy/feature/*.md` manuals via `spipe_docgen` and populate 16-mask vector gather fixture matrix (`REQ-JNT-002`). | **Merge:** Primary `pro` · **Final Review:** Independent `pro` (verifies `REQ-JNT-001` & `REQ-JNT-002` across Tracks 0–3, `GATE >= 95`/`SCAN >= 95`, 20-Point Carbon Rubric, Stage-2 `--deliberate-red` probe). |

---

## 2. Sidecar Acceptance & Handoff Protocol

1. **Before any sidecar starts:** The primary `pro` owner commits the typed `.spl` interfaces (`semantic_origin_v1.spl`, `checked_ops_v1.spl`, `spy_session_contract_v1.spl`) and fail-fast `assert(false)` SSpec flow helpers (`step_spy_*`).
2. **During sidecar review:** No sidecar PR or diff is accepted until an independent `pro` reviewer verifies:
   - `0` `pass_todo` / `expect(true).to_equal(true)` placeholders remain;
   - `find doc/06_spec -name '*_spec.spl' | wc -l == 0`;
   - `spipe_docgen` generated manuals are readable standalone without opening `.spl` source specs (`GATE >= 95`, `SCAN >= 95`);
   - All Carbon pack version bumps, `lib-split` DAG gates, and `direct-env-runtime-guard.shs` pass cleanly.
