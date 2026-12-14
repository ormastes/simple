# Simple Browser — Phase 3 Backlog Readiness & Vulkan Qualification Status

**Date:** 2026-12-14  
**Requirement:** `REQ-SBVP-020`  
**Audit Baseline Commit:** `ea91105e8c775dd909b4145a092ae4eb544c715d`  
**Screener Module:** `src/app/browser_qual/phase_three_backlog_screener.spl` (`simple.browser-phase-three-screener/v1`)  
**Verification Spec:** `test/01_unit/app/browser_qual/phase_three_backlog_screener_spec.spl`

> **Honesty & Closure Disclaimer:** Waves 1–7 have built and verified pure-Simple qualification harnesses, telemetry, host-interpreter + physical `NVIDIA GB10` `gpu_paint_diag_readback` + live Chrome 159 parity captures, and WPT/ECMA/15-market execution suites. **Zero `doc/08_tracking/**` bug or TODO database rows have been closed (`db_rows_closed: 0`), and `gpu_paint_direct_present` swapchain release, SimpleOS guest targets, admitted P3 native benchmarks, and M1–M4 live-site qualification runs remain open.**

---

## 1. Waves 1–7 Accomplishments on `release/1.0.0`

| Wave / Stream | Key Commits & Modules | Verified Host / Source Capabilities |
|---|---|---|
| **W1 (`BVLQ-W1` / `M0` + Agent CLI)** | `084d52b29e5`, `a21dcdfbff2`, `f0ebc89c308` (`src/app/browser/render_lane.spl`, `src/app/browser_qual/vulkan_live_qual_gate.spl`) | `.ttc` SFNT unwrap, BMH UTF-8 search, Pure-Simple CFF Hangul decoder, 4-tier Vulkan provenance classifier (`software`, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, `gpu_paint_direct_present`), fail-closed 15-market / 1,600-slot policy & 25-fixture SHA-256 CAS verifier, headless agent `run-steps` CLI, and all 9 §6.5 harness negative controls. |
| **W2–W4 (Streams A, E, F, G & Coordinator)** | `c35ddb87cb6`, `cc7ed99a07a`, `3b0e01b1ed8`, `e7a7b1dbff7`, `bf1c5a3f014` (`src/app/browser/`, `src/app/browser_qual/paired_chrome_rank_and_render_credit.spl`) | Stream A shell panels, Stream E 64x64 `DirtyTileDamageGrid` + UHD 4K budget & recovery telemetry, Stream F resource milestone graph / HTTP cache / SRI, Stream G 1,600-slot rank importer + paired Chrome scheduler + §6 evidence scrubber + per-feature DrawIR render-credit oracle (`TODO 1340` oracle), and live runtime coordinator (`REQ-SBVP-013`). |
| **W5 (`REQ-SBVP-014`..`016`)** | `2f32aaba890`, `46817858af0`, `fce0c1e882b` (`css_layout_invalidation_and_geometry.spl`, `js_event_loop_and_input_conformance.spl`, `aqua_contact_sheet_and_a11y_audit.spl`) | Incremental CSS layout invalidation & pixel parity, `<= 1px` geometry & hit-target gate, negative `z-index` live probe, 5-phase JS event-loop scheduler, transformed hit-testing, shadow DOM dispatch, IME & repo-family proofs, multi-DPI Aqua contact sheets (`100/125/150/200%`), 8-state x 5-mode WCAG matrix, and icon catalog audit. |
| **W6 (`REQ-SBVP-020` Backlog Screener)** | `src/app/browser_qual/phase_three_backlog_screener.spl`, `test/01_unit/app/browser_qual/phase_three_backlog_screener_spec.spl` | Canonical deduplicated inventory of all 41 browser bugs, 2 shared dependency bugs, and 47 TODO records; fail-closed tracking v2 §9/§10 closure gate (`evaluate_tracking_v2_closure_gate`); canonical SDN backlog report (`format_phase_three_backlog_report_sdn`). |
| **W7 (`REQ-SBVP-021`..`024` Aqua Capsules, Physical Vulkan + Chrome 159 & WPT/ECMA/15-Market Qual)** | `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl`, `src/lib/common/ui/compare_view.spl`, `src/app/browser/vulkan_cpu_chrome_bench.spl`, `src/app/browser_qual/physical_vulkan_and_chrome_live_qual.spl`, `wpt_ecma_and_country_suite.spl` | Replaced `aqua_*` traffic-light dots with geometric `─ □ ×` satin capsules (`version_bump_required: 0`), fixed `compare_view.spl` narrowing, verified `NVIDIA GB10` `device_readback` + live Chrome 159 parity + 4-column comparison PNG + `browser_liquid_dark_vulkan_rendered.png`, and ran 8 WPT (`Worker` reported `unsupported`), 8 ECMA/event-loop/IME, 15-market 25-fixture CAS corpus, and Korean vertical search/back milestone suites. |

---

## 2. Audited Dec-14 Phase 3 Backlog Inventory (Deduplicated)

### 2.1 Browser Bug Candidates (41 Browser + 2 Shared Dependency Bugs)

| Category | Count | Breakdown |
|---|---:|---|
| **Total browser bug candidates** | **41** | **16** `open` (`8` direct + `8` linked) + **25** `verification_pending` (`25` direct) |
| **Priority distribution** | **41** | **4** `P1` (all `verification_pending`), **10** `P2` (`1 open + 9 verification_pending`), **27** `P3` (`15 open + 12 verification_pending`) |
| **Host-interpreter prequalified** | **16** | `verification_pending` bugs on `p3_native_host` (excluding `p3_v21_pop_option_and_array_repeat_global_lowering_2026-11-30`, which requires native LLVM lowering); **still require admitted P3 native execution to close** |
| **Awaiting P3/P4 native, physical GPU, or SimpleOS guest** | **25** | All `16` `open` bugs + `1` native LLVM lowering P1 + `5` SimpleOS guest bugs + `1` P3 native perf bug + `2` P4 artifact/perf bugs |
| **Shared dependency bugs (separate root owners)** | **2** | `lib_specs_import_133_modules_that_do_not_exist_2026-08-04` (`TODO 1260`), `check_scripts_vacuity_census_2026-08-17` (`TODO 1277`) |

Proof-route breakdown across the 41 browser candidates:
- `p3_native_host`: **26** (`9 open + 17 verification_pending`)
- `p3_guest_simpleos`: **5** (`0 open + 5 verification_pending`)
- `p4_artifact_perf`: **4** (`2 open + 2 verification_pending`)
- `p3_native_perf`: **3** (`2 open + 1 verification_pending`)
- `p3_physical_vulkan`: **3** (`3 open + 0 verification_pending`)

### 2.2 Unique TODO Screening Records (47 Total)

- **Status counts:** **20** `blocked` + **27** `open` = **47** unique TODOs.
- **Priority counts:** **1** `P0`, **5** `P1`, **18** `P2`, **22** `P3`, **1** `N2`.
- **Work-kind counts:** `documentation` **9**, `implementation` **21**, `performance` **5**, `triage` **3**, `verification` **9**.
- **DB reconciliation note:** Direct inspection of `doc/08_tracking/todo/todo_db.sdn` confirms TODOs `586` and `587` are recorded as `blocked`, matching the plan's reconciled total of `20 blocked + 27 open`.

---

## 3. Fail-Closed Tracking v2 §9/§10 & Remaining Phase 3 / M1–M4 Gates

`evaluate_tracking_v2_closure_gate` enforces four non-negotiable closure barriers before any bug or TODO row may transition to `fixed`, `completed`, or `verified`:

1. **Admitted Phase 3 Producer Gate (`BLOCKED_AWAITING_ADMITTED_P3_PRODUCER`):** Runs from `bootstrap_seed`, `rust_seed`, or `interpreter` mode are unconditionally blocked from closing tracking items.
2. **Physical Hardware Vulkan Gate (`BLOCKED_PHYSICAL_VULKAN_REQUIRED`):** Any `p3_physical_vulkan` candidate requires `is_hardware_gpu == BrowserFlag.On` and a non-software Vulkan device (`browser_vulkan_is_hardware_device_name` rejects `llvmpipe`, `lavapipe`, `swiftshader`, `virgl-sw`, and empty names). Software frames, `cpu_paint_vulkan_present`, `gpu_paint_diag_readback`, and `headless_offscreen` frames carry **0 release credit**. Open hardware/driver defects (`browser_has_no_vulkan_render_lane_2026-08-15`, `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23`, `layout_gpu_semantic_device_boundary_2026-07-31`) and shared Vulkan TODOs (`198`, `416`, `417`, `505`, `1308`, `1343`) remain open until physical GPU traces prove `gpu_paint_direct_present` with zero routine full-frame readback.
3. **SimpleOS Guest Target Gate (`BLOCKED_GUEST_TARGET_REQUIRED`):** All 5 `p3_guest_simpleos` candidates (`wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`, `freestanding_text_local_recompare_flips_material_admission_2026-08-10`, `simpleos_baremetal_backend_resolve_empty_override_rt_process_run_trap_2026-08-11`, `simpleos_simple_web_decode_string_fault_storm_2026-07-12`, `simpleos_wm_gate_provenance_reject_after_boot_chain_fixes_2026-08-04`) require `is_target_guest == BrowserFlag.On` receipts from SimpleOS/QEMU runs and are blocked on host-only passes.
4. **Tracking v2 §9/§10 Policy Gate (`FAIL_TRACKING_V2_POLICY`):** Closure requires `confidence == "reviewed"`, `applicability != "unknown"`, non-empty `review_ref` and `root_owner_ref` for `reviewed` `common`, `acceptance_count >= 1`, `executed_count > 0`, `fail_receipts == 0`, and non-empty `source_sha`, `evidence_ref`, and `environment_id`. Eligible closures emit `ELIGIBLE_COMMON_GLOBAL` or `ELIGIBLE_PLATFORM_SELECTOR` with `release_qualification_independent = true`.

### Remaining Program Milestones (`M1`–`M4`)

- **M1 (85-slot / 50-site / 100-journey pilot):** Harness and ledger code exist (`paired_chrome_rank_and_render_credit.spl`, `vulkan_live_qual_gate.spl`); live execution against pinned Chrome on physical hardware has not run.
- **M2 (400-slot / 300-site / 3-OS beta & WPT/Test262/Speedometer 3.1):** Requires admitted P3/P4 native binaries across Linux (`x86_64`, `aarch64`), Windows (`x86_64`), and macOS (`arm64` MoltenVK) plus non-Linux renderer baselines (`TODO 870`).
- **M3 (1,600 core slots / 1,500 distinct sites / 30,000 fixtures / 3,000 journeys):** Requires `>= 98%` global and `>= 95%` per-market evaluable pass rates, `<= 1` CSS px / `<= 0.5%` stable pixel parity, `<= 16.7 ms` 60 Hz Vulkan `gpu_paint_direct_present` pacing (`>= 99%` frames), and 0 open P0/P1 defects.
- **M4 (24h soak & signed release packet):** Requires two consecutive qualifying RC runs, 24-hour mixed-tab soak stability, and signed package/rollback rehearsal.
