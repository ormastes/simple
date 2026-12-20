# GUI Design — Conceptual Interface Help Center, Generated Settings Editor & Caret Trace Inspector (Carbon)

**Date:** 2026-12-10 (KST)
**Companion Detail Design:** [conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md](conceptual_interface_sdn_sspec_help_config_carbon_design_2026-12-10.md)

---

## 1. Responsive Layout Blueprint

1. **Help Center & F1 Inspector Drawer:**
   - **Header:** Concept title, canonical ID badge (`simple.build.parallel_jobs`), requirement link (`REQ-BUILD-PARALLEL-001`), and per-target verification pills (`GUI: verified`, `TUI: verified`, `CLI: verified`; `stale`/`skipped` shown distinctly in amber/red).
   - **Body:** Surface tabs (`CLI` | `GUI/TUI` | `Config`), inheriting concept prose with surface-specific overlays, `step("...")` walkthroughs, and captured screenshot thumbnails (`doc/06_spec/image/...`).
   - **Search Bar:** Sub-20ms indexed lookup over `HelpCatalogV1` (`simple help search <query>` parity).
2. **Generated Settings Form (`simple.config.schema/v1`):**
   - Rendered strictly from schema + active `ConfigGroupLeaseV1` (zero reads of unrelated unloaded groups).
   - Each field displays: typed control (`SpinBoxWithAuto` for `jobs_count`), layer badge (`Workspace`, `User`, `System Lock`, or `Pending Restart`), `Why this value?` popover (`config-explain`), and masked `[REDACTED:secret_ref]` lock indicator for `secret_ref_only` keys.
   - Authority-locked controls render read-only with lock rationale; editing attempts never silently downgrade authority.
3. **Caret Concept-Centered Traceability View (`Feature -> Concept -> Surfaces -> Help/Receipts`):**
   - Interactive DAG nodes matching `cid_trace_verify_v1.spl` (11 edge kinds, 8 explicit verification states).
   - Filter toggles for `Only Gaps`, `Suppressed (IFTR001..IFTR010)`, `Expiring/Invalid (IFTR010)`, and `Target Profile` (`gui` / `tui` / `cli`), reporting verified vs unverified vs `not_applicable` vs suppressed counts in separate denominators.
