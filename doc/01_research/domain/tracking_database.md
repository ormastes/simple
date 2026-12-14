# Domain Research: Tracking Database v2 Taxonomy, Effort & Acceptance Policy

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`

---

## 1. Industry Issue-Tracking & Verification Taxonomies

Modern systems-engineering trackers separate orthogonal classification, scoping, effort, and verification receipts from lifecycle state:

| System | Applicability / Environment Scoping | Component Hierarchy | Work Kind | Effort & Actuals |
|---|---|---|---|---|
| **Chromium Issue Tracker / Monorail** | Explicit `OS` (`Linux`, `Windows`, `Mac`, `Fuchsia`, `All`) + `FoundIn` / `VerifiedIn` | `Domain>Subcomponent` (e.g., `Blink>Layout`, `Internals>GPU`) | `Type` (`Bug`, `Feature`, `Cleanup`, `Build`, `Task`) | Priority (`P0..P4`) orthogonal to effort/owner |
| **LLVM / GCC Bugzilla** | Multi-axis Target Triple (`Host`, `Target`, `ABI`, `Backend`, `Optimization`) | `Product > Component` 2-level hierarchy | Defect vs enhancement vs regression vs test | Separate from severity/priority |
| **Linear / Jira Engineering** | Custom multi-select environment / configuration fields | Teams & Components + Secondary Affected Components | Work type orthogonal to priority | Forecast vs actual time (minutes/hours) separate from `unknown` |
| **SPipe / Release Engineering** | Route-bound acceptance criteria + SHA-pinned execution receipts | Root owner module + affected modules | `implementation`, `verification`, `release_qualification`, etc. | Active vs machine vs lead calendar time |

### Key Takeaways for Simple Tracking DB v2
1. **7 Applicability Scopes + 14 Structured Selector Dimensions:**
   - Splitting applicability (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) from 3 review confidences (`unreviewed`, `candidate`, `reviewed`) and 14 selector dimensions (`host_os`, `target_os`, `host_arch`, `target_arch`, `abi`, `object_format`, `execution`, `backend`, `stage`, `memory_profile`, `environment`, `toolchain`, `provider`, `device`) prevents a shared file path from silently implying cross-OS compatibility.
2. **18 Component Families + `<family>.<child>`:**
   - Aligns directly to Simple's MDSOC+ architecture (`language`, `compiler`, `interpreter`, `jit`, `loader`, `linker`, `runtime`, `core_lib`, `platform`, `simpleos`, `toolchain`, `testing`, `developer_tools`, `app_lib`, `apps`, `infrastructure`, `docs`, `unknown`), with secondary components isolated to `*_affected_components`.
3. **16 Orthogonal Work Kinds:**
   - Separates what an item *is* (`bug`/`todo`/`feature`/`task`) from what work is *needed* (`implementation`, `verification`, `investigation`, `research`, `design`, `test_development`, `refactor`, `performance`, `documentation`, `migration`, `integration`, `maintenance`, `release_qualification`, `triage`, `mixed`, `unknown`).
4. **Minute-Based Effort (`active` vs `machine` vs `lead`) with Honest `unknown`:**
   - Replacing fixed 1–5 points with minute triples `(low_min, likely_min, high_min)` over 6 metrics (`active`, `machine`, `lead`, `actual_active`, `actual_machine`, `actual_elapsed`) distinguishes human engineering time from CI/QEMU/bootstrap machine time and blocked calendar wait time, while forcing `unknown`/`not_applicable` states to carry empty numeric fields instead of fabricated estimates.

---

## 2. Git-Backed Plain-Text Database & Acceptance Policy Patterns

For concurrent multi-agent Git/JJ repositories:
1. **Frozen Base Rows + Uniform Side Tables:** Keeping `bugs` (10), `todos` (11), `features` (27), and `tasks` (7) width-frozen avoids breaking existing parsers and shape checks while adding the 8 canonical v2 side tables.
2. **Per-Item Shards + Byte-Preserving Locked `.csm` Updates:** Sharding `bug_*` tables into `doc/08_tracking/bug/db/<bug_id>.sdn` eliminates merge/seal contention on `bug_db.sdn`, while `FileLock` + `.wal` guard + `.csm` verify/rotate + `file_atomic_write` protects unsharded DBs (`todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`).
3. **Common One-Lane Closure Policy (§9):**
   - Explicitly answers the cross-platform triage dilemma: a `reviewed` `common` item with non-empty `review_ref` and `root_owner_ref` closes globally on one eligible passing lane (`allowed_common_global`), provided zero `fail` receipts exist, while keeping independent OS release qualification gates intact (`release_qualification_independent = true`).
   - Non-`common` or unreviewed/contradictory items fail closed with explicit typed verdicts (`needs_triage`, `refused_unreviewed_scope`, `refused_wrong_platform`, `refused_wrong_route`, `refused_missing_evidence`, `refused_contradictory_failure`, `refused_invalid_receipt`, `verification_pending`).
