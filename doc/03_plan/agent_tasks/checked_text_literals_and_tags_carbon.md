# Agent Task Breakdown — Checked Text Literals and Typed Attribute Tags (Carbon)

**Date:** 2026-12-10
**Target Branch:** `release/1.0.0`
**Sidecar Lanes:** `N/A` (single high-capability Carbon execution lane)
**Merge Owner:** Primary execution session (`work/checked-literals-tags-carbon-20261210`)
**Final Reviewer:** Primary execution verification against `gh pr diff` (`P0=0`, `P1=0` required before merge)

| Task | Owner | Deliverable |
|---|---|---|
| T1 | Primary Lane | Sync `release/1.0.0`, inventory baseline, save SPipe & Carbon docs (`research`, `requirements`, `carbon_review_replan`, `architecture`, `design`, `agent_tasks`, `sys_test`) |
| T2 | Primary Lane | Implement `IpParseErr` + `Ipv4Addr.parse` / `Ipv6Addr.parse` / `IpAddr.parse` in `src/lib/common/net/addr.spl` + pure lexical path validator |
| T3 | Primary Lane | Extend `SuffixRegistry`, `layout_attrs.spl`, `decl_attrs.spl`, `attributes.spl`, and `config/policy/diagnostic_policy.sdn` |
| T4 | Primary Lane | Wire frontend pre-DCE validation, UTF-8 span mapping, typed constant lowering, bridge/interp parity, and `--check-literals` |
| T5 | Primary Lane | Update `sffi_lint.spl` & `mdsoc_plus_ecs_advisory.spl`, add `SPL-TAG-001` lint + EasyFix, and migrate bare tags across `src/` |
| T6 | Primary Lane | Update `doc/07_guide/language/syntax.md` + `units.md`, add unit & SPipe policy specs + `doc/06_spec/` manuals, verify Carbon packs/audits/checks, and land PR onto `release/1.0.0` |
