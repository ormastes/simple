# Typed Attribute Tags Policy Specification

**Executable SSpec:** [typed_attribute_tags_spec.spl](../../../../test/03_system/language/policy/typed_attribute_tags_spec.spl)
**Plan & Requirements:** [checked_text_literals_and_tags.md](../../../03_plan/language/checked_text_literals_and_tags.md) · [feature requirements](../../../02_requirements/feature/checked_text_literals_and_tags.md)
**Requirements Covered:** `REQ-CTL-007`, `REQ-CTL-008`, `REQ-CTL-009`, `REQ-CTL-011`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

## Overview

Verifies typed attribute parameter domains (`@repr`, `@export`, `@target`, optimization hints, `@task`, extensible `plugin_meta`/`metadata`), dual-reader layout/ABI equivalence across bare and legacy quoted forms, closed vs extensible diagnostics (`E_UNKNOWN_TAG`, `E_UNSUPPORTED_TARGET_FEATURE`, `W_UNKNOWN_TAG`), and `SPL-TAG-001` EasyFix migration.

## Scenarios

### Scenario 1 — Bare and Quoted Layout and Export Equivalence

- **Step:** Compare `LayoutAttr` and `ExportAttr` for `@repr(C)` vs `@repr("C")` and `@export(C)` vs `@export("C")` (`REQ-CTL-007`).
- Confirms identical `TypeLayoutKind.C`, field order preservation, packing flags, and `ExportAttr.export_name` (`"c_sym"`) across bare and quoted forms, and verifies pure-Simple `parse_module` acceptance of `@repr(C)` and `@export(C)`.

### Scenario 2 — Closed-Domain Typos vs Unsupported Target Capabilities

- **Step:** Diagnose `@target(avx521)` as `E_UNKNOWN_TAG` and `@target(avx512)` on `aarch64` as `E_UNSUPPORTED_TARGET_FEATURE` (`REQ-CTL-007`).
- Confirms registered feature `"avx512"` on `x86_64-unknown-linux-gnu` produces 0 errors, typo `"avx521"` suggests `"avx512"`, and valid `"avx512"` on `aarch64-unknown-linux-gnu` reports `E_UNSUPPORTED_TARGET_FEATURE`.

### Scenario 3 — Extensible Pass-Through Metadata Across Profiles & Tiers

- **Step:** Emit `W_UNKNOWN_TAG` in dev, deny in release/reliable unless explicitly allowed, and keep free text (`REQ-CTL-008`).
- Confirms `@plugin_meta(custom_vendor_flag)` warns (`W_UNKNOWN_TAG`, `"warning"`) in `"dev"`, errors (`"error"`) in `"release"` / `"reliable"`, succeeds (`PASS_THROUGH_ALLOWED`, `"info"`, `preserved_opaque=true`) when granted `AttrTagAllowance(domain: "plugin_meta", member: "custom_vendor_flag")`, and leaves free-text `@deprecated("Use new_fn instead")` untouched.

### Scenario 4 — `SPL-TAG-001` Detection and Safe Bare-Tag EasyFix

- **Step:** Rewrite `@repr("C")` and `@export("C")` safely while refusing invalid quoted tags (`REQ-CTL-009`, `REQ-CTL-011`).
- Verifies `check_attribute_tags_source` emits `SPL-TAG-001` (`has_fix=true`) for `@repr("C")` and `@export("C", name: "c_hdr")`, `apply_attribute_tag_easyfix_source` yields clean `@repr(C)` and `@export(C, name: "c_hdr")` with 0 remaining findings, and unknown quoted `@repr("Bogus")` emits `E_UNKNOWN_TAG` (`has_fix=false`).
