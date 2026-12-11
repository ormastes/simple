# Compiler @sanitize & @no_sanitize Attribute Governance

- **Source Spec:** [sanitize_attribute_tag_spec.spl](../../../../test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl)
- **Source Hash (SHA-256):** `49db98ff4ada2a3f44d2dd74823e1c2b6715e73f20408bd544a67223a7bf6d33`
- **Status:** Active

## Purpose & Audience

Documents `@sanitize` and `@no_sanitize` closed-domain attribute registration, mandatory `reason:` enforcement, external SDN profile allow-list intersection, and unprepared-target refusal for compiler frontend and toolchain engineers.

## Scope & Preconditions

- Modules covered: `compiler.common.attributes`, `compiler.frontend.sanitize_attrs_v1`, `compiler.driver.driver_xray_policy`.
- Preconditions: closed member domain `["address", "undefined", "memory", "thread", "leak"]`; zero new compiler unit back edges.

## Primary Workflow

1. Validate `@sanitize` and `@no_sanitize` arguments through `validate_attribute_tags` and `parse_and_validate_sanitize_attrs_v1`.
2. Intersect optional source tags with external `sanitizer:` allow-list profiles (`tagged_functions: true`) without expanding scope past explicit allow-lists.
3. Gate driver admission on `simple.sanitizer/profile-v1` preparation so unprepared targets fail closed with `InstrumentationAbsent`.

## Scenarios

- Step 1: Query `attr_parameter_domain_kind("sanitize", "")` and intersect `@sanitize` families against an address-only SDN profile while verifying `xray_is_never_instrumented_module_v1`.
- Step 2: Validate `@no_sanitize(address)` with a missing `reason:` expecting rejection (`ok=false`) while preserving `required_bounds_suppressed=false` and rejecting unprepared targets.
- Step 3: Decode `launch` vs `attach` profiles and confirm admission succeeds only on prepared targets.
- Step 4: Parse `@sklee("bucket-small")` with zero solver loads and reject empty `@sklee()` with `E_SKLEE_EMPTY_PROFILE`.

## Verification & Expected Outcomes

Invalid or un-reasoned `@no_sanitize` declarations fail closed; required bounds enforcement remains non-suppressible; unprepared targets cannot advertise automatic instrumentation coverage.

## Evidence & Provenance

```text
closed_domain_members=5; effective_merged_families=1 (address)
missing_reason_ok=false; required_bounds_suppressed=false; unprepared_err=true
launch_digest != attach_digest; prepared_admit=true
```

## Requirements Traceability

- `REQ-SAN-022` · `REQ-SAN-023` · `REQ-SAN-024` · `REQ-SKL-001`

## Unsupported Modes & Limitations

- Optional `@sanitize` tags are metadata hints only; runtime authority belongs exclusively to Spy and the admitted build manifest.

## Troubleshooting & Recovery

- On `E_NOSAN_REASON_REQUIRED`, add an explicit audit justification (`reason: "reviewed boundary"`). On `InstrumentationAbsent`, rebuild or launch under a prepared provider.

## Generation History

- Generated and verified against SHA-256 `49db98ff4ada2a3f44d2dd74823e1c2b6715e73f20408bd544a67223a7bf6d33` on 2026-12-11.
