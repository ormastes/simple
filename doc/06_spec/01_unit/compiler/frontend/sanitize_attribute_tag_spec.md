# sanitize_attribute_tag_spec

> Validates @sanitize and @no_sanitize closed-domain compiler tag registration, reason enforcement,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sanitize_attribute_tag_spec

Validates @sanitize and @no_sanitize closed-domain compiler tag registration, reason enforcement,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates @sanitize and @no_sanitize closed-domain compiler tag registration, reason enforcement,
allow-list merge precedence with external SDN profiles, and driver xray capability admission.

Scope: compiler.frontend.sanitize_attrs_v1, compiler.common.attributes, compiler.driver.driver_xray_policy
Requirements: REQ-SAN-022, REQ-SAN-023, REQ-SAN-024, REQ-SKL-001
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### registers closed domains for sanitize/no_sanitize and merges tag scope with external profiles

_Section: Primary workflow_

- Query attr_parameter_domain_kind and resolve effective family intersection against profile allow-list
   - Expected: dom == AttrTagDomainKind.Closed is true
   - Expected: members.len() equals `5) # explained: address, undefined, memory, thread, leak`
   - Expected: merged.len() equals `1) # explained: profile allow-list caps tag expansion to address only`
   - Expected: sanitizer_family_name_v1(merged[0]) equals `address`
   - Expected: never_san is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-022
step("Query attr_parameter_domain_kind and resolve effective family intersection against profile allow-list")
val dom = attr_parameter_domain_kind("sanitize", "")
val members = attr_closed_domain_members("sanitize")
val prof = sanitizer_profile_parse_sdn_v1("sanitizer:\n  schema_version: 1\n  families: [\"address\"]\n  tagged_functions: true\n").unwrap()
val merged = sanitizer_resolve_effective_families_v1(prof, [SanitizerFamilyV1.Address, SanitizerFamilyV1.Undefined])
val never_san = xray_is_never_instrumented_module_v1("nogc_async_mut.sanitizer.core_engine_v1")
val capture_domain = "members={members.len()}|merged={merged.len()}|never_san={never_san}"
expect(dom == AttrTagDomainKind.Closed).to_equal(true)
expect(members.len()).to_equal(5) # explained: address, undefined, memory, thread, leak
expect(merged.len()).to_equal(1) # explained: profile allow-list caps tag expansion to address only
expect(sanitizer_family_name_v1(merged[0])).to_equal("address")
expect(never_san).to_equal(true)
expect(capture_domain).to_contain("never_san=true")
```

</details>

#### rejects @no_sanitize missing reason: and keeps required bounds checks un-suppressible (negative case)

- Validate @no_sanitize(address) missing reason: and unprepared target extension admission
   - Expected: res.ok is false
   - Expected: res.required_bounds_suppressed is false
   - Expected: unprepared.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-023
step("Validate @no_sanitize(address) missing reason: and unprepared target extension admission")
val sp = Span(start: 0, end: 10, line: 4, col: 1)
val bad_attr = Attribute(name: "no_sanitize", args: [_ident_expr("address")], span: sp)
val res = parse_and_validate_sanitize_attrs_v1([bad_attr])
val unprepared = xray_admit_sanitizer_ext_v1(["simple.sanitizer/profile-v1"], false)
val capture_reject = "ok={res.ok}|bounds_supp={res.required_bounds_suppressed}|unprep_err={unprepared.is_err()}"
expect(res.ok).to_equal(false)
expect(res.required_bounds_suppressed).to_equal(false)
expect(unprepared.is_err()).to_equal(true)
expect(capture_reject).to_contain("bounds_supp=false")
```

</details>

#### distinguishes launch and attach profiles cleanly through unprepared native admission check

- Decode launch vs attach profiles and verify prepared target admission succeeds only when prepared
   - Expected: p_launch.canonical_digest != p_attach.canonical_digest is true
   - Expected: prepared_ok.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-024
step("Decode launch vs attach profiles and verify prepared target admission succeeds only when prepared")
val p_launch = sanitizer_profile_parse_sdn_v1("sanitizer:\n  schema_version: 1\n  mode: launch\n  provider: mir_interpreter\n  family: address\n").unwrap()
val p_attach = sanitizer_profile_parse_sdn_v1("sanitizer:\n  schema_version: 1\n  mode: attach\n  provider: prepared_aot\n  family: address\n").unwrap()
val prepared_ok = xray_admit_sanitizer_ext_v1(["simple.sanitizer/profile-v1"], true)
val capture_modes = "l_dig={p_launch.canonical_digest}|a_dig={p_attach.canonical_digest}|adm={prepared_ok.is_ok()}"
expect(p_launch.canonical_digest != p_attach.canonical_digest).to_equal(true)
expect(prepared_ok.is_ok()).to_equal(true)
expect(capture_modes).to_contain("adm=true")
```

</details>

#### parses optional @sklee metadata with zero solver load and rejects empty @sklee

- Validate @sklee(\
   - Expected: dom_sk == AttrTagDomainKind.FreeText is true
   - Expected: ok_res.ok is true
   - Expected: ok_res.loads_solver_or_worker is false
   - Expected: ok_res.profiles[0].profile_ref equals `bucket-small`
   - Expected: bad_res.ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SKL-001
step("Validate @sklee(\"bucket-small\") and empty @sklee() through parse_and_validate_sklee_attrs_v1")
val sp = Span(start: 0, end: 10, line: 8, col: 1)
val ok_sk = Attribute(name: "sklee", args: [_str_expr("bucket-small")], span: sp)
val bad_sk = Attribute(name: "sklee", args: [], span: sp)
val ok_res = parse_and_validate_sklee_attrs_v1([ok_sk])
val bad_res = parse_and_validate_sklee_attrs_v1([bad_sk])
val dom_sk = attr_parameter_domain_kind("sklee", "")
val capture_sklee = "ok={ok_res.ok}|loads={ok_res.loads_solver_or_worker}|bad_err={bad_res.diagnostics[0].code}"
expect(dom_sk == AttrTagDomainKind.FreeText).to_equal(true)
expect(ok_res.ok).to_equal(true)
expect(ok_res.loads_solver_or_worker).to_equal(false)
expect(ok_res.profiles[0].profile_ref).to_equal("bucket-small")
expect(bad_res.ok).to_equal(false)
expect(capture_sklee).to_contain(E_SKLEE_EMPTY_PROFILE)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl`; SHA-256: `6d1f9c238e3e7a6d20bb5e70cf71e089ffaa0b195de063b423f2e7a56ab5a128`.
