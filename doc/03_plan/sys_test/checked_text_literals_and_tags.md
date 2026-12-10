# System Test Plan — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Feature Slug:** `checked_text_literals_and_tags`
**Architecture:** [checked_text_literals_and_tags_carbon_v1.md](../../04_architecture/language/checked_text_literals_and_tags_carbon_v1.md)
**Feature Requirements:** [checked_text_literals_and_tags.md](../../02_requirements/feature/checked_text_literals_and_tags.md)
**NFR Requirements:** [checked_text_literals_and_tags.md](../../02_requirements/nfr/checked_text_literals_and_tags.md)
**Detail Design:** [checked_text_literals_and_tags_carbon_design_2026-12-10.md](../../05_design/language/checked_text_literals_and_tags_carbon_design_2026-12-10.md)
**Executable SPipe Targets:**
- `test/03_system/language/policy/checked_text_literals_spec.spl`
- `test/03_system/language/policy/typed_attribute_tags_spec.spl`
**Generated Manual Targets:**
- `doc/06_spec/03_system/language/policy/checked_text_literals_spec.md`
- `doc/06_spec/03_system/language/policy/typed_attribute_tags_spec.md`

---

## 1. Built-In SPipe Matchers Only

All assertions MUST use ONLY built-in SPipe matchers:
`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
No `pass_todo`, no dummy assertions, and zero `*_spec.spl` files under `doc/06_spec/`.

---

## 2. System Scenario & Traceability Matrix

| Scenario ID | Requirement | Steps & Real Assertions | Expected Evidence |
|---|---|---|---|
| `CTL-SYS-01` | `REQ-CTL-004..006` | Construct `"127.0.0.1"_ip`, `"::1"_ip`, `"127.0.0.1"_ipv4`, `"::1"_ipv6`, `"assets/icon.png"_file`; verify octets/halves/path match equivalent constants and match `IpAddr.parse` on valid & malformed inputs (`E_INVALID_LITERAL_FORMAT`). | `checked_text_literals_spec.spl` |
| `CTL-SYS-02` | `REQ-CTL-001..003` | Verify adjacency (`"..." _ip` rejected), interpolation rejection, multibyte UTF-8 span offset, raw string admission, numeric suffix reuse, and competing suffix owner ambiguity diagnostic. | `checked_text_literals_spec.spl` |
| `CTL-SYS-03` | `REQ-CTL-004`, `REQ-CTL-010` | Verify untaken `if false:` branch with invalid `"999.0.0.1"_ip` fails pre-DCE across Dev/Debug/Release/Reliable and `--check-literals`; verify `@when(false)` platform exclusion follows existing rules. | `checked_text_literals_spec.spl` |
| `CTL-SYS-04` | `NFR-CTL-003..005` | Verify deterministic cache key sensitivity (literal, validator, grammar, target triple/ABI, unrelated edit invariance) and zero `.parse` lowering on admitted literals + array value ownership. | `checked_text_literals_spec.spl` |
| `CTL-SYS-05` | `REQ-CTL-007..009`, `NFR-CTL-007` | Verify `@repr(C)` == `@repr("C")` layout equivalence, `@export(C)`, `@target(avx512)`, typo `avx521` -> `E_UNKNOWN_TAG`, unsupported `avx512` on `aarch64` -> `E_UNSUPPORTED_TARGET_FEATURE`, extensible `W_UNKNOWN_TAG` + allowance, free-text preservation. | `typed_attribute_tags_spec.spl` |
| `CTL-SYS-06` | `REQ-CTL-009`, `REQ-CTL-011` | Verify `SPL-TAG-001` detection & EasyFix migration (`@repr("C")` -> `@repr(C)`, `@export("C", name: "x")` -> `@export(C, name: "x")`), unknown tag non-autofix, and `sffi_lint` bare-tag parity. | `typed_attribute_tags_spec.spl` |
