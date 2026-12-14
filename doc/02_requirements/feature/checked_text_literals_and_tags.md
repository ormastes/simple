# Feature Requirements — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Status:** Active Implementation (`release/1.0.0`, Carbon-reviewed)
**Source Plan:** [checked_text_literals_and_tags.md](../../03_plan/language/checked_text_literals_and_tags.md)
**Carbon Replan:** [checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md](../../03_plan/language/checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md)

---

## Functional Requirements

| ID | Requirement | Acceptance Criteria |
|---|---|---|
| `REQ-CTL-001` | **Adjacent checked text literal syntax** | `<text-literal>_<suffix>` requires zero whitespace or comment between token end and `_<suffix>`. Non-adjacent `<text> _<suffix>` never binds as a checked literal. Numeric unit suffixes retain existing semantics. |
| `REQ-CTL-002` | **Static decoded input & interpolation rejection** | Only static admitted literal forms (double-quoted without Simple interpolation, admitted raw strings) qualify. Simple interpolation `{...}`, variables, concatenations, chars, and non-admitted triple-quoted forms are rejected with an explicit diagnostic. |
| `REQ-CTL-003` | **Visible suffix resolution & ambiguity detection** | `SuffixRegistry.resolve_checked_visible` resolves `(input_kind, suffix)` over visible declarations without guessing by capitalizing the suffix. Unbound suffixes emit an error; `>= 2` visible competing bindings emit an ambiguity error naming both owners. Existing `_path` and `LazyPathTemplate` contracts remain intact. |
| `REQ-CTL-004` | **Pre-DCE validation across profiles** | Active checked text literals are validated before dead-code elimination (including inside `if false:` branches) across Dev, Debug, Release, and Reliable. Failure emits `E_INVALID_LITERAL_FORMAT` with UTF-8/escape-adjusted span highlighting the bad component and allowed range. |
| `REQ-CTL-005` | **Shared pure parsing core (IPv4, IPv6, File Path)** | `Ipv4Addr.parse`, `Ipv6Addr.parse`, and `IpAddr.parse` return `Result<T, IpParseErr>` using the exact same pure, host-I/O-free parser used for `"..."_ip`, `"..."_ipv4`, and `"..."_ipv6`. `"..."_file` validates POSIX/Windows lexical path rules without host filesystem or env access. |
| `REQ-CTL-006` | **Typed constant lowering without runtime parsing** | Valid checked text literals lower to typed constants (`IpAddr.V4(Ipv4Addr.from_bytes(...))`, `IpAddr.V6(Ipv6Addr.from_halves(...))`, `Ipv4Addr`, `Ipv6Addr`, `Path`) with zero runtime parse calls, zero unwrap branches, and preserved nominal types across interpreter, JIT, and native codegen. |
| `REQ-CTL-007` | **Typed attribute argument tag domains** | Attribute parameter schemas classify arguments as `Closed` (`@repr`, `@export` ABI, `@target`, `@must`/`@prefer`/`@error_not`/`@warn_not`, `@task.policy`, `@task.latency_hint`), `ExtensiblePassThrough` (`@plugin_meta`, `@metadata`), `FreeText` (`@deprecated`, `@section`, `@unsafe(reason: ...)`, `export(..., name: "...")`), or `Expr`. Bare tags (`@repr(C)`, `@export(C)`, `@target(avx512)`) resolve case-sensitively without lexical variable shadowing. |
| `REQ-CTL-008` | **Unknown tag & target-capability separation** | Closed-domain unknown tags emit `E_UNKNOWN_TAG` (with bounded nearby suggestion only when close, e.g. `avx521` -> `avx512`). Known but target-unsupported features (e.g. `avx512` on `aarch64`) emit `E_UNSUPPORTED_TARGET_FEATURE`. Extensible pass-through unknown tags emit `W_UNKNOWN_TAG` in Dev/Debug and fail in Release/Reliable unless covered by a domain-scoped allowance. |
| `REQ-CTL-009` | **Legacy quoted migration & free-text preservation** | Quoted known tags (`@repr("C")`, `@export("C")`) pass through the exact same domain lookup (quoting cannot admit invalid closed tags), emit identical layout/ABI output to bare tags, and trigger `SPL-TAG-001` (`quoted_attribute_tag`) with a safe EasyFix rewriting to bare spelling while leaving free-text parameters untouched. |
| `REQ-CTL-010` | **`--check-literals` CLI verification mode** | `simple check --check-literals <files...>` runs full active-target checked-literal and attribute-tag validation without code generation and exits non-zero on semantic literal/tag errors. |
| `REQ-CTL-011` | **Codebase bare-tag migration & lint parity** | `sffi_lint.spl`, `mdsoc_plus_ecs_advisory.spl`, and attribute readers recognize bare `@repr(C)`/`@export(C)`; in-tree `src/` code is migrated from quoted tags to bare tags via the updated lint and passes with zero remaining `SPL-TAG-001` findings on migrated files. |
| `REQ-CTL-012` | **Simple spec, SPipe system tests & generated manuals** | `doc/07_guide/language/syntax.md` reflects the implemented contract; executable SPipe scenarios live under `test/03_system/language/policy/` with passing manuals generated under `doc/06_spec/03_system/language/policy/`. |
