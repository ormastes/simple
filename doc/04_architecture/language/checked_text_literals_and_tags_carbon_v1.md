# Carbon Architecture v1 — Checked Text Literals and Typed Attribute Tags

**Status:** Approved Carbon Design (`release/1.0.0`, `2026-12-10`)
**Replan Reference:** [checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md](../../03_plan/language/checked_text_literals_and_tags_carbon_review_replan_2026-12-10.md)
**Detail Design:** [checked_text_literals_and_tags_carbon_design_2026-12-10.md](../../05_design/language/checked_text_literals_and_tags_carbon_design_2026-12-10.md)

---

## 1. Component & Pipeline Topology

```mermaid
flowchart TD
  SRC["Source (.spl): \"127.0.0.1\"_ip / @repr(C) / @target(avx512)"] --> LEX["CoreLexer + PrimaryParser (10.frontend/core)"]
  LEX -->|"adjacent text + suffix"| REG["SuffixRegistry (00.common/suffix_registry.spl)"]
  REG -->|"Resolved(entry)"| VAL["Pure Validators (std.common.net.addr + lexical path)"]
  REG -->|"Unbound / Ambiguous"| DIAG["DiagnosticV1 / DiagnosticRulePolicy"]
  VAL -->|"Valid"| CONST["Typed Constant Lowering (IpAddr.V4 / V6 / Ipv4Addr / Ipv6Addr / Path)"]
  VAL -->|"Err(IpParseErr)"| SPAN["UTF-8 / Escape Span Mapper -> E_INVALID_LITERAL_FORMAT"]
  LEX -->|"@attr(arg)"| ATTR["Typed Attribute Tag Resolver (00.common/_Attributes)"]
  ATTR -->|"Closed / Extensible / FreeText"| TAGCHK["Domain + Target Feature Validator -> E_UNKNOWN_TAG / W_UNKNOWN_TAG"]
  CONST --> DOWN["Bridge / HIR / MIR / Interp / Native"]
  ATTR --> DOWN
  SRC --> LINT["StaticLint + EasyFix (SPL-TAG-001, SFFI, MDSOC)"]
```

---

## 2. Carbon Pack & Closure Boundary

- **Modified Packs (`config/build/carbon_lib_packs.sdn`):**
  - `simple_common`: owns `IpParseErr`, `Ipv4Addr.parse`, `Ipv6Addr.parse`, `IpAddr.parse` in `src/lib/common/net/addr.spl`.
  - `compiler_front`: owns checked suffix registry metadata (`00.common/suffix_registry.spl`), typed attribute tag domain schema (`00.common/_Attributes/`), frontend checked literal parsing/validation/lowering (`10.frontend/core/`), and flat-AST bridge parity (`10.frontend/_FlatAstBridge/`).
  - `compiler_hir`: owns updated semantic lints (`sffi_lint.spl`, `mdsoc_plus_ecs_advisory.spl`, `attribute_tag_lint.spl`).
  - `compiler_codegen`: owns `90.tools/suffix_registry.spl` alignment and `90.tools/lint/` rule registration (`SPL-TAG-001` + EasyFix).
  - `compiler_driver`: owns `--check-literals` wiring in `src/app/cli/check.spl` with zero new files added to `src/app/cli/main.spl` closure (`<= 1669`).

---

## 3. Architectural Invariants

1. **Pure Compile-Time Validation Before DCE:** Checked text literals are validated during active-source frontend/semantic checking (including untaken `if false:` branches) using host-I/O-free validators. Target-excluded `@cfg`/`@when` blocks follow existing preprocessor exclusion rules.
2. **No Runtime Parse Lowering:** An admitted valid checked literal lowers directly to typed value construction (`IpAddr.V4(Ipv4Addr.from_bytes(a, b, c, d))`, `IpAddr.V6(Ipv6Addr.from_halves(hi, lo))`, `Path(path: s)`) — never to a runtime `.parse().unwrap()` call.
3. **Closed vs. Extensible vs. Free-Text Attribute Domains:** Every attribute parameter specifies its domain kind once in `00.common/_Attributes/`. Legacy quoted spellings in tag positions traverse the exact same lookup so quoting never bypasses closed-domain validation.
4. **Deterministic Cache Keys:** Cache keys hash `(binding_id, type_id, validator_fingerprint, grammar_version, cache_format_version, decoded_bytes, target_triple, target_abi)` via SHA-256 without host memory addresses or intern slot numbers.
