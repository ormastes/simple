# Carbon Detail Design — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Status:** Active Implementation (`release/1.0.0`)
**Architecture:** [checked_text_literals_and_tags_carbon_v1.md](../../04_architecture/language/checked_text_literals_and_tags_carbon_v1.md)

---

## 1. Pure Parsing Core (`src/lib/common/net/addr.spl`)

```simple
struct IpParseErr:
    code: text          # "E_INVALID_LITERAL_FORMAT"
    reason: text        # e.g. "octet out of range (allowed 0..255)"
    component: i64      # 1-based octet/group index, or 0 for structural errors
    byte_start: i64     # inclusive byte offset in decoded input
    byte_end: i64       # exclusive byte offset in decoded input
    expected: text      # e.g. "0..255"
```

- `Ipv4Addr.parse(input: text) -> Result<Ipv4Addr, IpParseErr>`:
  - Rejects empty text, leading/trailing/internal whitespace, `:port`, non-ASCII digits, leading zeros on multi-digit octets (`"01"` invalid, `"0"` valid), component count `!= 4`, and octet `> 255`.
- `Ipv6Addr.parse(input: text) -> Result<Ipv6Addr, IpParseErr>`:
  - Supports 8 colon-separated 1..4-hex-digit groups, single `::` zero compression, and embedded dotted IPv4 tail (`::ffff:192.0.2.1`); rejects `:::`, `>1` `::`, brackets, zone `%`, ports, whitespace, `>4` hex digits, invalid hex.
- `IpAddr.parse(input: text) -> Result<IpAddr, IpParseErr>`:
  - Dispatches to `Ipv4Addr.parse` or `Ipv6Addr.parse` based on separator structure.

---

## 2. Checked Suffix Registry (`src/compiler/00.common/suffix_registry.spl`)

- Extend `SuffixEntry` with defaults preserving numeric unit compatibility:
  - `input_kind: text = "numeric"` (`"numeric"` | `"text"`)
  - `admits_raw: bool = false`, `admits_multiline: bool = false`
  - `grammar_version: text = ""`
  - `validator_id: text = ""`
  - `const_repr_kind: text = ""`
- `CheckedSuffixLookupResult`: `Resolved(entry)` | `Unbound(suffix, input_kind)` | `Ambiguous(suffix, owners)`.
- `resolve_checked_visible(suffix, input_kind, from_module)` scans all visible entries without stopping at the first match so competing owners trigger an ambiguity diagnostic naming both owners.
- `checked_literal_cache_key_v1(...) -> text` produces a deterministic SHA-256 key over binding identity, type identity, validator fingerprint, grammar/cache version, decoded bytes, and target triple/ABI.

---

## 3. Typed Attribute Tag Schema (`src/compiler/00.common/_Attributes/`)

- `AttrTagDomainKind`: `Closed` | `ExtensiblePassThrough` | `FreeText` | `Expr`.
- `extract_tag_arg(expr: Expr) -> AttrTagArgExtraction` extracts `(spelling, was_quoted, is_valid_form)`:
  - `ExprKind.Ident(name)` -> valid bare tag (`was_quoted: false`)
  - `ExprKind.StringLit(value, None)` -> legacy quoted tag (`was_quoted: true`), fed through the same domain validator
  - any other expression -> rejected in tag position.
- Closed domains:
  - `repr`: `C`, `packed`, `transparent`
  - `export` (arg 0): `C` (`name:` named arg remains `FreeText`)
  - `target`: target/CPU features (`x86_64`, `aarch64`, `riscv64`, `riscv32`, `wasm32`, `linux`, `macos`, `windows`, `freebsd`, `sse2`, `sse4_2`, `avx`, `avx2`, `avx512`, `fma`, `neon`, `sve`, `rvv`, `simd128`) with separate unknown-tag (`E_UNKNOWN_TAG` + edit-distance <= 2 hint) and unsupported-target (`E_UNSUPPORTED_TARGET_FEATURE`) diagnostics
  - `must`/`prefer`/`error_not`/`warn_not`: `simd`, `avx2`, `avx512`, `neon`, `gpu`, `cuda`, `vulkan`, `metal`, `cpu`, `scalar`
  - `task.policy`: `fair`, `background`, `rt_fifo`, `rt_rr`, `deadline`
  - `task.latency_hint`: `low`, `normal`, `high`, `batch`, `realtime`
- Extensible pass-through domain (`plugin_meta`, `metadata`):
  - Dev/Debug emits `W_UNKNOWN_TAG` and preserves spelling; Release/Reliable denies unless an explicit `(domain, member)` allowance is configured.

---

## 4. Lint & EasyFix (`SPL-TAG-001` / `quoted_attribute_tag`)

- Registered in `config/policy/diagnostic_policy.sdn`, `config_and_model.spl`, `static_rules.spl`, and `entry_and_fixes.spl`.
- Emits `SPL-TAG-001` with `FixConfidence.Safe` replacement for known closed-domain quoted tags:
  - `@repr("C")` -> `@repr(C)`
  - `@repr("packed")` -> `@repr(packed)`
  - `@repr("transparent")` -> `@repr(transparent)`
  - `@export("C")` -> `@export(C)`
  - `@export("C", name: "...")` -> `@export(C, name: "...")`
  - `@target("avx512")` -> `@target(avx512)`
  - `@must("simd")` / `@prefer("...")` / `@error_not("...")` / `@warn_not("...")` -> bare tag
- Leaves free-text attributes (`@deprecated("...")`, `@section("...")`, `@unsafe(reason: "...")`, `name: "..."`), comments, and strings untouched.
- Never generates autofix for invalid/unknown tags (`@repr("Bogus")`), emitting `E_UNKNOWN_TAG` instead.
