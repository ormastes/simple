# Checked Text Literals Policy Specification

**Executable SSpec:** [checked_text_literals_spec.spl](../../../../test/03_system/language/policy/checked_text_literals_spec.spl)
**Plan & Requirements:** [checked_text_literals_and_tags.md](../../../03_plan/language/checked_text_literals_and_tags.md) · [feature requirements](../../../02_requirements/feature/checked_text_literals_and_tags.md)
**Requirements Covered:** `REQ-CTL-001`, `REQ-CTL-002`, `REQ-CTL-003`, `REQ-CTL-004`, `REQ-CTL-005`, `REQ-CTL-006`, `REQ-CTL-010`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

## Overview

Verifies end-to-end checked text literal syntax (`"..."_ip`, `"..."_ipv4`, `"..."_ipv6`, `"..."_file`), pre-DCE validation, lexical/scope guarantees, pure dynamic `IpAddr.parse` parity, multibyte UTF-8 span accuracy, and target-aware cache key determinism.

## Scenarios

### Scenario 1 — Pilot IPv4, IPv6, and File Literals With Dynamic Parser Parity

- **Step:** Validate `_ip`, `_ipv4`, `_ipv6`, and `_file` against equivalent hand-written values (`REQ-CTL-004`, `REQ-CTL-005`, `REQ-CTL-006`).
- Verifies `"127.0.0.1"_ip` yields `IpAddrV4` octets `[127, 0, 0, 1]` matching `IpAddr.parse("127.0.0.1")` and `IpAddr.V4(Ipv4Addr(octets: [127u8, 0u8, 0u8, 1u8]))`.
- Verifies `"::1"_ipv6` yields 16 network-order bytes matching `IpAddr.parse("2001:db8::1")` compression rules, `"nonexistent/../assets/icon.png"_file` succeeds lexically without disk I/O, and the pure-Simple parser (`parse_module`) accepts all four pilot forms plus raw `_file` text.

### Scenario 2 — Compile-Time and Dynamic Parse Rejection Parity

- **Step:** Reject out-of-range octets, leading zeros, ports, whitespace, and empty paths (`REQ-CTL-004`, `REQ-CTL-005`).
- Verifies `"999.0.0.1"` produces identical `E_INVALID_LITERAL_FORMAT`, component index, and byte range `0..3` in both `validate_checked_text_literal("ip_v4_v6", ...)` and `IpAddr.parse(...)`.
- Rejects leading zeros (`"01.0.0.1"`), ports (`"127.0.0.1:80"`), whitespace (`" 127.0.0.1"`), and empty file literals (`""`).

### Scenario 3 — Adjacency, Interpolation, Multibyte Spans, and Ambiguity

- **Step:** Verify lexical adjacency, no interpolation, multibyte offset fidelity, and suffix ambiguity (`REQ-CTL-001`, `REQ-CTL-002`, `REQ-CTL-003`).
- Rejects whitespace-separated `"127.0.0.1" _ip`, interpolated `"127.0.0.{x}"_ip`, and triple-quoted `"""127.0.0.1"""_ip`.
- Confirms UTF-8 byte offset preservation (`"한글/bad\0name"` reports embedded NUL at `byte_start=10`, `byte_end=11`).
- Confirms competing visible `SuffixRegistry` registrations return `CheckedSuffixLookupResult.Ambiguous` naming both owners without guessing by type-name capitalization.

### Scenario 4 — Pre-DCE Validation Inside Untaken Branches

- **Step:** Reject invalid checked literal inside untaken `if false:` branch pre-DCE (`REQ-CTL-004`, `REQ-CTL-010`).
- Confirms `"999.0.0.1"_ip` inside `if false:` fails both `parse_module` and `check_attribute_tags_source` with `E_INVALID_LITERAL_FORMAT`.

### Scenario 5 — Deterministic Target-Aware Cache Keys

- **Step:** Verify cache keys invalidate on literal, validator, grammar, or target ABI changes (`REQ-CTL-004`).
- Verifies `checked_literal_cache_key_v1` is stable for identical inputs and invalidates when either literal bytes or target triple/ABI change.
