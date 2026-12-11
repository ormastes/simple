# Observer V1 Compatibility & Strict_v1 Sanitizer/SKLEE Profile Decoding

- **Source Spec:** [sanitizer_profile_strict_spec.spl](../../../../test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl)
- **Source Hash (SHA-256):** `a2e17b75931cc745e81e787e00cc3c7f0a77c37d78cae0df1be673bb2300bc73`
- **Status:** Active

## Purpose & Audience

Documents V1 `TraceEventV1` / `trace:` backward compatibility and strict `simple.sanitizer/profile-v1` + `simple.sklee/profile-v1` decoding for Spy CLI operators, CI maintainers, and broker developers.

## Scope & Preconditions

- Modules covered: `observer_event_codec_v1.spl`, `observer_config_v1.spl`, `sanitizer_profile_v1.spl`, `spy_session_contract_v1.spl`.
- Preconditions: cold-path strict SDN parser with zero dynamic plugin or solver loading during configuration decode.

## Primary Workflow

1. Decode archived 96-byte V1 trace records and legacy `trace:` SDN documents identically via `root.keys().len()`.
2. Parse `simple.sanitizer/profile-v1` and `simple.sklee/profile-v1` strictly, rejecting major version skew, mixed `trace:` keys, duplicate extensions, or overflowed budgets before touching any backend.
3. Run offline SKLEE analysis via `sklee_analyze_pool_fixture_v1`, ensuring `runtime_epoch` stays `null`.

## Scenarios

- Step 1: Encode and decode a 96-byte V1 edge record and parse a legacy `trace:` `off` document.
- Step 2: Reject invalid `schema_version: 2`, mixed `events:` inside `sanitizer:`, combined `sanitizer:` + `sklee:` payloads, and negative `shadow_bytes_limit`, while accepting the canonical pilot profile.
- Step 3: Execute offline SKLEE symbolic analysis on the pool fixture confirming witness emission and `runtime_epoch: null`.

## Verification & Expected Outcomes

Valid V1 wire frames measure exactly 96 bytes and parse without error; invalid extension requests return typed diagnostics before any provider initialization; SKLEE symbolic outputs never fabricate runtime epochs.

## Evidence & Provenance

```text
trace_event_wire_bytes=96; legacy_trace_cfg_ok=true
rejections: schema_major=true, mixed_trace=true, dup_ext=true, budget_overflow=true
sklee_witness=wit-an-01-01; runtime_epoch_present=false
```

## Requirements Traceability

- `REQ-SPY-001` · `REQ-SPY-013` · `REQ-SPY-014`

## Unsupported Modes & Limitations

- Unknown schema majors (`schema_version != 1`) are intentionally fail-closed rather than coerced to best-effort defaults.

## Troubleshooting & Recovery

- Check `ProfileDiagnosticV1.code` and `field_path` in CLI errors (`PROFILE-E-SCHEMA-MAJOR`, `PROFILE-E-MIXED-EXTENSION`, `PROFILE-E-BUDGET-OVERFLOW`) and separate `trace:`, `sanitizer:`, and `sklee:` payloads into distinct documents.

## Generation History

- Generated and verified against SHA-256 `a2e17b75931cc745e81e787e00cc3c7f0a77c37d78cae0df1be673bb2300bc73` on 2026-12-11.
