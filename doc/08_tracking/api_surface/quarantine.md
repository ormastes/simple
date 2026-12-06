# API Guard Quarantine — Pre-existing Broken Specs

**Status:** **RESOLVED (0 active quarantined specs as of 2026-12-06)**

These specs were previously broken before perf-umbrella work started, due to
refactor commit `cd46a9463a4` (missing E0410 export declarations in
`std.http_server.*` modules).

## Resolved Specs (Previously Quarantined)

| Spec | Previous Error | Resolution Status (2026-12-06) |
|------|----------------|--------------------------------|
| `test/01_unit/lib/http_server/rate_limit_spec.spl` | `E0410: module 'std.http_server.rate_limit' does not export 'default_rate_limit_config'` | **RESOLVED** — `simple check` exit 0, `simple test` 7/7 passed |
| `test/01_unit/lib/http_server/request_validation_spec.spl` | `E0410: module 'std.http_server.request_validation' does not export 'validate_request_path'` | **RESOLVED** — `simple check` exit 0, `simple test` 12/12 passed |
| `test/01_unit/lib/http_server/security_headers_spec.spl` | `E0410: module 'std.http_server.security_headers' does not export 'default_security_headers_config'` | **RESOLVED** — `simple check` exit 0, `simple test` 7/7 passed |

## Verification

Re-verified on `release/1.0.0` (2026-12-06) with `SIMPLE_LIB=src bin/local/simple check` (all 3 exit 0, zero E0410 errors) and `SIMPLE_LIB=src bin/local/simple test --mode=interpreter` (26/26 passed, 0 failed).

## Guard behaviour

`check-api-arch-guard.shs` tracks public symbol baselines and architecture-doc SHA-256 parity. There are currently **0 active quarantined specs**.
