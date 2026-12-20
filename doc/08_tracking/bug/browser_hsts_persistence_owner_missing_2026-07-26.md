# Browser HSTS persistence owner is missing
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status

Implementation fixed; executable cross-process evidence remains blocked by the
recorded production target compiler/link failure.

## Evidence

BrowserSession enforces bounded in-session `max-age` and `includeSubDomains`
policies. `BrowserProfileStore` now persists validated wall-clock receipt and
expiry state in the hosted browser profile, and the production registry
converts it back to the session monotonic clock only for browser app windows.
No maintained preload list is claimed.

## Implemented fix

The versioned SQLite owner retains at most 1024 unique hosts and rejects IPs,
public suffixes, corrupt booleans, expired policies, and lifetimes above ten
years. Browser-window close persists before destruction.

Do not serialize the session-monotonic expiry directly. The profile broker must
own wall-clock receipt/expiry and convert only validated remaining lifetime at
the BrowserSession boundary.

## Required evidence

The file-backed integration scenario proves reopen persistence, subdomain
upgrade, corrupt-row rejection, expiry/removal, and durable removal. Existing
BrowserSession security evidence proves HTTPS-only acquisition. A real
target-process restart remains required before claiming runtime PASS.


## Triage 2026-12-12 (macOS aarch64 host)

- **attempted**: `bin/simple test` (deployed `aarch64-apple-darwin-macho` full CLI) on `test/02_integration/os/hosted/browser_profile_store_spec.spl`: killed at the 400 s bound (exit 124), no example verdict.
- **status unchanged**: implementation present; runtime evidence blocked (spec timeout + required real target-process restart).

## Retriage 2026-12-12 (second pass, macOS aarch64, deployed full CLI)

- **re-run**: `bin/simple test test/02_integration/os/hosted/browser_profile_store_spec.spl`
  on a warm SCV inventory: runner verdict `timeout=1 reason=aggregate-lane-timeout
  budget_ms=900682` (772 s user CPU, 16 min wall).
- **why**: the spec drives `HostedWebContentRegistry` + `BrowserSession`, whose
  import closure is the whole browser engine (~714 modules; interpreter HIR
  lowering measured ~3 s/module on this host), so compile alone exceeds the
  900 s per-file budget. Unlike the cookie parser (split off into the leaf
  `browser_cookie_types.spl` in the same change), this spec needs the full
  session/registry by design, so a leaf split does not apply.
- **status**: still BLOCKED — needs either a cached/compiled HIR lane for the
  browser engine (hir-cache reports `disabled reason=no-compiler-scope`) or a
  host with faster lowering, plus the real target-process restart already
  required above. Implementation unchanged.
