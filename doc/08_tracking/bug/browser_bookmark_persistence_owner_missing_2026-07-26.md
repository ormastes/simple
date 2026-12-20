# Browser bookmark persistence owner is missing
## Closed 2026-09-16 — Implementation fixed; runtime evidence blocked by separate compiler/link failure

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

## Status

Implementation fixed; executable cross-process evidence remains blocked by the
recorded production target compiler/link failure.

## Evidence

`BrowserSession.favorite_links` supports add, update, remove, list, and open,
but it is initialized empty for every new session. No browser/profile owner
serializes it, and no settings facade is connected above BrowserSession.

BrowserSession exposes a typed `BrowserBookmarkSnapshot` load/snapshot
boundary. `BrowserProfileStore` persists at most 256 ordered entries in a
versioned SQLite profile outside BrowserSession, and the hosted registry loads
it only for browser app IDs. Browser-window close saves before destruction;
save failure keeps the window open.

## Ownership constraint

BrowserSession and hostile renderer code must not read or write profile files.
Persistence belongs to a browser-profile broker outside the renderer sandbox.
The hosted web-content registry is currently the only production session owner;
the similarly named UI browser app is a `.ui.sdn` renderer, not browser chrome.

## Implemented fix

`src/os/hosted/browser_profile_store.spl` uses the existing parameterized SQL
facade and transactions. Invalid schemes, oversized rows, duplicate URLs, and
oversized stores fail closed. BrowserSession revalidates every restored URL.

## Required evidence

`browser_profile_store_spec.spl` writes a file-backed profile, closes/reopens
it, restores the bookmark through the hosted registry, removes it, closes the
browser window, and proves a second reopen remains empty. A real target-process
restart is still required before claiming runtime PASS.


## Triage 2026-12-12 (macOS aarch64 host)

- **attempted**: `bin/simple test` (deployed `aarch64-apple-darwin-macho` full CLI) on `test/02_integration/os/hosted/browser_profile_store_spec.spl`: killed at the 400 s bound (exit 124), no example verdict.
- **status unchanged**: implementation present on origin/main (`src/os/hosted/browser_profile_store.spl`); runtime evidence still blocked (spec does not complete in bounded time on this host).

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
