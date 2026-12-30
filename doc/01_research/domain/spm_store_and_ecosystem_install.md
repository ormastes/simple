# Domain Research — SPM Store and Ecosystem Install

- **Feature:** `spm_store_and_ecosystem_install`
- **Date:** 2026-12-27

## Reference Standards & Prior Art
- **Content-addressed / generation-based package stores (Nix / OSTree / Cargo-style receipts):** immutable generations with atomic pointer swap, journaled recovery, and GC preserving active + rollback + leased generations.
- **Portable service definitions:**
  - Linux systemd user units (`Type=exec`, `TimeoutStopSec`, `Restart=on-failure`, `WantedBy=default.target`)
  - macOS launchd property lists (`Label`, `ProgramArguments`, `WorkingDirectory`, `RunAtLoad`)
  - FreeBSD `rc.d` (`PROVIDE`/`REQUIRE`/`rc.subr`/`rcvar`)
  - SimpleOS declarative service manifests (`simpleos-service-manifest/1`)
- **HTTP Semantics & Management API (RFC 9110 / RFC 9457):** ETag + `If-Match` (`412 Precondition Failed`), `Idempotency-Key` conflict detection (`409 Conflict`), RFC 9457 problem details, bounded pagination (`<= 100`), secret redaction, and strict HTML escaping (OWASP XSS prevention).
