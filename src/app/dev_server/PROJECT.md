# Simple Dev Server (`src/app/dev_server/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e` (13 files)
- **Catalog entry:** `simple-caret-suite` in `ormastes/simply` (`PR #14`, `65b4321e2d6793585a11067f18daad9e0c0fc230`)
- **Package manifest in destination:** `package.sdn` + `packages/simple-dev-server/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-caret-dev-server`) in `config/check/frozen_migrated_sources.sdn`
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):**
  - `src/app/dev_server/types_v1.spl` -> `compile --format=smf` PASS (`exit 0`, `sha256: 004fcb0ebbd58ef47d606a44ac0743b4b8945e806c057fd35273d52f3c0d5b75`)
- **Phase 2 notes:** 0 inbound callers in `ormastes/simple` outside the suite; 0 outbound `compiler.*` imports. Moves as part of the `simple-caret-suite` Phase 2 deletion PR alongside `devhub` and `scv`.
