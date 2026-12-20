# Simple SCV Gateway (`src/app/scv/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e` (79 files; excludes core compiler `src/compiler/80.driver/scv/` 191 files which stays in `ormastes/simple`)
- **Catalog entry:** `simple-caret-suite` in `ormastes/simply` (`PR #14`, `65b4321e2d6793585a11067f18daad9e0c0fc230`)
- **Package manifest in destination:** `package.sdn` + `packages/simple-scv/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-caret-scv`) in `config/check/frozen_migrated_sources.sdn`; `plan12` P5-S2 product fixes touching `src/app/scv/` must carry `Allow-Frozen-Legacy-Update: simple-caret-scv` and forward-port to `ormastes/simple-caret-suite`.
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):**
  - `src/app/scv/gateway_github_publish_contract_v2.spl` -> `compile --format=smf` PASS (`exit 0`, `sha256: 22bba6b23f1ebd1cd7ec8bb3833e623eed6f0720c81f437c7d613030982da8a5`)
- **Phase 2 prerequisites:**
  - Outbound compiler coupling: 65 files / 306 imports into `compiler.driver.scv.*` must either move behind published SDK contracts or keep a thin SDK adapter before Phase 2 deletion.
  - Stage-2 list: `scripts/bootstrap/stage2-build-input-app-dirs.txt` includes `scv` during Phase 1.
