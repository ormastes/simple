# Simple DevHub (`src/app/devhub/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-caret-suite (`main` at `7ede189701aeff7482726d25ad558dedd13d9767`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `8e3dd3504bc1cf4c263bd4ae5073d56bcc874e1e` (83 files)
- **Catalog entry:** `simple-caret-suite` in `ormastes/simply` (`PR #14`, `65b4321e2d6793585a11067f18daad9e0c0fc230`)
- **Package manifest in destination:** `package.sdn` + `packages/simple-devhub/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-caret-devhub`) in `config/check/frozen_migrated_sources.sdn`; `plan12` P5-S1 maintenance fixes must carry `Allow-Frozen-Legacy-Update: simple-caret-devhub` and forward-port to `ormastes/simple-caret-suite`.
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):**
  - `src/app/devhub/atlassian_site.spl` -> `compile --format=smf` PASS (`exit 0`, `sha256: 03e33f42373c55318c33146c419842311b4bbc68775d63070d177a7f8b75e460`)
- **Phase 2 prerequisites:**
  - Inbound SDK callers: `src/app/pkg/registry_install_cli.spl` + `src/app/release/{product_inventory,version_authority,windows_package_artifacts}.spl` (`version_manifest.spl`), `src/app/mail_credentials/main.spl` (`email_config_sdn.spl`), `src/app/cli/full_tools_dispatch.spl` (`handle_itf`).
  - Outbound compiler imports: 9 files importing `compiler.driver.scv.*` (`db_checkpoint`, `lifecycle.*`, `distributed_identity*`, `db_reducer`, `db_patch`, `db_identity_resolve`).
