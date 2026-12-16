# Simple Browser (`src/app/browser/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-browser (`main` at `10438938c024a7fb29e8e825e5398376ef708a52`, PR `#1`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (38 files)
- **Catalog entry:** `simple-browser` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifest in destination:** `package.sdn` (`id: simple-browser`, `name: simple-browser`)
- **CI freeze gate:** `phase1_frozen` (`simple-browser`) in `config/check/frozen_migrated_sources.sdn`
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):** `compile src/app/browser/browser_types.spl --format=smf` PASS (`exit 0`, `sha256: 7abf723d679af9b091503034213e5158440e3abfdc21b8460816d081de641af2`); deliberate fail (`exit 1`).
- **Phase 2 prerequisites:** 20 external files importing `app.browser.*` (`browser_qual/*`, `cli/browser.spl`, `liquid_showcase/*`, `llm_caret/workbench/browser_pane_binding.spl`, `test/capture_receipt_driver.spl`, `ui.render/core.spl`, `wm_showcase_host/browser_adapter.spl`), `stage2-build-input-app-dirs.txt`, and `examples/11_advanced/browser` gitlink pin update.
