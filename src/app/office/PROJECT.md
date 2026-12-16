# Simple Office (`src/app/office/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-ide (`main` at `251a6fc17ef83616a23db2617ae95b09c1250937`, PR `#1`, mapped to `src/office/`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (131 files)
- **Catalog entry:** `simple-ide` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifests in destination:** `package.sdn` + `packages/simple-office/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-office`) in `config/check/frozen_migrated_sources.sdn`
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):** `compile src/office/counter.spl --format=smf` PASS (`exit 0`, `sha256: 9a9b20f3711b342e2983f181e62406cd8a98e2a3c8eb04f089ada73b0f2d59e7`).
- **Phase 2 prerequisites:** Decouple inbound callers (`src/app/cli/full_tools_dispatch.spl`, `src/app/ide/*`, `src/app/office_cli/main.spl`, `src/lib/editor/extensions/builtin/{sheets,slides}_ext.spl`, `src/os/apps/office_calc/main.spl`) and update `stage2-build-input-app-dirs.txt`.
