# Simple IDE (`src/app/ide/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-ide (`main` at `251a6fc17ef83616a23db2617ae95b09c1250937`, PR `#1`, mapped to `src/ide/`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (22 files)
- **Catalog entry:** `simple-ide` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifests in destination:** `package.sdn` + `packages/simple-ide/package.sdn`
- **CI freeze gate:** `phase1_frozen` (`simple-ide`) in `config/check/frozen_migrated_sources.sdn`
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):** `compile src/ide/capabilities.spl --format=smf` PASS (`exit 0`, `sha256: e751d81a3c99c58e5e97f52d5858470fcb485d85c7c8ffe5dcdbff715388bf1b`).
- **Phase 2 prerequisites:** Switch `src/app/cli/full_tools_dispatch.spl` / `optional_tool_dispatch_v1.spl` (`ide` -> `simple-ide`) and update `stage2-build-input-app-dirs.txt`.
