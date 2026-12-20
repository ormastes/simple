# SimpleOS Embedded Examples (`examples/09_embedded/simple_os/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-os (`main` at `6058f1ef9e01d8d7655c14099f15d067ac6d551b`, PR `#1`, mapped to `examples/simple_os/`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (324 files)
- **Catalog entry:** `simple-os` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **CI freeze gate:** `phase1_frozen` (`simple-os-examples`) in `config/check/frozen_migrated_sources.sdn`; approved `release/1.0.0` maintenance commits must carry `Allow-Frozen-Legacy-Update: simple-os-examples`.
- **Phase 2 prerequisites:** Retires alongside `src/os/` once cross-repo QEMU boot and target-kit consumer proofs pass.
