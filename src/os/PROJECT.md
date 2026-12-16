# SimpleOS (`src/os/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-os (`main` at `6058f1ef9e01d8d7655c14099f15d067ac6d551b`, PR `#1`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (2,656 files; plus `examples/09_embedded/simple_os/` 324 files)
- **Catalog entry:** `simple-os` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifest in destination:** `package.sdn` (`id: simple-os`, `name: simple-os`)
- **CI freeze gate:** `phase1_frozen` (`simple-os`) in `config/check/frozen_migrated_sources.sdn`; `plan12` P5-S5 release-1.0.0 QEMU/WM fixes touching `src/os/` must carry `Allow-Frozen-Legacy-Update: simple-os` and forward-port to `ormastes/simple-os`.
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):** `compile apps/archive_manager/archive_model.spl --format=smf` PASS (`exit 0`, `sha256: cfad49fafce06d795bdbfe8e0ab1acb26aa30bd91dfd72768d0bb36d3efb4056`).
- **Phase 2 prerequisites:** Decouple 131 external files importing `os.*` across `test/`, `wm_compare_host`, `lib/`, `compiler_rust/`, `llm_caret`, `compiler/70.backend`, and qualify independent QEMU image build + Simple guest workload + target-kit consumer verification before legacy deletion.
