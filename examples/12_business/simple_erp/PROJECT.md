# Simple ERP (`examples/12_business/simple_erp/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple-erp (`main` at `6f3c1915cf5697823d01245a35ac19ddc8c4ff21`, PR `#1`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (83 files; 13 business lanes + 28 SSpec specs)
- **Catalog entry:** `simple-erp` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifest in destination:** `package.sdn` (`id: simple-erp`, `name: simple-erp`, `version: 0.1.0`)
- **CI freeze gate:** `phase1_frozen` (`simple-erp`) in `config/check/frozen_migrated_sources.sdn`
- **Standalone SDK proof (`rc-1.0.0-rc.74` `linux-aarch64`):** `compile src/dimensions/approval.spl --format=smf` PASS (`exit 0`, `sha256: dc748c18236590ee3db680af402152516f721a69d067682776c875f29b3b31d9`); deliberate fail (`exit 1`).
- **Phase 2 prerequisites:** Relocate/update parent enterprise specs and `scripts/check/directory_fanout_baseline.txt` references after one RC cycle.
