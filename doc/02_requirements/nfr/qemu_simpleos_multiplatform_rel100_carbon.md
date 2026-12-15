# Non-Functional Requirements — QEMU, SimpleOS, RV64/RV32, BSD & Multi-Platform Resolution (`release/1.0.0`)

**Date:** 2026-12-15 (KST)

| NFR ID | Metric / Constraint | Target / Enforcement Contract | Honesty & Gate Verification |
|---|---|---|---|
| **NFR-QMP-001** | Provenance & Engine Separation | Every receipt records `host_os`, `host_arch`, `target_os`, `target_arch`, `accel` (`tcg` vs `kvm` vs `native`), `stage`, `compiler_sha256`, and `exit_code`. Never credit `bin/local/simple` (`P1-seed-interpreter`) as Stage-3/4 or guest execution. | Verified in `qemu_multiplatform_thor_receipts_spec.spl` and `*_acceptance_receipts`. |
| **NFR-QMP-002** | Isolated Per-Run Firmware State | Every QEMU run uses a disposable copy of `OVMF_VARS_4M.fd` / `AAVMF_VARS.fd` and isolated temporary FAT/disk directories; zero shared writable disk state across runs. | Enforced by `check-baremetal-efi-boot.shs` and check wrappers. |
| **NFR-QMP-003** | Build Timeout Hygiene | `fw_rv32/build.shs` (`<= 120s`) and `fw_rv64/build.shs` (`<= 300s`) must emit linked ELFs under pure-Simple `bin/simple --backend llvm` without timing out. | Measured directly via Wave `QMP-W2` build receipts. |
| **NFR-QMP-004** | Tracking v2 & Seal Integrity | Frozen base column counts (`bugs=10`, `todos=11`), valid `18`-family `component_id` and `16`-value `work_kind`, required `scope_selectors`, zero dangling `close_evidence`, `check-open-bug-todos.shs` PASS, and valid single `.csm` `xxh3` seals post-rebase. | Verified by all 8 scripts in `scripts/check/`. |
| **NFR-QMP-005** | OS & Compiler Structural Safety | `0` `*_v2.spl` in `src/os/`; `0` `*_spec.spl` in `doc/06_spec/`; `check-fix-has-two-specs.shs` PASS on every `fix(` commit; `direct-env-runtime-guard.shs` PASS; `build-carbon-libs.shs --check-versions` PASS; protected `simpleos-native-build.shs` untouched. | Run before every PR push (`QMP-W0`..`QMP-W4`). |
| **NFR-QMP-006** | Termination & Zero-Loop Budget | Execute each green check at most once per wave; cap verify/fix retries at 6 per defect; do not launch unscheduled full multi-stage bootstraps. | Audited in wave PR logs & final checkpoint report. |
