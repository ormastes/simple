# SCV snapshot recovery deletes live foreign staging directories

- **ID:** `scv_snapshot_recover_deletes_live_foreign_staging_2026_11_09`
- **Severity:** P2
- **Status:** CLOSED — verified 2026-12-17 on `linux_aarch64` (`CODE_SHA=deb787b9810775262247e0bf56462cd9766c2be5`).
- **Owner:** `src/compiler/80.driver/scv/compile_snapshot_retention_v1.spl` (`scv_compile_snapshot_recover_v1`)

## Summary

`scv_compile_snapshot_recover_v1` previously probed foreign `.tmp.<pid>` staging owners using `process_is_running`, which only checked the local process's `SPAWNED_CHILDREN` registry and could report live concurrent builders as dead. `compile_snapshot_retention_v1.spl` now checks arbitrary-PID liveness via `process_exists(owner_pid)` (`rt_process_exists`).

## Verification Update (2026-12-17, carbon-p2w5, CODE_SHA=deb787b9810775262247e0bf56462cd9766c2be5)

- Reproducer/integration spec (Linux-gated `# @tag:linux`, `host_os() == "linux"`): `test/02_integration/compiler/cache/scv_snapshot_recover_live_foreign_spec.spl` — `2/2` PASS (`RC=0`), confirming `scv_compile_snapshot_recover_v1` reaps dead `.tmp.<dead_pid>` while preserving live self `.tmp.<pid>` and live foreign `.tmp.1`, and `not process_exists(dead_pid)`.
- Prevention/unit spec: `test/01_unit/lib/scv/compile_snapshot_retention_spec.spl` — `9/9` PASS (`RC=0`).
- Stage-2 `9320c88e` ARM64 native ELF builds & execution (`test/02_integration/compiler/cache/scv_snapshot_recover_native_probe_main.spl` with `--runtime-bundle core-c-bootstrap`):
  - `--backend llvm`: ARM64 PIE ELF (`scv_probe_llvm`), executed `scv-recover-native-probe-pass` (`SCV_LLVM_RC=0`).
  - `--backend cranelift`: ARM64 PIE ELF (`scv_probe_cl`), executed `scv-recover-native-probe-pass` (`SCV_CL_RC=0`).
