# Fresh P4b (`0cab0412...`) TODO Verification & Closure Evidence — Batch T7 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler under test (`P4b`):** `/home/yoon/dev/wt-rel100-bootstrap/build/phased-selfhost-p4-final/p4-from-p3b/bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes, built in canonical `--compile-mode=file` from `903f4d0145`)

## Closed P1 TODO (1)

### TODO `#913` (P1, `lib`) — `sffi_receipt_binding_linux_e2e`: Signed Provider `.so` Native Stage-4 Verification
- `test/01_unit/lib/ffi/sffi_receipt_handle_binding_spec.spl` executed via fresh `P4b run`: **7/7 PASS** (`rc=0`, `RSS=982,796 KiB`, `41.19s`).
- `test/03_system/acceptance/sffi_receipt_handle_binding_spec.spl` executed via fresh `P4b run`: **2/2 PASS** (`rc=0`, `RSS=983,488 KiB`, `41.87s`).
- `test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl` compiled and executed natively via fresh Stage-4 `P4b` (`--target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --threads 1`):
  - `PASS 1/3 unsigned rejected` (`SignatureVerifiedExactArtifactDynLib.load_expected_signed_linux` rejects unsigned receipt before opening any handle)
  - `PASS 2/3 lifetime binding` (`dynlib_lifetime_register_v1` + `dynlib_lifetime_bind_admission_v1` + `dynlib_lifetime_admission_matches_v1`)
  - `PASS 3/3 signed memfd provider + rt_probe_add=342 + E-SFFI-021 + E-SFFI-004` (compiled real `libsffi_913_native_probe.so`, verified `E-SFFI-004` wrong-digest refusal, Ed25519-signed evidence, loaded via sealed memfd `load_signed_linux`, called `rt_probe_add(300, 42) == 342`, retired handle and verified `E-SFFI-021` rejection, verified mismatched deployment `E-SFFI-004` rejection)
  - `TODO913_NATIVE_SFFI_BINDING_PASS 3/3` (`build_rc=0`, `run_rc=0`).
