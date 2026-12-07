# Complete Executable and Self-Installing SPK Acceptance Manual

*Source spec:* [spk_executable_and_self_installer_spec.spl](../../../../../../test/03_system/app/pkg/feature/spk_executable_and_self_installer_spec.spl)
*Generated manual status:* Complete (`0 stubs`)

## Overview

This manual documents end-to-end verification of native SPK1 standalone applications (`spk-executable/1`), stubless SIMD library bundles (`spk-library/1`), WP6 offline self-installers (`spk-installer/1`), versioned v2 trust enforcement (`SHA-512` + `ML-DSA-87` / dual `Ed25519+ML-DSA-87`), and cross-platform + SimpleOS support (`x86_64/aarch64/riscv64/riscv32-unknown-simpleos`).

## Scenarios

### Scenario 1: Signed Trailer Relocation & Zero-Receipt Executable Launch
1. Build an `spk-executable/1` image with compressed resources and append a 256-byte simulated OS signature block after the 80-byte `SPK1` trailer.
2. Call `inspect_spk_bytes` and confirm bounded tail-scan locates the `SPK1` trailer with `trailing_signature_bytes == 256`.
3. Call `read_spk_resource_bytes` for `assets/banner.txt` and verify lazy single-resource decompression matches the exact byte length and CRC-32 without touching any install store.

### Scenario 2: Native Library Bundle & SIMD Variant Selection
1. Build an `spk-library/1` stubless bundle embedding both `scalar` and `aarch64_neon` runtime libraries.
2. Query `spk_select_embedded_runtime` for `aarch64-unknown-linux-gnu` (`Aarch64Sve`) and confirm `rt/neon.so` wins.
3. Query `Scalar` baseline and confirm `rt/scalar.so` succeeds; query foreign `x86_64-unknown-linux-gnu` and verify fail-closed refusal.

### Scenario 3: Malformed Containers, Tampered Artifacts & Policy Downgrade Refusal
1. Pass truncated files and excessive-expansion RLE streams (`100` bytes under `50`-byte limit) and confirm bounded errors before allocation.
2. Forge an archive + matching digest without the pinned `ML-DSA-87` signing key and verify `verify_spk_release_v2_from_digest` rejects the tampered image.

### Scenario 4: Whole-Platform & SimpleOS Integration
1. Verify Windows target suffix formatting (`simple_setup.exe`) via `spk_parse_platform_target`.
2. Authenticate a SimpleOS (`aarch64-unknown-simpleos`) SPK1 package with `ML-DSA-87` and confirm `simpleos_plan_spk_install` targets `/usr/bin/simple`.
