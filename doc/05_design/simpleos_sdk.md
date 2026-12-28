# SimpleOS Target-SDK Package Design

## Scope

The SimpleOS target-SDK packages the verified cross-compilation sysroot (and
optional guest compiler binary and OS image metadata) as an experimental,
non-blocking SDK artifact distinct from host Developer SDKs:

- **Product ID:** `simple-sdk`
- **Profile:** `target-sdk` (distinct from host `profile: sdk`)
- **ABI:** `elf`
- **Tier:** `experimental` (non-blocking in CI and release promotion)
- **Platforms & triples:**
  - `simpleos-x86_64` -> `x86_64-unknown-simpleos` (`e_machine = 0x3e`)
  - `simpleos-aarch64` -> `aarch64-unknown-simpleos` (`e_machine = 0xb7`)
  - `simpleos-riscv64` -> `riscv64-unknown-simpleos` (`e_machine = 0xf3`)

## Artifacts

Each assembled target outputs three files:

- `simple-sdk-<ver>-simpleos-<arch>[-debug].spk` (tar.gz archive)
- `simple-sdk-<ver>-simpleos-<arch>[-debug].spk.sha256` (`<sha256>  <filename>`)
- `simple-sdk-<ver>-simpleos-<arch>[-debug].inventory.sdn` (sidecar copy of `SDK_INVENTORY.sdn`)

## Archive Layout

All entries live under a single top-level directory
`simple-sdk-<ver>-simpleos-<arch>/` with no symlinks, hardlinks, absolute paths,
or `..` traversal:

```text
simple-sdk-<ver>-simpleos-<arch>/
├── SDK_INVENTORY.sdn
├── PHASE
├── BUILD_VARIANT
├── RUNTIME_ABI
├── LICENSE
├── THIRD_PARTY_NOTICES.md
├── sysroot-receipt.sdn
├── sysroot/
│   ├── include/
│   ├── lib/
│   │   ├── crt0.o
│   │   ├── libsimpleos_c.a
│   │   └── libsimple_runtime.a | libsimpleos_all.a
│   └── share/simpleos/
│       ├── simpleos.ld
│       ├── target-triple.txt
│       ├── sysroot-receipt.sdn
│       ├── sysroot-inputs.sdn
│       ├── sysroot-artifacts.sdn
│       ├── sysroot-members.sdn
│       └── sysroot-build-flags.txt
├── bin/simple                # optional guest Simple binary
└── os/                       # optional kernel/image metadata
```

Top-level `sysroot-receipt.sdn` is an exact byte copy of
`sysroot/share/simpleos/sysroot-receipt.sdn`. Qualification verifies byte
equality so neither copy can diverge.

## `SDK_INVENTORY.sdn`

```sdn
schema: simple-sdk-inventory/1
product_id: simple-sdk
profile: target-sdk
version: <ver>
platform: simpleos-<arch>
triple: <arch>-unknown-simpleos
abi: elf
tier: experimental
variant: <release|debug>
phase: <phase>
runtime_abi: simpleos-elf-<arch>-v1
stdlib_id: simpleos-sysroot-<ver>
source_revision: <40-hex>
producer_digest: <64-hex>
sysroot_receipt_sha256: <64-hex>
has_guest_simple: <true|false>
has_os_metadata: <true|false>
```

## Provenance Verification

Both assembly (`scripts/release/assemble-simpleos-sdk-spk.shs`) and
qualification (`scripts/release/qualify-simpleos-sdk.shs`) source
`scripts/check/lib/simpleos-sysroot-receipt.shs` and call:

```sh
simpleos_sdk_verify "$SOURCE_ROOT" "$SYSROOT_DIR" "$ARCH"
```

This enforces the 19-key `simpleos-sysroot-receipt-v1` schema, allowed recipe
path per architecture, recipe and receipt-owner digests, `sysroot-inputs.sdn`,
`sysroot-artifacts.sdn`, `sysroot-members.sdn`, `sysroot-build-flags.txt`,
`target-triple.txt`, required runtime archive (`libsimple_runtime.a` on
`x86_64`, `libsimpleos_all.a` on `aarch64`/`riscv64`), and ELF64 little-endian
`crt0.o` target architecture.

## Clean-Install Qualification

`scripts/release/qualify-simpleos-sdk.shs`:

1. Verifies `.spk.sha256` format, filename, and archive SHA-256.
2. Checks tar safety (single top-level dir, no symlinks, hardlinks, absolute
   paths, or `..` segments) and extracts to a clean temporary directory.
3. Validates required files and verifies top-level `sysroot-receipt.sdn` equals
   `sysroot/share/simpleos/sysroot-receipt.sdn`.
4. Validates `SDK_INVENTORY.sdn` (`profile: target-sdk`, matching `platform`,
   `triple`, `abi: elf`, `tier: experimental`, `source_revision`, and
   `sysroot_receipt_sha256`).
5. Runs `simpleos_sdk_verify` against `--source-root`.
6. Verifies ELF64 LE magic and `e_machine` (`0x3e`, `0xb7`, `0xf3`) for
   `sysroot/lib/crt0.o` and guest `bin/simple` when present.
7. Runs a freestanding cross-compile/link smoke when `clang` and `ld.lld`
   support the target triple; otherwise records `cross_link: skipped` visibly.
8. Supports optional `--qemu-smoke` when OS image metadata is present under `os/`
   (records `qemu_smoke: skipped` when QEMU or a smoke command is absent).
9. Writes `qualification_summary.sdn` with `state: qualified`.

## Manifest & CI Integration

- `config/release/downloads_contract_v1.sdn` declares `target-sdk` under
  `profiles` and registers `simpleos-{x86_64,aarch64,riscv64}` as `elf`,
  `experimental` in `platform_abi_matrix`.
- `scripts/release/write-downloads-manifest.shs` and
  `scripts/release/validate-downloads-manifest.shs` accept `profile: target-sdk`
  strictly for `simpleos-*` with `abi: elf` and `tier: experimental`, leaving
  host `profile: sdk` 10-capability and 6-gate receipt enforcement unchanged.
- `.github/workflows/sdk-release.yml` runs both SimpleOS SDK `--selftest`
  suites in `select` and processes `simpleos-*` with `continue-on-error: true`
  so missing or pending SimpleOS RCs never block stable host SDK promotion.
