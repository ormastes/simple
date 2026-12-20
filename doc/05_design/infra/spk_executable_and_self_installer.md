# Detail Design: Complete Executable and Self-Installing SPK

Date: 2026-12-07 · Branch: `release/1.0.0` · Companion proposal:
[Complete executable and self-installing SPK in Simple](../../03_plan/release/1.0.0/complete_executable_and_self_installing_spk_2026-12-07.md)

## 1. Module Architecture & Ownership

| Module | Owns | Key Contracts |
|---|---|---|
| `src/lib/common/spk/format.spl` | SPK1 trailer, bounds/overlap validation, `SpkSimdTier`, `SpkManifestSection`, `SpkUnifiedManifest`, signed-tail trailer locator | `SpkTrailer`, `SpkLimits`, `locate_spk_trailer`, `project_unified_manifest` |
| `src/lib/common/spk/rle.spl` | SPK1 RLE codec with safe `0xFD` literal cap and bounded decode | `spk_rle_compress`, `spk_rle_decompress_bounded` |
| `src/lib/common/spk/reader.spl` | Bounded inspection, lazy single-resource read, SIMD variant selection | `inspect_spk_bytes`, `read_spk_resource_bytes`, `spk_select_embedded_runtime` |
| `src/lib/common/spk/writer.spl` | Deterministic unsigned SPK1 writer (stubless, executable, installer) | `build_spk_bytes`, `SpkBuildOptions` |
| `src/lib/common/spk/platform.spl` | Whole-platform target descriptors (Linux GNU/musl, Windows MSVC/GNU, macOS, FreeBSD, SimpleOS, Wasm) | `spk_parse_platform_target`, `spk_target_executable_name` |
| `src/lib/nogc_sync_mut/spk/file_io.spl` | Hosted filesystem no-follow reads, positional reads, atomic write + chmod | `inspect_spk_file`, `read_spk_resource_from_file`, `write_spk_file_with_mode` |
| `src/os/tools/pkg/spk_simpleos_adapter.spl` | SimpleOS SPK1 inspector, target/SIMD validator, ML-DSA-87 verifier, `/usr/bin` & `/sys/apps` planner | `simpleos_plan_spk_install`, `simpleos_inspect_spk_bytes` |
| `src/compiler/99.loader/settlement/ssmf_wire.spl` | 248-byte `SSMF` wire header compatibility with Rust loader | `encode_ssmf_header_v1`, `decode_ssmf_header_v1` |
| `src/lib/common/crypto/purpose.spl` | Streaming SHA-512 release digest, Ed25519 / ML-DSA-87 / dual sign & verify | `StreamingReleaseDigest512`, `verify_release_manifest_*_digest`, `sign_release_manifest_*` |
| `src/app/pkg/digest_contract.spl` | Algorithm-tagged digest refs, `objects/sha512/` paths, single-pass dual SHA-256+SHA-512 hasher | `DualArchiveHasherV2`, `package_object_path_v2` |
| `src/app/pkg/registry_trust_v2.spl` | Pinned v2 trust floor, `SpkReleaseMetadataV2` streaming verifier, dual-root rotation, `sha512/v2` receipts | `RegistryTrustFloorV2`, `verify_spk_release_v2_streaming`, `verify_registry_root_rotation_v2` |
| `src/app/pkg/registry_bundle_provider.spl` | Offline bundle provider exposing embedded `.spk` + signed v2 metadata + closure to CLI install transaction | `install_from_installer_bundle` |
| `src/app/pkg/archive_lifecycle.spl` | Policy-checked rollback, dependency-safe uninstall, idempotent entrypoint linker | `rollback_package_generation`, `uninstall_package_generation`, `link_active_generation_entrypoints` |
| `src/app/pkg/{pack_cli,inspect_cli,registry_install_cli,main}.spl` | Extended CLI surface (`--format=executable|library|installer`, format-aware `inspect`, `install --archive`, `rollback`, `uninstall`) | Preserves default `simple pkg` workflows |
| `src/app/spk_stub/main.spl` | Self-locating native stub for `spk-executable/1` launch & `spk-installer/1` setup UI/unattended install | Facade-only env/process access, zero receipt on app launch |

## 2. Transaction & Trust Boundaries

1. **Direct launch (`spk-executable/1`)**: Stub locates its own executable, validates trailer + bounds + settlement/resource CRC-32 + host/SIMD variant, lazily reads requested resources, runs payload with preserved `argv`/cwd/exit status, and creates **no** package store or install receipt.
2. **Self-installer (`spk-installer/1`)**: Validates outer signature/manifest (via detached manifest + pinned key or OS policy), confirms interactive or `--unattended`/`--yes`, verifies offline closure & inner canonical `.spk` (embedded with RLE compression off), runs the same `archive_generation` + `archive_activation` + `link_active_generation_entrypoints` transaction as `simple pkg install --archive`, and records separate `wrapper_sha512` and `inner_archive_sha512` in the receipt.
3. **v1 -> v2 Migration**: Existing SHA-256/Ed25519 workflows stay intact when `min_schema_version == 1`. Once `RegistryTrustFloorV2.min_schema_version >= 2` is pinned, v1 releases, unsigned alias links, stale snapshots, and downgraded signature suites are rejected across offline, cache, and network paths.
