# SPK1 Binary Container and Self-Installing Adapter Specification

Date: 2026-12-07 · Status: Implementation Specification (`release/1.0.0`) · Companion:
[SMF Specification](smf_specification.md) · [Registry Architecture](../../05_design/infra/simple_registry_package_distribution.md)

## 1. Container Taxonomy

| Format ID | Container | Purpose |
|---|---|---|
| `simple-spk-archive/1` | Gzip-compressed USTAR/PAX + `metadata/package.sdn` | Canonical registry/package distribution `.spk` |
| `spk-executable/1` | `[stub][SSMF][resources][manifest][SPK1 trailer]` | Standalone native application (no install receipt on launch) |
| `spk-library/1` | `[SSMF][resources][manifest][SPK1 trailer]` (`stub_size == 0`) | Stubless native/SIMD library bundle loaded by runtime loader |
| `spk-installer/1` | `[installer stub][SSMF][resources(uncompressed .spk + signed v2 metadata + closure)][manifest][SPK1 trailer]` | WP6 offline self-installing adapter invoking the CLI transaction |

## 2. SPK1 v1 Binary Layout

1. **Sections** (sequential, non-overlapping, `[0, trailer_offset)`):
   - `stub`: optional native launcher executable (`stub_offset = 0`, `stub_size = N` for executables/installers, `0` for stubless library).
   - `settlement`: 248-byte-header `SSMF` payload (`SettlementHeader`, `src/compiler_rust/loader/src/smf/settlement.rs` / `src/compiler/99.loader/settlement/ssmf_wire.spl`).
   - `resources`: omitted (`resources_size = 0`) when empty. Otherwise `count: u32 LE` followed by entries:
     - Raw (`SPK_FLAG_COMPRESSED_RESOURCES == 0`): `(path_len: u16 LE, path_utf8, data_len: u32 LE, data, crc32: u32 LE)`
     - RLE (`SPK_FLAG_COMPRESSED_RESOURCES != 0`): `(path_len: u16 LE, path_utf8, compressed_len: u32 LE, uncompressed_size: u32 LE, compressed_data, crc32_uncompressed: u32 LE)`
   - `manifest`: uncompressed length-prefixed `ManifestSection` (`manifest_toml`, `lock_toml`, `target_triple`, `simd_tier`, `runtime_variants`).
   - `trailer`: 80-byte `SpkTrailer` (`SPK1`, version `1`, little-endian).
2. **RLE Codec & Historical Cap Fix**:
   - `[0xFF, run_len, byte]` for runs `>= 4` (max 255).
   - `[lit_count, ...literals]` where `lit_count <= 253` (`0xFD`) — fixing the historical Rust `254` (`0xFE`) bug that collided with the `[0xFE, u32 LE size, raw...]` uncompressed fallback header.
   - Bounded decoders enforce `expected_size <= max_expanded`, exact stream termination, and per-entry IEEE 802.3 CRC-32 (`0xEDB88320`) on both raw and compressed entries.
3. **Signed-Binary Trailer Location**:
   - Ordinarily `trailer_offset = file_size - 80`.
   - When platform signing appends an Authenticode/Mach-O/ELF signature block after physical EOF (`trailing_signature_bytes > 0`), `locate_spk_trailer` checks `EOF - 80` first and then scans backward within a bounded tail window (default 64 KiB) for a `SPK1` magic whose version, flags, and checked section intervals `[offset, offset + size)` are disjoint and lie strictly within `[0, trailer_offset)`.
   - Any future incompatible framing/codec/embedded-signature change must use `SPK_VERSION = 2` rather than mutating v1 trailer semantics.

## 3. Whole-Platform & SimpleOS Compatibility (`one_app_host_interface_rule`)

- `std.common.spk` is 100% OS-independent (pure byte slices, no hosted filesystem imports), enabling identical SPK1 parsing/writing on Linux (GNU/musl), Windows (MSVC/GNU), macOS, FreeBSD, Wasm, and SimpleOS (`x86_64/aarch64/riscv64/riscv32-unknown-simpleos`).
- Platform-specific filesystem/signing behaviors stay behind HAL boundaries:
  - Hosted OSes: `src/lib/nogc_sync_mut/spk/file_io.spl` (`no-follow` bounded reads, `0755` chmod on Unix, `.exe` naming and Authenticode tail-scan on Windows, Mach-O tail-scan on macOS).
  - SimpleOS: `src/os/tools/pkg/spk_simpleos_adapter.spl` & `src/os/services/fs_apps/app_loader_service.spl` (canonical `/usr/bin`, `/bin`, `/sys/apps`, `/SYS/SIMPLETOOL.SDN` paths, `.spk` app discovery, detached ML-DSA-87 verification).
