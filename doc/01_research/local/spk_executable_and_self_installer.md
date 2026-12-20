# Local Research: Complete Executable and Self-Installing SPK

Date: 2026-12-07 · Branch: `release/1.0.0` · Companion proposal:
[Complete executable and self-installing SPK in Simple](../../03_plan/release/1.0.0/complete_executable_and_self_installing_spk_2026-12-07.md)

## 1. Existing SPK1 Rust Implementations (`loader` vs `runtime`)

Both Rust crates contain near-duplicate SPK1 modules:
- `src/compiler_rust/loader/src/package/{mod.rs,format.rs,writer.rs,reader.rs,simd_metadata.rs}`
- `src/compiler_rust/runtime/src/loader/package/{mod.rs,format.rs,writer.rs,reader.rs,simd_metadata.rs}`

### Exact Wire Format Inventory (SPK1 v1)
1. **File layout** (`writer.rs:114-188`):
   - `[stub]` (`stub_offset = 0`, `stub_size = len` if `executable`, else `0`)
   - `[settlement]` (uncompressed raw `SSMF` bytes, `executable: false`, no `SSMFOFFS` trailer)
   - `[resources]` (omitted when empty; otherwise `SPK_FLAG_HAS_RESOURCES`, plus `SPK_FLAG_COMPRESSED_RESOURCES` when RLE compressed)
   - `[manifest]` (uncompressed length-prefixed `ManifestSection`, always sets `SPK_FLAG_HAS_MANIFEST`)
   - `[PackageTrailer]` (fixed **80 bytes** at `EOF - 80`)
2. **`PackageTrailer` (`#[repr(C)]`, 80 bytes, `format.rs:32-64`)**:
   - `0x00`: `stub_offset: u64`
   - `0x08`: `stub_size: u64`
   - `0x10`: `settlement_offset: u64`
   - `0x18`: `settlement_size: u64`
   - `0x20`: `resources_offset: u64`
   - `0x28`: `resources_size: u64`
   - `0x30`: `manifest_offset: u64`
   - `0x38`: `manifest_size: u64`
   - `0x40`: `settlement_checksum: u32` (IEEE 802.3 CRC-32 `0xEDB88320`)
   - `0x44`: `resources_checksum: u32` (IEEE 802.3 CRC-32 of packed/compressed resources blob)
   - `0x48`: `flags: u16` (`0x0001` HAS_RESOURCES, `0x0002` HAS_MANIFEST, `0x0004` COMPRESSED_RESOURCES, `0x0008` HAS_STDLIB, `0x0010` STANDALONE)
   - `0x4A`: `version: u16` (`1`)
   - `0x4C`: `magic: [u8; 4]` (`"SPK1"`)
   - Quirk: Rust uses `ptr::read_unaligned` / `ptr::write_unaligned` (host-endian, LE on all Tier-1 hosts) and `is_valid()` only checks `magic == "SPK1"` without checking `version`, flags, or bounds overlap.
3. **`ManifestSection` (`format.rs:161-336`, explicit LE `u32` lengths)**:
   - `manifest_toml` (UTF-8), optional `lock_toml` (`0` = `None`), optional `target_triple` (`0` = `None`), `simd_tier` (`scalar`, `x86_64_sse2`, `x86_64_avx2`, `x86_64_avx512`, `aarch64_neon`, `aarch64_sve`, `aarch64_sve2`, `riscv64_rvv`, `wasm128`), `variant_count` + `(target_triple, simd_tier, resource_path)` tuples.
   - Backward-compatible parsing allows clean EOF after field 1, 2, 3, or 4.
4. **Resources & Custom RLE (`writer.rs:260-378`, `reader.rs:243-415`)**:
   - Raw mode: `count: u32 LE` + entries `(path_len: u16 LE, path, data_len: u32 LE, data, checksum: u32 LE)`. Reader quirk: does not verify per-entry CRC-32 and breaks silently on truncation.
   - Compressed mode: `count: u32 LE` + entries `(path_len: u16 LE, path, compressed_len: u32 LE, uncompressed_size: u32 LE, compressed_data, checksum: u32 LE)`.
   - RLE codec: `[0xFF, run_len, byte]` for runs `>= 4`; `[lit_count, ...literals]` otherwise; `[0xFE, u32 LE size, raw...]` when RLE does not shrink.
   - **Recorded divergences & bugs**:
     1. `loader/format.rs` omits `if offset != bytes.len() { return None; }` trailing-bytes check (causing `test_manifest_section_rejects_partial_runtime_variants_trailer` to fail).
     2. `runtime/format.rs` omits `if offset + 4 > bytes.len() { return None; }` before reading `lock_len` (slice panic on 1..3 trailing bytes).
     3. Both `writer.rs` copies cap literal runs at `254` (`0xFE`), colliding with the `0xFE` uncompressed-fallback sentinel if an input begins with `>= 254` non-repeating bytes followed by a compressible run. Safe literal cap is `253` (`0xFD`).

## 2. Pure-Simple Settlement & Stub Inventory

- `src/compiler/99.loader/settlement/{__init__.spl,linker.spl,container.spl,builder.spl}`:
  - `linker.spl` and `container.spl` provide full symbol resolution, topological Kahn ordering, and cycle rejection (`test/01_unit/compiler/loader/settlement_exports_contract_spec.spl`).
  - `builder.spl:180-237` currently emits a simplified 64-byte `"SSMF"` header instead of the Rust loader's 248-byte `SettlementHeader` (`src/compiler_rust/loader/src/smf/settlement.rs`), and does not emit code/data sections or SPK1 trailers.
- `src/compiler_rust/driver/src/stub_main.rs` (`simple-stub`) calls `settlement_main()` which only looks for the 16-byte `SSMFOFFS` trailer (`write_executable`), not `SPK1`.

## 3. Package Manager v1 SHA-256 & Ed25519 Inventory (`src/app/pkg/`)

77 modules under `src/app/pkg/`. Key v1 fixed assumptions:
- **26 modules** enforce 64-char lowercase hex via `sha256_lower_hex_valid` (`src/lib/common/encoding/sha256_contract.spl`), including `registry_binding.spl:66` reusing it for 32-byte Ed25519 public keys.
- **Content-addressed paths & suffixes**: `objects/sha256/<digest>.sdn`, `.ed25519`, `.spk`, `snapshot.ed25519` (`registry_offline.spl`, `registry_transport.spl`, `registry_snapshot_export.spl`, `registry_snapshot_signing.spl`, `registry_snapshot_publication.spl`, `registry_hosted_readback.spl`, `registry_local_publication.spl`).
- **Fixed key/sig lengths**: 32-byte Ed25519 pubkey/seed (`registry_binding.spl`, `registry_snapshot.spl`, `registry_release_shard.spl`, `registry_snapshot_signing.spl`, `registry_snapshot_export.spl`), 64-byte Ed25519 signature (`registry_offline.spl:28,36`, `registry_transport.spl:53`, `registry_graph_plan.spl:21`, `registry_graph_replay.spl:25` `CATALOG_RESERVATION = 1048640`).
- **Bare untagged SDN digest fields**: `sha256`, `*_sha256`, `member_integrity: "sha256/v1"`, `files[path] = "<64-hex>"`, `shards[name] = "<64-hex>"`, `locations["<64-hex>"]`, `inputs = "<64-hex>"`.
- **Existing crypto foundations (`src/lib/common/crypto/`)**:
  - `sha512.spl` already provides streaming `Sha512Hasher` (`sha512_hasher_new`, `update`, `finalize`).
  - `ml_dsa.spl` provides pure-Simple FIPS 204 ML-DSA-44/65/87 (`ml_dsa_sign_external_87`, `ml_dsa_verify_external_87`).
  - `purpose.spl` already has `verify_release_manifest_{ed25519,ml_dsa_87,ml_dsa_65,dual_ed25519_mldsa87}` with ctx `"simple-release-v1"`, but currently requires full `image_bytes: [u8]` in memory (no streaming verifier and no signing wrappers).
  - `src/os/services/update/tuf_versioned_v2.spl` provides TUF v2 rollback-floor & dual-root rotation patterns (`TufRollbackFloor`, `TUF_V2_UPGRADE_REQUIRED`), currently separated from `src/app/pkg/`.
