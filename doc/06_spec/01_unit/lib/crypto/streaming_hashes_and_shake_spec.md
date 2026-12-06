# Streaming Hashes and SHAKE Specification

> Executable unit specification manual for `test/01_unit/lib/crypto/streaming_hashes_and_shake_spec.spl`: FIPS 202 SHAKE-128 / SHAKE-256 XOF (streaming and one-shot), streaming `Sha256Hasher`, `Sha512Hasher`, and `Blake3Hasher`, `constant_time_compare_bytes` public export, and typed crypto wrappers (`sha3_512`, `blake3`, `shake128`, `shake256`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

## Scenarios

### FIPS 202 SHAKE-128 & SHAKE-256 (one-shot, multi-block squeeze, streaming)

#### matches python3 hashlib FIPS 202 SHAKE-128 vectors for empty and abc at 32B and 200B

- Verify SHAKE-128 one-shot outputs against independent `python3 hashlib` vectors for `""` and `"abc"` at 32 bytes and 200 bytes (multi-block squeeze beyond rate=168 bytes).

#### matches python3 hashlib FIPS 202 SHAKE-128 multi-block 512B squeeze and streaming parity

- Verify SHAKE-128 512-byte multi-block squeeze on `""` and rate-boundary streaming parity across `n = 167, 168, 169, 1000` bytes (`rate=168`, domain byte `0x1F`).

#### matches python3 hashlib FIPS 202 SHAKE-256 vectors (32B, 64B, 200B, 512B) and streaming parity

- Verify SHAKE-256 one-shot outputs (32B, 64B, 200B, 512B) and rate-boundary streaming parity across `n = 135, 136, 137, 1000` bytes (`rate=136`, domain byte `0x1F`).

#### guards negative and zero out_len and verifies public sha3_384_bytes / sha3_512_bytes

- Verify `out_len <= 0` returns `[]` on `shake128_bytes`, `shake256_bytes`, and `shake_finalize`.
- Verify `shake_finalize` is non-destructive and `sha3_384_bytes` / `sha3_512_bytes` are `pub fn` and exported.

### Streaming Sha256Hasher (FIPS 180-4 parity across chunk boundaries)

#### matches sha256_bytes and python3 vectors across empty, 1B, 63B, 64B, 65B, and 1000B

- Compare `Sha256Hasher` (`sha256_hasher_new`, `update`, `finalize`) streaming digests with `sha256_bytes` and `python3 hashlib.sha256` KATs across empty, 1B, 63B, 64B, 65B, and 1000B split inputs.

#### supports non-destructive finalize and reset

- Verify calling `finalize()` multiple times returns identical digests without mutating accumulated state, subsequent `update()` continues cleanly, and `reset()` restores the initial IV.

### Streaming Sha512Hasher (FIPS 180-4 parity across 128-byte block boundaries)

#### matches sha512_bytes and python3 vectors across empty, 1B, 127B, 128B, 129B, and 1000B

- Compare `Sha512Hasher` (`sha512_hasher_new`, `update`, `finalize`) streaming digests with `sha512_bytes` and `python3 hashlib.sha512` KATs across empty, 1B, 127B, 128B, 129B, and 1000B split inputs.
- Verify `sha512_bytes` and `sha512_256_bytes` public visibility.

#### supports non-destructive finalize and reset

- Verify `Sha512Hasher.finalize()` is non-destructive and `reset()` reinitializes state.

### Streaming Blake3Hasher (chunk boundaries & multi-chunk Merkle tree parity)

#### matches official BLAKE3 KATs across empty, single-chunk, exact-1024B, and multi-chunk

- Verify `Blake3Hasher` against official BLAKE3 test vectors for 0B, 1B, 64B, 1024B (exact chunk), 1025B (chunk boundary), 2049B, and 3073B.

#### matches blake3_hash identically on 3500B split across 7 uneven chunks

- Stream 3500 bytes across 7 uneven chunks `[1, 63, 500, 1024, 17, 1500, 395]` and confirm bit-for-bit parity with `blake3_hash`.

#### supports non-destructive finalize and reset

- Verify `Blake3Hasher.finalize()` is non-destructive across chunk boundaries and `reset()` restores initial state.

### Public constant_time exports & typed crypto wrappers

#### exports constant_time_compare_bytes, constant_time_compare, and black_box

- Verify `constant_time_compare_bytes` across equal, first-byte-diff, last-byte-diff, and length-diff byte slices, plus `constant_time_compare` and `black_box`.

#### exposes typed sha3_512, blake3, shake128, and shake256 wrappers

- Verify `std.common.crypto.typed` exports `sha3_512(ByteSpan) -> Digest`, `blake3(ByteSpan) -> Digest`, `shake128(ByteSpan, i64) -> SharedSecret`, and `shake256(ByteSpan, i64) -> SharedSecret` with `.hex()`, `.len()`, `.ct_eq()`, and negative-length guard.

</details>
