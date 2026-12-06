# ML-KEM Checked FIPS 203 API Specification (512 / 768 / 1024)

> Operator and verification manual covering the FIPS 203 checked key-validation, encapsulation, decapsulation, and constant-time implicit-rejection contracts across ML-KEM-512 (`k=2`), ML-KEM-768 (`k=3`), and ML-KEM-1024 (`k=4`).

| Field | Value |
|-------|-------|
| Category | Standard Library (`os.crypto.ml_kem`) |
| Standard | NIST FIPS 203 (August 2024), §7.1–§7.3 & §8 Table 3 |
| Source Implementation | `src/os/crypto/ml_kem.spl` |
| Executable Specs | `test/01_unit/lib/crypto/ml_kem_1024_kat_spec.spl`, `test/01_unit/lib/crypto/ml_kem_512_kat_spec.spl` |

## Purpose and Audience

This manual documents the checked FIPS 203 boundary APIs in `src/os/crypto/ml_kem.spl` for engineers auditing post-quantum key encapsulation, running unit verification suites, or troubleshooting key/ciphertext validation failures.

## Parameter Sets and Key Layout

Every decapsulation key has the canonical layout `dk = dk_pke || ek || H(ek) || z`:

| Variant | `k` | `ek` bytes (`384*k + 32`) | `dk` bytes (`768*k + 96`) | `ct` bytes | `ek` slice in `dk` | `H(ek)` slice in `dk` |
|---------|-----|---------------------------|---------------------------|------------|--------------------|-----------------------|
| ML-KEM-512 | 2 | 800 | 1632 | 768 | `dk[768 .. 1568]` | `dk[1568 .. 1600]` |
| ML-KEM-768 | 3 | 1184 | 2400 | 1088 | `dk[1152 .. 2336]` | `dk[2336 .. 2368]` |
| ML-KEM-1024 | 4 | 1568 | 3168 | 1568 | `dk[1536 .. 3104]` | `dk[3104 .. 3136]` |

## Exported Checked APIs

### ML-KEM-1024 (`k=4`)
- `ml_kem_1024_encapsulation_key_valid(ek: list) -> bool`
- `ml_kem_1024_decapsulation_key_valid(dk: list) -> bool`
- `ml_kem_1024_keygen_checked(d: list, z: list) -> Result<tuple, text>`
- `ml_kem_1024_encaps_checked(ek: list, m: list) -> Result<tuple, text>`
- `ml_kem_1024_decaps_checked(dk: list, c: list) -> Result<list, text>`

### ML-KEM-512 (`k=2`)
- `ml_kem_512_encapsulation_key_valid(ek: list) -> bool`
- `ml_kem_512_decapsulation_key_valid(dk: list) -> bool`
- `ml_kem_512_keygen_checked(d: list, z: list) -> Result<tuple, text>`
- `ml_kem_512_encaps_checked(ek: list, m: list) -> Result<tuple, text>`
- `ml_kem_512_decaps_checked(dk: list, c: list) -> Result<list, text>`

### ML-KEM-768 (`k=3`, preserved)
- `ml_kem_768_encapsulation_key_valid`, `ml_kem_768_decapsulation_key_valid`
- `ml_kem_keygen_checked`, `ml_kem_encaps_checked`, `ml_kem_decaps_checked` (plus `_simd` and `_provider` variants)

## Security & Validation Invariants

1. **Full-buffer octet validation (`0..255`)**: Generic `list` inputs are scanned end-to-end before masking so out-of-range integers (`256`, `-1`) never alias valid octets in either packed polynomials or `rho`.
2. **Constant-time canonical coefficient check (`< 3329`)**: All `k` packed 12-bit polynomials (`384 * k` bytes) are checked without data-dependent branches via `_ml_kem_encoded_poly_valid` and `_ct_byte_eq`. Any coefficient `>= 3329` (including `q = 3329`) is rejected.
3. **Decapsulation key integrity (`ek` + `H(ek)`)**: `*_decapsulation_key_valid` verifies exact `dk` length, octet bounds, canonical validity of the embedded `ek` at `dk[384*k .. 768*k+32]`, and constant-time equality `_ct_bytes_eq(stored_hash, ml_kem_h(embedded_ek)) == 0xFF` against `dk[768*k+32 .. 768*k+64]`.
4. **Fail-closed boundary errors**: Wrong-length seeds (`!= 32`), messages (`!= 32`), `ek`, `dk`, or ciphertexts `c`, non-canonical `ek`, and corrupted `H(ek)` return `Err(...)`.
5. **Constant-time FO implicit rejection (`J(z || c)`)**: When `dk` is valid and `c` has the expected ciphertext length and valid octets, decapsulation runs the full FO re-encryption and selects between `K'` and `K_implicit = ml_kem_j(z || c)` using `_ct_bytes_eq` + `_ct_select_bytes`. A tampered same-length ciphertext returns `Ok(ml_kem_j(z || c))` without branching or leaking key material.

## Scenario Coverage

| Scenario | Verified Property | Source Spec |
|----------|-------------------|-------------|
| `ITEM-1a`..`ITEM-2f` | FIPS 203 Table 3 sizes and parameter constants (`q=3329`, `k`, `eta1`, `eta2`, `du`, `dv`) | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-3` | Deterministic unchecked `KeyGen` + `Encaps` + `Decaps` round-trip (`d = z = m = 0^32`) | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-4` | Valid checked `keygen_checked` / `encaps_checked` / `decaps_checked` round-trip and key validators | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-5` | Tampered same-length ciphertext returns `Ok(ml_kem_j(z || c))` != real shared secret | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-6` | Wrong-length `ek`, `dk`, `c`, and `d`/`z`/`m` seeds fail closed with `Err` | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-7` | Non-canonical `ek` (`coeff == 3329` in first/second packed lane and final polynomial) and non-octet values (`256`, `-1`) rejected | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |
| `ITEM-8` | Corrupted `H(ek)` inside `dk` rejected by `*_decapsulation_key_valid` and `*_decaps_checked` | `ml_kem_512_kat_spec.spl`, `ml_kem_1024_kat_spec.spl` |

## Operator Workflow & Troubleshooting

1. Run the ML-KEM-512 checked spec:
   ```sh
   SIMPLE_TIMEOUT_SECONDS=0 bin/local/simple test/01_unit/lib/crypto/ml_kem_512_kat_spec.spl
   ```
2. Run the ML-KEM-1024 checked spec:
   ```sh
   SIMPLE_TIMEOUT_SECONDS=0 bin/local/simple test/01_unit/lib/crypto/ml_kem_1024_kat_spec.spl
   ```
3. Run the ML-KEM-768 spec to confirm no regression:
   ```sh
   SIMPLE_TIMEOUT_SECONDS=0 bin/local/simple test/01_unit/lib/crypto/ml_kem_768_kat_spec.spl
   ```
4. **Expected verdict**: Each command reports `outcome=OK` with `failed=0`.
5. **Troubleshooting**:
   - If `ITEM-7` fails, inspect `_ml_kem_encoded_poly_valid` in `src/os/crypto/ml_kem.spl` to verify all `k` polynomials (`0..k-1`) are scanned at `poly * 384` and no non-octet value (`< 0` or `> 255`) bypassed `_ml_kem_octets_valid`.
   - If `ITEM-8` fails, verify `dk` slice offsets (`384*k` for `ek` of length `384*k + 32`, and `768*k + 32` for 32-byte `H(ek)`).
   - If `ITEM-5` fails with `Err` instead of `Ok(J(z || c))`, verify `_ml_kem_decaps_checked_params` only rejects wrong-length or non-octet ciphertexts and delegates same-length ciphertext verification to constant-time FO selection.
