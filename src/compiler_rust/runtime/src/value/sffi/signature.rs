//! RSA / Ed25519 / ECDSA-P256/P384/P521 signature primitives for SSH host keys.
//!
//! Used by SimpleOS SSH to verify peer signatures and to sign KEX
//! exchange hashes with the server host key during the SSH handshake
//! (RFC 4253, RFC 5656, RFC 8332).  Inputs are extracted from Simple
//! `[u8]` arrays via `runtime_byte_array_to_vec`; byte-array outputs
//! are returned through `rt_string_new` (Simple text and `[u8]` share
//! the same internal representation).

use crate::value::RuntimeValue;
use ring::rand::SystemRandom;
use ring::signature::{
    EcdsaKeyPair, KeyPair, RsaKeyPair, UnparsedPublicKey, ECDSA_P256_SHA256_FIXED, ECDSA_P256_SHA256_FIXED_SIGNING,
    ED25519, RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_2048_8192_SHA512, RSA_PKCS1_SHA256, RSA_PKCS1_SHA512,
    RSA_PSS_2048_8192_SHA256, RSA_PSS_2048_8192_SHA384, RSA_PSS_2048_8192_SHA512,
};

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn runtime_byte_array_to_vec(data: RuntimeValue) -> Option<Vec<u8>> {
    if data.is_nil() {
        return None;
    }
    // A null handle reads as an empty array.
    if data.to_raw() & !7 == 0 || crate::value::collections::is_owned_array(data) {
        return crate::value::collections::runtime_byte_array_to_vec(data);
    }

    // C's text accessors take a value that is no text object for a C string
    // pointer and hand it back as the data; never run `strlen` on one.
    let ptr = crate::value::collections::rt_string_data(data);
    if ptr.is_null() || ptr as u64 == data.to_raw() {
        return None;
    }
    let len = crate::value::collections::rt_string_len(data);
    if len < 0 {
        return None;
    }
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
    Some(bytes.to_vec())
}

fn ed25519_pkcs8_v1_seed(pkcs8: &[u8]) -> Option<&[u8]> {
    if pkcs8.len() < 48 {
        return None;
    }
    let header = [
        0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
    ];
    if pkcs8.get(..header.len()) != Some(&header) {
        return None;
    }
    pkcs8.get(16..48)
}

fn der_read_length(data: &[u8], offset: usize) -> Option<(usize, usize)> {
    let first = *data.get(offset)?;
    if first < 0x80 {
        return Some((first as usize, 1));
    }
    match first {
        0x81 => Some((*data.get(offset + 1)? as usize, 2)),
        0x82 => {
            let hi = *data.get(offset + 1)? as usize;
            let lo = *data.get(offset + 2)? as usize;
            Some(((hi << 8) | lo, 3))
        }
        _ => None,
    }
}

fn der_read_tlv(data: &[u8], offset: usize) -> Option<(u8, usize, usize, usize)> {
    let tag = *data.get(offset)?;
    let (value_len, len_header_size) = der_read_length(data, offset + 1)?;
    let value_offset = offset + 1 + len_header_size;
    let total_len = 1 + len_header_size + value_len;
    if value_offset + value_len > data.len() {
        return None;
    }
    Some((tag, value_offset, value_len, total_len))
}

fn is_pkcs1_rsa_public_key_der(data: &[u8]) -> bool {
    let Some((tag, value_offset, value_len, total_len)) = der_read_tlv(data, 0) else {
        return false;
    };
    if tag != 0x30 || total_len != data.len() {
        return false;
    }
    let seq_end = value_offset + value_len;
    let Some((n_tag, _, _, n_total_len)) = der_read_tlv(data, value_offset) else {
        return false;
    };
    if n_tag != 0x02 {
        return false;
    }
    let e_offset = value_offset + n_total_len;
    let Some((e_tag, _, _, e_total_len)) = der_read_tlv(data, e_offset) else {
        return false;
    };
    if e_tag != 0x02 {
        return false;
    }
    e_offset + e_total_len == seq_end
}

fn normalize_rsa_public_key(pubkey: &[u8]) -> Option<Vec<u8>> {
    if is_pkcs1_rsa_public_key_der(pubkey) {
        return Some(pubkey.to_vec());
    }

    let (outer_tag, outer_value_offset, outer_value_len, outer_total_len) = der_read_tlv(pubkey, 0)?;
    if outer_tag != 0x30 || outer_total_len != pubkey.len() {
        return None;
    }

    let outer_end = outer_value_offset + outer_value_len;
    let (_, _, _, alg_total_len) = der_read_tlv(pubkey, outer_value_offset)?;
    let bit_string_offset = outer_value_offset + alg_total_len;
    let (bit_tag, bit_value_offset, bit_value_len, bit_total_len) = der_read_tlv(pubkey, bit_string_offset)?;
    if bit_tag != 0x03 || bit_string_offset + bit_total_len != outer_end || bit_value_len < 1 {
        return None;
    }
    if pubkey[bit_value_offset] != 0 {
        return None;
    }

    let inner = &pubkey[(bit_value_offset + 1)..(bit_value_offset + bit_value_len)];
    if !is_pkcs1_rsa_public_key_der(inner) {
        return None;
    }
    Some(inner.to_vec())
}

// ---------------------------------------------------------------------------
// Public SFFI exports
// ---------------------------------------------------------------------------

/// Verify an RSA-PKCS1 SHA-256 signature.
///
/// # Arguments
/// * `pubkey`    — `[u8]` DER-encoded RSA public key (SubjectPublicKeyInfo)
/// * `message`   — `[u8]` message bytes that were signed
/// * `signature` — `[u8]` raw PKCS#1 v1.5 signature bytes
///
/// # Returns
/// `1` if the signature is valid, `0` otherwise (including on any error).
#[no_mangle]
pub extern "C" fn rt_rsa_sha256_verify(pubkey: RuntimeValue, message: RuntimeValue, signature: RuntimeValue) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(pk_bytes) = normalize_rsa_public_key(&pk_bytes) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let key = UnparsedPublicKey::new(&RSA_PKCS1_2048_8192_SHA256, pk_bytes);
    match key.verify(&msg_bytes, &sig_bytes) {
        Ok(()) => 1,
        Err(_) => 0,
    }
}

fn checked_rsa_verify(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
    algorithm: &'static dyn ring::signature::VerificationAlgorithm,
    accept_spki_directly: bool,
) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return -1;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return -1;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return -1;
    };
    if accept_spki_directly {
        let key = UnparsedPublicKey::new(algorithm, &pk_bytes);
        if key.verify(&msg_bytes, &sig_bytes).is_ok() {
            return 1;
        }
    }
    let Some(pkcs1) = normalize_rsa_public_key(&pk_bytes) else {
        return -1;
    };
    let key = UnparsedPublicKey::new(algorithm, pkcs1);
    if key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_rsa_sha256_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    checked_rsa_verify(pubkey, message, signature, &RSA_PKCS1_2048_8192_SHA256, false)
}

/// Verify an Ed25519 signature.
///
/// # Arguments
/// * `message`   — `[u8]` message bytes that were signed
/// * `pubkey`    — `[u8]` 32-byte Ed25519 public key
/// * `signature` — `[u8]` 64-byte Ed25519 signature
///
/// # Returns
/// `1` if the signature is valid, `0` otherwise (including on any error).
#[no_mangle]
pub extern "C" fn rt_ed25519_verify(message: RuntimeValue, pubkey: RuntimeValue, signature: RuntimeValue) -> i64 {
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let key = UnparsedPublicKey::new(&ED25519, pk_bytes);
    match key.verify(&msg_bytes, &sig_bytes) {
        Ok(()) => 1,
        Err(_) => 0,
    }
}

/// Checked Ed25519 verification: `1` valid, `0` cryptographically invalid,
/// `-1` malformed bridge input. Unlike the legacy boolean ABI, malformed
/// runtime values cannot be mistaken for a valid verification decision.
#[no_mangle]
pub extern "C" fn rt_ed25519_verify_checked(
    message: RuntimeValue,
    pubkey: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return -1;
    };
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return -1;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return -1;
    };
    if pk_bytes.len() != 32 || sig_bytes.len() != 64 {
        return -1;
    }
    let key = UnparsedPublicKey::new(&ED25519, pk_bytes);
    if key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

/// Verify an RSA-PKCS1 SHA-512 signature (RFC 8332 `rsa-sha2-512`).
///
/// Mirror of `rt_rsa_sha256_verify`; see that function's docs.
#[no_mangle]
pub extern "C" fn rt_rsa_sha512_verify(pubkey: RuntimeValue, message: RuntimeValue, signature: RuntimeValue) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(pk_bytes) = normalize_rsa_public_key(&pk_bytes) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let key = UnparsedPublicKey::new(&RSA_PKCS1_2048_8192_SHA512, pk_bytes);
    match key.verify(&msg_bytes, &sig_bytes) {
        Ok(()) => 1,
        Err(_) => 0,
    }
}

#[no_mangle]
pub extern "C" fn rt_rsa_sha512_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    checked_rsa_verify(pubkey, message, signature, &RSA_PKCS1_2048_8192_SHA512, false)
}

// === RSA-PSS Verify ===
//
// Three functions for RSA-PSS (RSASSA-PSS) used in TLS 1.3 certificate
// verification.  The pubkey is SPKI DER (same format as the PKCS#1 verify
// functions above).  Each returns 1 on valid, 0 on any error.

/// Verify an RSA-PSS SHA-256 signature (TLS 1.3 `rsa_pss_rsae_sha256`).
///
/// # Arguments
/// * `pubkey`    — `[u8]` DER-encoded RSA public key (SubjectPublicKeyInfo)
/// * `message`   — `[u8]` message bytes that were signed
/// * `signature` — `[u8]` raw RSA-PSS signature bytes
///
/// # Returns
/// `1` if the signature is valid, `0` otherwise (including on any error).
#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha256_verify(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, &pk_bytes);
    if spki_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        return 1;
    }

    let Some(normalized_pkcs1) = normalize_rsa_public_key(&pk_bytes) else {
        return 0;
    };
    let pkcs1_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, normalized_pkcs1);
    if pkcs1_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha256_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    checked_rsa_verify(pubkey, message, signature, &RSA_PSS_2048_8192_SHA256, true)
}

/// Verify an RSA-PSS SHA-384 signature (TLS 1.3 `rsa_pss_rsae_sha384`).
///
/// Mirror of `rt_rsa_pss_sha256_verify`; see that function's docs.
#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha384_verify(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA384, &pk_bytes);
    if spki_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        return 1;
    }

    let Some(normalized_pkcs1) = normalize_rsa_public_key(&pk_bytes) else {
        return 0;
    };
    let pkcs1_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA384, normalized_pkcs1);
    if pkcs1_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha384_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    checked_rsa_verify(pubkey, message, signature, &RSA_PSS_2048_8192_SHA384, true)
}

/// Verify an RSA-PSS SHA-512 signature (TLS 1.3 `rsa_pss_rsae_sha512`).
///
/// Mirror of `rt_rsa_pss_sha256_verify`; see that function's docs.
#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha512_verify(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA512, &pk_bytes);
    if spki_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        return 1;
    }

    let Some(normalized_pkcs1) = normalize_rsa_public_key(&pk_bytes) else {
        return 0;
    };
    let pkcs1_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA512, normalized_pkcs1);
    if pkcs1_key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn rt_rsa_pss_sha512_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    checked_rsa_verify(pubkey, message, signature, &RSA_PSS_2048_8192_SHA512, true)
}

/// Verify an ECDSA P-256 SHA-256 fixed-width signature (RFC 5656
/// `ecdsa-sha2-nistp256` raw `r‖s`, 64 bytes).
///
/// The SSH wire format carries `mpint r + mpint s`; the Simple-side
/// wrapper unpacks that to fixed-width 64-byte form before calling
/// this extern.
#[no_mangle]
pub extern "C" fn rt_ecdsa_p256_verify(pubkey: RuntimeValue, message: RuntimeValue, signature: RuntimeValue) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return 0;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return 0;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return 0;
    };

    let key = UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, pk_bytes);
    match key.verify(&msg_bytes, &sig_bytes) {
        Ok(()) => 1,
        Err(_) => 0,
    }
}

#[no_mangle]
pub extern "C" fn rt_ecdsa_p256_verify_checked(
    pubkey: RuntimeValue,
    message: RuntimeValue,
    signature: RuntimeValue,
) -> i64 {
    let Some(pk_bytes) = runtime_byte_array_to_vec(pubkey) else {
        return -1;
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return -1;
    };
    let Some(sig_bytes) = runtime_byte_array_to_vec(signature) else {
        return -1;
    };
    if sig_bytes.len() != 64 {
        return -1;
    }
    let key = UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, pk_bytes);
    if key.verify(&msg_bytes, &sig_bytes).is_ok() {
        1
    } else {
        0
    }
}

fn _empty_bytes() -> RuntimeValue {
    // Return an empty `[u8]` so Simple callers can uniformly check
    // `len() == 0` for errors (returning NIL would surface as an i64
    // and break `.len()` dispatch in the interpreter).
    unsafe { crate::value::collections::rt_string_new(std::ptr::null(), 0) }
}

fn signature_bytes_value(bytes: &[u8]) -> RuntimeValue {
    unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
}

fn checked_sign_result(result: Result<RuntimeValue, i64>) -> RuntimeValue {
    let pair = crate::value::collections::rt_array_new(2);
    if pair.is_nil() {
        return RuntimeValue::NIL;
    }
    let (status, payload) = match result {
        Ok(payload) => (0, payload),
        Err(status) => (status, RuntimeValue::NIL),
    };
    if !crate::value::collections::rt_array_push(pair, RuntimeValue::from_int(status))
        || !crate::value::collections::rt_array_push(pair, payload)
    {
        return RuntimeValue::NIL;
    }
    pair
}

// ---------------------------------------------------------------------------
// Signing
//
// All sign externs take PKCS#8 v1 DER private keys and return the raw
// signature bytes as a Simple `[u8]`, or `RuntimeValue::NIL` on any
// error (malformed key, message too big, ring error).  Hosted-only:
// all three sign paths require `SystemRandom` and will error on
// baremetal.
// ---------------------------------------------------------------------------

fn rsa_sign_bytes(
    pkcs8: RuntimeValue,
    message: RuntimeValue,
    enc: &'static dyn ring::signature::RsaEncoding,
) -> Result<Vec<u8>, i64> {
    if pkcs8.is_nil() || message.is_nil() {
        return Err(1);
    }
    let Some(key_bytes) = runtime_byte_array_to_vec(pkcs8) else {
        return Err(1);
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return Err(1);
    };

    let Ok(keypair) = RsaKeyPair::from_pkcs8(&key_bytes) else {
        return Err(2);
    };

    let rng = SystemRandom::new();
    let mut signature = vec![0u8; keypair.public().modulus_len()];
    if keypair.sign(enc, &rng, &msg_bytes, &mut signature).is_err() {
        return Err(3);
    }
    Ok(signature)
}

fn rsa_sign_impl(
    pkcs8: RuntimeValue,
    message: RuntimeValue,
    enc: &'static dyn ring::signature::RsaEncoding,
) -> RuntimeValue {
    match rsa_sign_bytes(pkcs8, message, enc) {
        Ok(signature) => signature_bytes_value(&signature),
        Err(_) => _empty_bytes(),
    }
}

/// Sign `message` with RSA-PKCS1 SHA-256 using a PKCS#8-v1 DER private
/// key (RFC 8332 `rsa-sha2-256`).
///
/// # Returns
/// Signature bytes (`key_modulus_len` bytes) on success; `NIL` on any
/// error (malformed PKCS#8, non-RSA key, key below ring's 2048-bit
/// minimum, RNG failure).
///
/// Determinism: PKCS#1 v1.5 produces byte-identical output for the
/// same `(key, message)` pair.
///
/// Hosted-only: requires `ring::rand::SystemRandom`.
#[no_mangle]
pub extern "C" fn rt_rsa_sha256_sign(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    rsa_sign_impl(pkcs8, message, &RSA_PKCS1_SHA256)
}

#[no_mangle]
pub extern "C" fn rt_rsa_sha256_sign_checked(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    checked_sign_result(
        rsa_sign_bytes(pkcs8, message, &RSA_PKCS1_SHA256).map(|signature| signature_bytes_value(&signature)),
    )
}

/// Sign `message` with RSA-PKCS1 SHA-512 using a PKCS#8-v1 DER private
/// key (RFC 8332 `rsa-sha2-512`).
///
/// Mirror of `rt_rsa_sha256_sign`.
#[no_mangle]
pub extern "C" fn rt_rsa_sha512_sign(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    rsa_sign_impl(pkcs8, message, &RSA_PKCS1_SHA512)
}

#[no_mangle]
pub extern "C" fn rt_rsa_sha512_sign_checked(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    checked_sign_result(
        rsa_sign_bytes(pkcs8, message, &RSA_PKCS1_SHA512).map(|signature| signature_bytes_value(&signature)),
    )
}

/// Sign `message` with Ed25519 using a PKCS#8-v1 DER private key
/// (RFC 8032 EdDSA, `ssh-ed25519`).
///
/// Output is the 64-byte raw Ed25519 signature.
///
/// Deterministic per RFC 8032 (no random nonce).
///
/// Hosted-only: requires `ring::signature::Ed25519KeyPair`.
#[no_mangle]
pub extern "C" fn rt_ed25519_sign(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    match ed25519_sign_value(pkcs8, message) {
        Ok(signature) => signature,
        Err(_) => _empty_bytes(),
    }
}

fn ed25519_sign_value(pkcs8: RuntimeValue, message: RuntimeValue) -> Result<RuntimeValue, i64> {
    if pkcs8.is_nil() || message.is_nil() {
        return Err(1);
    }
    let Some(key_bytes) = runtime_byte_array_to_vec(pkcs8) else {
        return Err(1);
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return Err(1);
    };

    let Some(seed) = ed25519_pkcs8_v1_seed(&key_bytes) else {
        return Err(2);
    };
    let keypair = match ring::signature::Ed25519KeyPair::from_seed_unchecked(seed) {
        Ok(kp) => kp,
        Err(_) => return Err(2),
    };

    let sig = keypair.sign(&msg_bytes);
    Ok(signature_bytes_value(sig.as_ref()))
}

#[no_mangle]
pub extern "C" fn rt_ed25519_sign_checked(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    checked_sign_result(ed25519_sign_value(pkcs8, message))
}

fn seed_sign_byte_array(bytes: &[u8]) -> RuntimeValue {
    let array = crate::value::collections::rt_byte_array_new_len(bytes.len() as u64);
    if array.is_nil() {
        return crate::value::collections::rt_array_new(0);
    }
    if !crate::value::byte_array_write(array, bytes) {
        return crate::value::collections::rt_array_new(0);
    }
    array
}

fn ed25519_sign_seed_array_value(
    seed: RuntimeValue,
    pubkey: RuntimeValue,
    message: RuntimeValue,
) -> RuntimeValue {
    use zeroize::Zeroize;

    if seed.is_nil() || pubkey.is_nil() || message.is_nil() {
        return crate::value::collections::rt_array_new(0);
    }
    let Some(mut seed_bytes) = runtime_byte_array_to_vec(seed) else {
        return crate::value::collections::rt_array_new(0);
    };
    let Some(pub_bytes) = runtime_byte_array_to_vec(pubkey) else {
        seed_bytes.zeroize();
        return crate::value::collections::rt_array_new(0);
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        seed_bytes.zeroize();
        return crate::value::collections::rt_array_new(0);
    };
    if seed_bytes.len() != 32 || pub_bytes.len() != 32 {
        seed_bytes.zeroize();
        return crate::value::collections::rt_array_new(0);
    }
    let keypair = ring::signature::Ed25519KeyPair::from_seed_and_public_key(&seed_bytes, &pub_bytes);
    seed_bytes.zeroize();
    let Ok(keypair) = keypair else {
        return crate::value::collections::rt_array_new(0);
    };
    let sig = keypair.sign(&msg_bytes);
    seed_sign_byte_array(sig.as_ref())
}

/// 3-argument RFC 8032 Ed25519 seed signing (`seed: [u8]`, `pubkey: [u8]`, `message: [u8]`) -> `[u8]`.
/// Enforces `seed.len() == 32`, `pubkey.len() == 32`, cryptographic binding between `seed` and `pubkey`,
/// and zeroization of copied seed bytes. Returns a 64-byte `[u8]` array on success or empty `[]` on error.
#[no_mangle]
pub extern "C" fn rt_ed25519_sign_seed(
    seed: RuntimeValue,
    pubkey: RuntimeValue,
    message: RuntimeValue,
) -> RuntimeValue {
    ed25519_sign_seed_array_value(seed, pubkey, message)
}

/// Hosted ABI twin of baremetal `rt_tls13_ed25519_sign(seed, pubkey, message)`.
#[no_mangle]
pub extern "C" fn rt_tls13_ed25519_sign(
    seed: RuntimeValue,
    pubkey: RuntimeValue,
    message: RuntimeValue,
) -> RuntimeValue {
    ed25519_sign_seed_array_value(seed, pubkey, message)
}

/// Sign `message` with ECDSA P-256 SHA-256 using a PKCS#8-v1 DER
/// private key (RFC 5656 `ecdsa-sha2-nistp256`).
///
/// Output is fixed-width 64-byte `r‖s`; the SSH wire wrapper converts
/// this to `mpint r + mpint s` format on the Simple side.
///
/// Non-deterministic: signature bytes differ per call by design.
///
/// Hosted-only: requires `ring::rand::SystemRandom`.
#[no_mangle]
pub extern "C" fn rt_ecdsa_p256_sign(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    match ecdsa_p256_sign_value(pkcs8, message) {
        Ok(signature) => signature,
        Err(_) => _empty_bytes(),
    }
}

fn ecdsa_p256_sign_value(pkcs8: RuntimeValue, message: RuntimeValue) -> Result<RuntimeValue, i64> {
    if pkcs8.is_nil() || message.is_nil() {
        return Err(1);
    }
    let Some(key_bytes) = runtime_byte_array_to_vec(pkcs8) else {
        return Err(1);
    };
    let Some(msg_bytes) = runtime_byte_array_to_vec(message) else {
        return Err(1);
    };

    let rng = SystemRandom::new();
    let Ok(keypair) = EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &key_bytes, &rng) else {
        return Err(2);
    };

    let Ok(sig) = keypair.sign(&rng, &msg_bytes) else {
        return Err(3);
    };
    Ok(signature_bytes_value(sig.as_ref()))
}

#[no_mangle]
pub extern "C" fn rt_ecdsa_p256_sign_checked(pkcs8: RuntimeValue, message: RuntimeValue) -> RuntimeValue {
    checked_sign_result(ecdsa_p256_sign_value(pkcs8, message))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ED25519_PKCS8_V1: &[u8] = &[
        0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20, 0x1f, 0x80,
        0x19, 0x2e, 0x22, 0x4a, 0x71, 0xdd, 0xdf, 0x8c, 0x08, 0x2c, 0x76, 0x90, 0xdb, 0x9f, 0xdf, 0x58, 0x3f, 0x3d,
        0x4e, 0x02, 0xa1, 0x9b, 0x77, 0xd0, 0xf8, 0x69, 0x2f, 0x2e, 0xa4, 0x0c,
    ];
    const ED25519_PUBKEY: &[u8] = &[
        0xeb, 0x41, 0x41, 0xcd, 0xcf, 0x61, 0xde, 0x82, 0xb4, 0x36, 0x9e, 0x60, 0xb8, 0x2b, 0x74, 0xad, 0x2c, 0x7a,
        0x21, 0xc6, 0x19, 0xb9, 0xd4, 0xa0, 0x6c, 0xcd, 0x76, 0x9e, 0x66, 0xa9, 0x54, 0xe6,
    ];
    const ED25519_SIG_HELLO: &[u8] = &[
        0xc4, 0xdb, 0xc1, 0x58, 0x95, 0x22, 0x3c, 0xe9, 0xe2, 0xa1, 0x03, 0xdf, 0x00, 0xf0, 0x9b, 0x25, 0x1b, 0x56,
        0x9c, 0xb5, 0x2c, 0x13, 0x0d, 0x01, 0x64, 0xfb, 0x73, 0x30, 0x30, 0xdf, 0x6a, 0x4a, 0x17, 0x79, 0x28, 0xee,
        0x98, 0x5f, 0x70, 0x8a, 0xf3, 0x4f, 0x26, 0xd3, 0x2f, 0x7c, 0xa5, 0xc6, 0x40, 0x61, 0x8f, 0x26, 0xf9, 0xb7,
        0x15, 0xd9, 0x28, 0xf6, 0x6b, 0x00, 0xc2, 0x8c, 0x68, 0x08,
    ];
    const MSG: &[u8] = b"Hello, Ed25519!";

    fn bytes_value(bytes: &[u8]) -> RuntimeValue {
        unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
    }

    #[test]
    fn ed25519_sign_matches_pkcs8_v1_fixture_signature() {
        let sig = rt_ed25519_sign(bytes_value(ED25519_PKCS8_V1), bytes_value(MSG));
        let len = crate::value::collections::rt_string_len(sig);
        assert_eq!(len, 64);
        let ptr = crate::value::collections::rt_string_data(sig);
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
        assert_eq!(bytes, ED25519_SIG_HELLO);
        let key = UnparsedPublicKey::new(&ED25519, ED25519_PUBKEY);
        key.verify(MSG, bytes).expect("fixture signature should verify");
    }

    #[test]
    fn ed25519_checked_verify_matches_simple_argument_order() {
        assert_eq!(
            rt_ed25519_verify_checked(
                bytes_value(MSG),
                bytes_value(ED25519_PUBKEY),
                bytes_value(ED25519_SIG_HELLO),
            ),
            1
        );
        assert_eq!(
            rt_ed25519_verify(
                bytes_value(MSG),
                bytes_value(ED25519_PUBKEY),
                bytes_value(ED25519_SIG_HELLO),
            ),
            1
        );
    }

    #[test]
    fn ed25519_checked_verify_rejects_malformed_lengths() {
        assert_eq!(
            rt_ed25519_verify_checked(bytes_value(MSG), bytes_value(&[]), bytes_value(&[])),
            -1
        );
    }

    #[test]
    fn checked_signature_families_reject_non_byte_bridge_values() {
        let nil = RuntimeValue::NIL;
        assert_eq!(rt_rsa_sha256_verify_checked(nil, nil, nil), -1);
        assert_eq!(rt_rsa_sha512_verify_checked(nil, nil, nil), -1);
        assert_eq!(rt_rsa_pss_sha256_verify_checked(nil, nil, nil), -1);
        assert_eq!(rt_rsa_pss_sha384_verify_checked(nil, nil, nil), -1);
        assert_eq!(rt_rsa_pss_sha512_verify_checked(nil, nil, nil), -1);
        assert_eq!(rt_ecdsa_p256_verify_checked(nil, nil, nil), -1);
    }

    #[test]
    fn text_reads_as_its_bytes_and_a_bad_array_is_not_read_as_text() {
        use crate::value::collections::{rt_array_new, rt_array_push, rt_string_new};
        for text in ["", "r", "caf\u{e9}"] {
            let value = unsafe { rt_string_new(text.as_ptr(), text.len() as u64) };
            assert_eq!(runtime_byte_array_to_vec(value), Some(text.as_bytes().to_vec()));
        }
        let bad = rt_array_new(1);
        assert!(rt_array_push(bad, RuntimeValue::from_int(256)));
        assert_eq!(runtime_byte_array_to_vec(bad), None);
        assert_eq!(runtime_byte_array_to_vec(RuntimeValue::from_int(1 << 20)), None);
    }

    #[test]
    fn empty_byte_bridge_remains_valid_but_nil_is_rejected() {
        assert_eq!(runtime_byte_array_to_vec(bytes_value(&[])), Some(Vec::new()));
        assert_eq!(runtime_byte_array_to_vec(RuntimeValue::NIL), None);
    }

    fn checked_sign_status(value: RuntimeValue) -> i64 {
        assert_eq!(crate::value::collections::rt_array_len(value), 2);
        crate::value::collections::rt_array_get(value, 0).as_int()
    }

    #[test]
    fn checked_signing_distinguishes_success_from_bridge_failure() {
        let signed = rt_ed25519_sign_checked(bytes_value(ED25519_PKCS8_V1), bytes_value(MSG));
        assert_eq!(checked_sign_status(signed), 0);
        let payload = crate::value::collections::rt_array_get(signed, 1);
        assert_eq!(crate::value::collections::rt_string_len(payload), 64);

        let nil = RuntimeValue::NIL;
        assert_eq!(checked_sign_status(rt_rsa_sha256_sign_checked(nil, nil)), 1);
        assert_eq!(checked_sign_status(rt_rsa_sha512_sign_checked(nil, nil)), 1);
        assert_eq!(checked_sign_status(rt_ed25519_sign_checked(nil, nil)), 1);
        assert_eq!(checked_sign_status(rt_ecdsa_p256_sign_checked(nil, nil)), 1);
    }

    #[test]
    fn ed25519_sign_seed_and_tls13_ed25519_sign_match_rfc8032_and_reject_mismatched_pubkey() {
        const SEED1: [u8; 32] = [
            0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
            0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19, 0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60,
        ];
        const PK1: [u8; 32] = [
            0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
            0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a,
        ];
        const SIG1: [u8; 64] = [
            0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
            0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
            0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
            0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b,
        ];

        let sig1 = rt_ed25519_sign_seed(bytes_value(&SEED1), bytes_value(&PK1), bytes_value(&[]));
        assert_eq!(runtime_byte_array_to_vec(sig1).as_deref(), Some(SIG1.as_slice()));

        let sig1_tls = rt_tls13_ed25519_sign(bytes_value(&SEED1), bytes_value(&PK1), bytes_value(&[]));
        assert_eq!(runtime_byte_array_to_vec(sig1_tls).as_deref(), Some(SIG1.as_slice()));
        assert_eq!(rt_ed25519_verify_checked(bytes_value(&[]), bytes_value(&PK1), sig1), 1);

        let mut wrong_pk = PK1;
        wrong_pk[0] ^= 0x01;
        let rejected_pk = rt_ed25519_sign_seed(bytes_value(&SEED1), bytes_value(&wrong_pk), bytes_value(&[]));
        assert_eq!(crate::value::collections::rt_array_len(rejected_pk), 0);

        let rejected_len = rt_ed25519_sign_seed(bytes_value(&SEED1[..31]), bytes_value(&PK1), bytes_value(&[]));
        assert_eq!(crate::value::collections::rt_array_len(rejected_len), 0);

        let rejected_nil = rt_tls13_ed25519_sign(RuntimeValue::NIL, bytes_value(&PK1), bytes_value(&[]));
        assert_eq!(crate::value::collections::rt_array_len(rejected_nil), 0);
    }
}
