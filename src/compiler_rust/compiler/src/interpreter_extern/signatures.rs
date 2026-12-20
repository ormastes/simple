//! Interpreter-side handlers for signing externs.
//!
//! These mirror `src/compiler_rust/runtime/src/value/ffi/signature.rs` (the
//! native-code SFFI) but return the interpreter's `Value::Array` directly,
//! so `bin/simple test` can execute `it` blocks that call the sign/verify
//! paths without going through `dynamic_sffi` (which marshals all extern
//! returns as `i64` and therefore can't round-trip `[u8]`).
//!
//! # Symbols
//! - `rt_rsa_sha256_sign` / `rt_rsa_sha512_sign`  — RFC 8332 PKCS#1 v1.5
//! - `rt_rsa_sha512_verify`                       — RFC 8332 PKCS#1 v1.5
//! - `rt_ecdsa_p256_sign` / `rt_ecdsa_p256_verify` — RFC 5656 SEC1 fixed r‖s
//!
//! # Error convention (kept in sync with runtime/signature.rs)
//! - Sign: returns `Value::Array(empty)` on any error (malformed PKCS#8,
//!   non-matching key type, ring error). Simple callers check `sig.len() > 0`.
//! - Verify: returns `Value::Int(0)` on mismatch or error; `Value::Int(1)` on OK.

use crate::error::CompileError;
use crate::value::Value;
use ring::rand::SystemRandom;
use ring::signature::{
    EcdsaKeyPair, KeyPair, RsaKeyPair, UnparsedPublicKey, ECDSA_P256_SHA256_FIXED, ECDSA_P256_SHA256_FIXED_SIGNING,
    ED25519, RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_2048_8192_SHA512, RSA_PKCS1_SHA256, RSA_PKCS1_SHA512,
    RSA_PSS_2048_8192_SHA256, RSA_PSS_2048_8192_SHA384, RSA_PSS_2048_8192_SHA512,
};
use std::sync::Arc;
use zeroize::Zeroize;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Extract a `Vec<u8>` from a `Value::Array` of numeric byte entries.
/// Mirrors the `rt_sha1_write` byte-extraction pattern: `i as u8` truncates
/// to the low 8 bits so signed-wraparound byte values (e.g. i64(-128) for
/// 0x80) round-trip correctly. Typed byte literals arrive as `Value::UInt`,
/// and must not be dropped from SFFI byte arrays.
fn extract_bytes(args: &[Value], index: usize) -> Option<Vec<u8>> {
    args.get(index)?.try_array_bytes()
}

/// Wrap raw bytes in the packed `Value::ByteArray` byte-sequence shape
/// (69bd3215708 "perf: optimize compiler loader and packed byte paths"), which
/// Simple code still sees as a genuine `[u8]`.
fn bytes_to_value(bytes: &[u8]) -> Value {
    Value::byte_array(bytes.to_vec())
}

fn bytes_to_value_with_first_u8(bytes: &[u8]) -> Value {
    Value::byte_array(bytes.to_vec())
}

fn empty_bytes() -> Value {
    Value::byte_array(Vec::new())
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
// RSA sign
// ---------------------------------------------------------------------------

fn checked_sign_value(result: Result<Value, i64>) -> Value {
    match result {
        Ok(payload) => Value::array(vec![Value::Int(0), payload]),
        Err(status) => Value::array(vec![Value::Int(status), Value::Nil]),
    }
}

fn rsa_sign_bytes(args: &[Value], enc: &'static dyn ring::signature::RsaEncoding) -> Result<Vec<u8>, i64> {
    let Some(pkcs8) = extract_bytes(args, 0) else {
        return Err(1);
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Err(1);
    };
    let Ok(keypair) = RsaKeyPair::from_pkcs8(&pkcs8) else {
        return Err(2);
    };
    let rng = SystemRandom::new();
    let mut sig = vec![0u8; keypair.public().modulus_len()];
    if keypair.sign(enc, &rng, &msg, &mut sig).is_err() {
        return Err(3);
    }
    Ok(sig)
}

fn rsa_sign_impl(args: &[Value], enc: &'static dyn ring::signature::RsaEncoding) -> Result<Value, CompileError> {
    Ok(match rsa_sign_bytes(args, enc) {
        Ok(signature) => bytes_to_value(&signature),
        Err(_) => empty_bytes(),
    })
}

/// `rt_rsa_sha256_sign(pkcs8: [u8], message: [u8]) -> [u8]`
pub fn rt_rsa_sha256_sign(args: &[Value]) -> Result<Value, CompileError> {
    rsa_sign_impl(args, &RSA_PKCS1_SHA256)
}

pub fn rt_rsa_sha256_sign_checked(args: &[Value]) -> Result<Value, CompileError> {
    Ok(checked_sign_value(
        rsa_sign_bytes(args, &RSA_PKCS1_SHA256).map(|signature| bytes_to_value(&signature)),
    ))
}

/// `rt_rsa_sha512_sign(pkcs8: [u8], message: [u8]) -> [u8]`
pub fn rt_rsa_sha512_sign(args: &[Value]) -> Result<Value, CompileError> {
    rsa_sign_impl(args, &RSA_PKCS1_SHA512)
}

pub fn rt_rsa_sha512_sign_checked(args: &[Value]) -> Result<Value, CompileError> {
    Ok(checked_sign_value(
        rsa_sign_bytes(args, &RSA_PKCS1_SHA512).map(|signature| bytes_to_value(&signature)),
    ))
}

// ---------------------------------------------------------------------------
// RSA verify
// ---------------------------------------------------------------------------

fn rsa_verify_checked_impl(
    args: &[Value],
    algorithm: &'static dyn ring::signature::VerificationAlgorithm,
    accept_spki_directly: bool,
) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(-1));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(-1));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(-1));
    };
    if accept_spki_directly {
        let key = UnparsedPublicKey::new(algorithm, &pk);
        if key.verify(&msg, &sig).is_ok() {
            return Ok(Value::Int(1));
        }
    }
    let Some(pkcs1) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(-1));
    };
    let key = UnparsedPublicKey::new(algorithm, pkcs1);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

/// `rt_rsa_sha256_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_rsa_sha256_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(pk) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&RSA_PKCS1_2048_8192_SHA256, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_rsa_sha256_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    rsa_verify_checked_impl(args, &RSA_PKCS1_2048_8192_SHA256, false)
}

/// `rt_rsa_sha512_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_rsa_sha512_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(pk) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&RSA_PKCS1_2048_8192_SHA512, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_rsa_sha512_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    rsa_verify_checked_impl(args, &RSA_PKCS1_2048_8192_SHA512, false)
}

// ---------------------------------------------------------------------------
// RSA-PSS verify
// ---------------------------------------------------------------------------

/// `rt_rsa_pss_sha256_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_rsa_pss_sha256_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, &pk);
    if spki_key.verify(&msg, &sig).is_ok() {
        return Ok(Value::Int(1));
    }
    let Some(pkcs1) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, pkcs1);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_rsa_pss_sha256_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    rsa_verify_checked_impl(args, &RSA_PSS_2048_8192_SHA256, true)
}

/// `rt_rsa_pss_sha384_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_rsa_pss_sha384_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA384, &pk);
    if spki_key.verify(&msg, &sig).is_ok() {
        return Ok(Value::Int(1));
    }
    let Some(pkcs1) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA384, pkcs1);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_rsa_pss_sha384_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    rsa_verify_checked_impl(args, &RSA_PSS_2048_8192_SHA384, true)
}

/// `rt_rsa_pss_sha512_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_rsa_pss_sha512_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let spki_key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA512, &pk);
    if spki_key.verify(&msg, &sig).is_ok() {
        return Ok(Value::Int(1));
    }
    let Some(pkcs1) = normalize_rsa_public_key(&pk) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA512, pkcs1);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_rsa_pss_sha512_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    rsa_verify_checked_impl(args, &RSA_PSS_2048_8192_SHA512, true)
}

// ---------------------------------------------------------------------------
// Ed25519 verify
// ---------------------------------------------------------------------------

/// `rt_ed25519_verify(message: [u8], pubkey: [u8], signature: [u8]) -> i64`
pub fn rt_ed25519_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(msg) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(pk) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&ED25519, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_ed25519_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    let Some(msg) = extract_bytes(args, 0) else {
        return Ok(Value::Int(-1));
    };
    let Some(pk) = extract_bytes(args, 1) else {
        return Ok(Value::Int(-1));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(-1));
    };
    if pk.len() != 32 || sig.len() != 64 {
        return Ok(Value::Int(-1));
    }
    let key = UnparsedPublicKey::new(&ED25519, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

// ---------------------------------------------------------------------------
// Ed25519 sign
// ---------------------------------------------------------------------------

/// `rt_ed25519_sign(pkcs8: [u8], message: [u8]) -> [u8]` (64-byte signature)
pub fn rt_ed25519_sign(args: &[Value]) -> Result<Value, CompileError> {
    Ok(match ed25519_sign_value(args) {
        Ok(signature) => signature,
        Err(_) => empty_bytes(),
    })
}

fn ed25519_sign_value(args: &[Value]) -> Result<Value, i64> {
    let Some(pkcs8) = extract_bytes(args, 0) else {
        return Err(1);
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Err(1);
    };
    let Some(seed) = ed25519_pkcs8_v1_seed(&pkcs8) else {
        return Err(2);
    };
    let keypair = match ring::signature::Ed25519KeyPair::from_seed_unchecked(seed) {
        Ok(kp) => kp,
        Err(_) => return Err(2),
    };
    let sig = keypair.sign(&msg);
    Ok(bytes_to_value(sig.as_ref()))
}

pub fn rt_ed25519_sign_checked(args: &[Value]) -> Result<Value, CompileError> {
    Ok(checked_sign_value(ed25519_sign_value(args)))
}

/// `rt_ed25519_sign_seed(seed: [u8], pubkey: [u8], message: [u8]) -> [u8]`
/// Validates exact 32-byte RFC 8032 seed and matching 32-byte public key,
/// zeroizes the copied seed buffer, and returns empty `[u8]` on any failure.
pub fn rt_ed25519_sign_seed(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Ok(empty_bytes());
    }
    let Some(mut seed) = extract_bytes(args, 0) else {
        return Ok(empty_bytes());
    };
    let Some(pubkey) = extract_bytes(args, 1) else {
        seed.zeroize();
        return Ok(empty_bytes());
    };
    let Some(msg) = extract_bytes(args, 2) else {
        seed.zeroize();
        return Ok(empty_bytes());
    };
    if seed.len() != 32 || pubkey.len() != 32 {
        seed.zeroize();
        return Ok(empty_bytes());
    }
    let keypair = ring::signature::Ed25519KeyPair::from_seed_and_public_key(&seed, &pubkey);
    seed.zeroize();
    let Ok(keypair) = keypair else {
        return Ok(empty_bytes());
    };
    let sig = keypair.sign(&msg);
    Ok(bytes_to_value(sig.as_ref()))
}

/// `rt_tls13_ed25519_sign(seed: [u8], pubkey: [u8], message: [u8]) -> [u8]`
pub fn rt_tls13_ed25519_sign(args: &[Value]) -> Result<Value, CompileError> {
    rt_ed25519_sign_seed(args)
}

// ---------------------------------------------------------------------------
// ECDSA P-256 sign / verify (fixed-width r‖s on the SFFI boundary)
// ---------------------------------------------------------------------------

/// `rt_ecdsa_p256_sign(pkcs8: [u8], message: [u8]) -> [u8]` (64-byte r‖s)
pub fn rt_ecdsa_p256_sign(args: &[Value]) -> Result<Value, CompileError> {
    Ok(match ecdsa_p256_sign_value(args) {
        Ok(signature) => signature,
        Err(_) => empty_bytes(),
    })
}

fn ecdsa_p256_sign_value(args: &[Value]) -> Result<Value, i64> {
    let Some(pkcs8) = extract_bytes(args, 0) else {
        return Err(1);
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Err(1);
    };
    let rng = SystemRandom::new();
    let Ok(keypair) = EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &pkcs8, &rng) else {
        return Err(2);
    };
    let Ok(sig) = keypair.sign(&rng, &msg) else {
        return Err(3);
    };
    Ok(bytes_to_value(sig.as_ref()))
}

pub fn rt_ecdsa_p256_sign_checked(args: &[Value]) -> Result<Value, CompileError> {
    Ok(checked_sign_value(ecdsa_p256_sign_value(args)))
}

/// `rt_ecdsa_p256_verify(spki: [u8], message: [u8], signature: [u8]) -> i64`
pub fn rt_ecdsa_p256_verify(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(0));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(0));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(0));
    };
    let key = UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
}

pub fn rt_ecdsa_p256_verify_checked(args: &[Value]) -> Result<Value, CompileError> {
    let Some(pk) = extract_bytes(args, 0) else {
        return Ok(Value::Int(-1));
    };
    let Some(msg) = extract_bytes(args, 1) else {
        return Ok(Value::Int(-1));
    };
    let Some(sig) = extract_bytes(args, 2) else {
        return Ok(Value::Int(-1));
    };
    if sig.len() != 64 {
        return Ok(Value::Int(-1));
    }
    let key = UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, pk);
    Ok(Value::Int(if key.verify(&msg, &sig).is_ok() { 1 } else { 0 }))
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

    #[test]
    fn ed25519_sign_matches_pkcs8_v1_fixture_signature() {
        let args = [bytes_to_value(ED25519_PKCS8_V1), bytes_to_value(MSG)];
        let result = rt_ed25519_sign(&args).expect("signing should not error");
        // Read the byte SEQUENCE, not one container variant: since
        // 69bd3215708 ("perf: optimize compiler loader and packed byte paths")
        // byte-producing externs return the packed `Value::ByteArray` rather
        // than `Value::Array(Vec<Value::Int>)`. `try_array_bytes` is the
        // representation-agnostic accessor the extern boundary itself uses,
        // so this stays an exact-bytes assertion.
        let sig: Vec<u8> = result
            .try_array_bytes()
            .unwrap_or_else(|| panic!("unexpected result: {result:?}"));
        assert_eq!(sig, ED25519_SIG_HELLO);
        let key = UnparsedPublicKey::new(&ED25519, ED25519_PUBKEY);
        key.verify(MSG, &sig).expect("fixture signature should verify");
    }

    #[test]
    fn ed25519_sign_preserves_u8_literals_in_message_arrays() {
        let args = [bytes_to_value(ED25519_PKCS8_V1), bytes_to_value_with_first_u8(MSG)];
        let result = rt_ed25519_sign(&args).expect("signing should not error");
        // Same packed-byte contract as above (69bd3215708).
        let sig: Vec<u8> = result
            .try_array_bytes()
            .unwrap_or_else(|| panic!("unexpected result: {result:?}"));
        assert_eq!(sig, ED25519_SIG_HELLO);
    }

    #[test]
    fn checked_signature_families_reject_non_byte_bridge_values() {
        let args = [Value::Nil, Value::Nil, Value::Nil];
        let checked = [
            rt_rsa_sha256_verify_checked(&args),
            rt_rsa_sha512_verify_checked(&args),
            rt_rsa_pss_sha256_verify_checked(&args),
            rt_rsa_pss_sha384_verify_checked(&args),
            rt_rsa_pss_sha512_verify_checked(&args),
            rt_ecdsa_p256_verify_checked(&args),
        ];
        for result in checked {
            assert!(matches!(result, Ok(Value::Int(-1))));
        }
    }

    #[test]
    fn checked_signing_distinguishes_success_from_bridge_failure() {
        let signed = rt_ed25519_sign_checked(&[bytes_to_value(ED25519_PKCS8_V1), bytes_to_value(MSG)])
            .expect("checked signing should not raise an interpreter error");
        // P0 seed_checked_sign_array_arc_mismatch_2026-08-22: the checked pair
        // must be a genuinely owned `Value::Array` (Arc-backed storage), exactly
        // `[status, payload]` long, with the payload round-tripping the exact
        // signature bytes.
        let Value::Array(pair) = signed else {
            panic!("expected checked pair")
        };
        assert_eq!(pair.len(), 2);
        assert!(matches!(pair.first(), Some(Value::Int(0))));
        let payload_bytes = pair[1]
            .try_array_bytes()
            .unwrap_or_else(|| panic!("payload must be a byte array, got {:?}", pair[1]));
        assert_eq!(payload_bytes, ED25519_SIG_HELLO);
        UnparsedPublicKey::new(&ED25519, ED25519_PUBKEY)
            .verify(MSG, &payload_bytes)
            .expect("checked payload must be the verifiable fixture signature");

        // Missing bridge args -> Err(1); a well-formed key of the wrong family
        // -> Err(2). Both failure shapes must still be owned 2-element
        // `[status, Nil]` pairs.
        let malformed = [Value::Nil, Value::Nil];
        for result in [
            rt_rsa_sha256_sign_checked(&malformed),
            rt_rsa_sha512_sign_checked(&malformed),
            rt_ed25519_sign_checked(&malformed),
            rt_ecdsa_p256_sign_checked(&malformed),
        ] {
            let Value::Array(pair) = result.expect("checked signer should return a status") else {
                panic!("expected checked pair")
            };
            assert_eq!(pair.len(), 2);
            assert!(matches!(pair.first(), Some(Value::Int(1))));
            assert!(matches!(pair.get(1), Some(Value::Nil)));
        }

        let wrong_family = [bytes_to_value(ED25519_PKCS8_V1), bytes_to_value(MSG)];
        for result in [
            rt_rsa_sha256_sign_checked(&wrong_family),
            rt_rsa_sha512_sign_checked(&wrong_family),
            rt_ecdsa_p256_sign_checked(&wrong_family),
        ] {
            let Value::Array(pair) = result.expect("checked signer should return a status") else {
                panic!("expected checked pair")
            };
            assert_eq!(pair.len(), 2);
            assert!(matches!(pair.first(), Some(Value::Int(2))));
            assert!(matches!(pair.get(1), Some(Value::Nil)));
        }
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

        let args = [bytes_to_value(&SEED1), bytes_to_value(&PK1), bytes_to_value(&[])];
        let sig_a = rt_ed25519_sign_seed(&args).unwrap().try_array_bytes().unwrap();
        let sig_b = rt_tls13_ed25519_sign(&args).unwrap().try_array_bytes().unwrap();
        assert_eq!(sig_a.as_slice(), &SIG1);
        assert_eq!(sig_b.as_slice(), &SIG1);

        let mut bad_pk = PK1;
        bad_pk[0] ^= 0x01;
        let bad_args = [bytes_to_value(&SEED1), bytes_to_value(&bad_pk), bytes_to_value(&[])];
        assert!(rt_ed25519_sign_seed(&bad_args).unwrap().try_array_bytes().unwrap().is_empty());
        assert!(rt_tls13_ed25519_sign(&[bytes_to_value(&SEED1[..31]), bytes_to_value(&PK1), bytes_to_value(&[])])
            .unwrap()
            .try_array_bytes()
            .unwrap()
            .is_empty());
    }
}
