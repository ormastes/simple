//! SIMD capability extern functions for interpreter mode.
//!
//! These bridge `std.simd` host-profile queries directly to the Rust runtime
//! so interpreter-mode specs can exercise the same public APIs as compiled code.

use crate::error::CompileError;
use crate::value::Value;
use crate::value_bridge::{runtime_to_value, value_to_runtime};
use simple_runtime::value::aes::{
    aes128_decrypt_one_block, aes128_encrypt_one_block, aes128_gcm_decrypt_bytes, aes128_gcm_encrypt_bytes,
    aes256_encrypt_one_block, aes256_gcm_decrypt_bytes, aes256_gcm_encrypt_bytes, decrypt_block_with_expanded_bytes,
    encrypt_block_with_expanded_bytes, rt_aes_rcon as sffi_aes_rcon, rt_aes_sbox as sffi_aes_sbox,
    ssh_aes256_gcm_decrypt_packet_outcome, AesGcmDecryptOutcome, SshAesGcmDecryptOutcome,
};
use simple_runtime::value::simd::{
    rt_simd_detect_profile as sffi_detect_profile, rt_simd_has_avx as sffi_has_avx, rt_simd_has_avx2 as sffi_has_avx2,
    rt_simd_has_neon as sffi_has_neon, rt_simd_has_rvv as sffi_has_rvv, rt_simd_has_sse as sffi_has_sse,
    rt_simd_profile_name as sffi_profile_name,
};
use simple_runtime::value::simd_aes_ops::{
    aes_round_last_u8x16 as sffi_aes_round_last_u8x16, aes_round_u8x16 as sffi_aes_round_u8x16,
};
use simple_runtime::value::db_accel_bitmap_ops::{
    bitmap_and_words as sffi_bitmap_and_words, bitmap_or_words as sffi_bitmap_or_words,
};
use simple_runtime::value::engine2d_simd_ops::{
    copy_row_u32 as sffi_copy_row_u32, engine2d_simd_row_hits as sffi_engine2d_simd_row_hits,
    engine2d_simd_row_reset as sffi_engine2d_simd_row_reset, fill_row_u32 as sffi_fill_row_u32,
    gradient_ramp_span as sffi_gradient_ramp_span, scale_bilinear_row as sffi_scale_bilinear_row,
    scale_nearest_row as sffi_scale_nearest_row,
};
use simple_runtime::value::mlkem_simd_ops::{
    mlkem_ntt_simd_batch_slice as sffi_mlkem_ntt_simd_batch_slice,
    rt_mlkem_ntt_simd_backend as sffi_mlkem_ntt_simd_backend, rt_mlkem_ntt_simd_hits as sffi_mlkem_ntt_simd_hits,
    rt_mlkem_ntt_simd_observed_rvv_vlen_bits as sffi_mlkem_ntt_simd_observed_rvv_vlen_bits,
    rt_mlkem_ntt_simd_reset as sffi_mlkem_ntt_simd_reset,
};
use simple_runtime::value::simd_byte_ops::{add_u8x16 as sffi_add_u8x16, xor_u8x16 as sffi_xor_u8x16};
use simple_runtime::value::simd_clmul_ops::{
    clmul_hi_u64 as sffi_clmul_hi_u64, clmul_lo_u64 as sffi_clmul_lo_u64, xor_u64x2 as sffi_xor_u64x2,
};
use simple_runtime::value::simd_int_ops::{
    add_i32x4 as sffi_add_i32x4, add_i32x8 as sffi_add_i32x8, and_i32x4 as sffi_and_i32x4, and_i32x8 as sffi_and_i32x8,
    mul_i32x4 as sffi_mul_i32x4, mul_i32x8 as sffi_mul_i32x8, or_i32x4 as sffi_or_i32x4, or_i32x8 as sffi_or_i32x8,
    shl_i32x4 as sffi_shl_i32x4, shl_i32x8 as sffi_shl_i32x8, shr_i32x4 as sffi_shr_i32x4, shr_i32x8 as sffi_shr_i32x8,
    sub_i32x4 as sffi_sub_i32x4, sub_i32x8 as sffi_sub_i32x8, xor_i32x4 as sffi_xor_i32x4, xor_i32x8 as sffi_xor_i32x8,
};
use simple_runtime::value::{rt_text_count_codepoints as sffi_text_count_codepoints};
use std::collections::HashMap;
use std::sync::{Arc, LazyLock, Mutex};

fn expect_no_args(name: &str, args: &[Value]) -> Result<(), CompileError> {
    if args.is_empty() {
        Ok(())
    } else {
        Err(CompileError::runtime(format!("{name} expects 0 arguments")))
    }
}

fn expect_byte_array(name: &str, value: &Value) -> Result<Vec<u8>, CompileError> {
    value
        .try_array_bytes()
        .ok_or_else(|| CompileError::runtime(format!("{name} expects an array of byte values")))
}

fn utf8_sequence_len(byte: u8) -> Option<usize> {
    if byte < 0x80 {
        Some(1)
    } else if byte < 0xC0 {
        None
    } else if byte < 0xE0 {
        Some(2)
    } else if byte < 0xF0 {
        Some(3)
    } else if byte < 0xF8 {
        Some(4)
    } else {
        None
    }
}

fn count_utf8_codepoints(bytes: &[u8]) -> i64 {
    let mut count = 0i64;
    let mut idx = 0usize;
    while idx < bytes.len() {
        idx += utf8_sequence_len(bytes[idx]).unwrap_or(1);
        count += 1;
    }
    count
}

pub fn rt_simd_has_sse(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_has_sse", args)?;
    Ok(Value::Bool(sffi_has_sse()))
}

pub fn rt_simd_has_avx(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_has_avx", args)?;
    Ok(Value::Bool(sffi_has_avx()))
}

pub fn rt_simd_has_avx2(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_has_avx2", args)?;
    Ok(Value::Bool(sffi_has_avx2()))
}

pub fn rt_simd_has_neon(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_has_neon", args)?;
    Ok(Value::Bool(sffi_has_neon()))
}

pub fn rt_simd_has_rvv(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_has_rvv", args)?;
    Ok(Value::Bool(sffi_has_rvv()))
}

pub fn rt_simd_detect_profile(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_detect_profile", args)?;
    Ok(Value::Int(sffi_detect_profile()))
}

pub fn rt_simd_profile_name(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_profile_name", args)?;
    Ok(runtime_to_value(sffi_profile_name()))
}

pub fn rt_utf8_count_codepoints(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_utf8_count_codepoints expects 1 argument".to_string(),
        ));
    }
    let bytes = expect_byte_array("rt_utf8_count_codepoints", &args[0])?;
    Ok(Value::Int(count_utf8_codepoints(&bytes)))
}

pub fn rt_utf8_validate(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_utf8_validate expects 1 argument".to_string()));
    }
    let bytes = expect_byte_array("rt_utf8_validate", &args[0])?;
    Ok(Value::Bool(std::str::from_utf8(&bytes).is_ok()))
}

pub fn rt_utf8_find_invalid(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_utf8_find_invalid expects 1 argument".to_string(),
        ));
    }
    let bytes = expect_byte_array("rt_utf8_find_invalid", &args[0])?;
    Ok(Value::Int(match std::str::from_utf8(&bytes) {
        Ok(_) => -1,
        Err(err) => err.valid_up_to() as i64,
    }))
}

pub fn rt_text_count_codepoints(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_count_codepoints expects 1 argument".to_string(),
        ));
    }
    Ok(Value::Int(sffi_text_count_codepoints(value_to_runtime(&args[0]))))
}

pub fn rt_aes_encrypt_block_with_expanded(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_aes_encrypt_block_with_expanded expects 3 arguments".to_string(),
        ));
    }

    let block = expect_byte_array("rt_aes_encrypt_block_with_expanded", &args[0])?;
    let expanded = expect_byte_array("rt_aes_encrypt_block_with_expanded", &args[1])?;
    let rounds = match args.get(2) {
        Some(Value::Int(rounds)) => *rounds,
        _ => {
            return Err(CompileError::runtime(
                "rt_aes_encrypt_block_with_expanded expects integer rounds".to_string(),
            ))
        }
    };
    let output = encrypt_block_with_expanded_bytes(&block, &expanded, rounds).unwrap_or([0; 16]);
    Ok(Value::array(
        output.into_iter().map(|byte| Value::Int(byte as i64)).collect::<Vec<Value>>(),
    ))
}

pub fn rt_aes_decrypt_block_with_expanded(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_aes_decrypt_block_with_expanded expects 3 arguments".to_string(),
        ));
    }

    let block = expect_byte_array("rt_aes_decrypt_block_with_expanded", &args[0])?;
    let expanded = expect_byte_array("rt_aes_decrypt_block_with_expanded", &args[1])?;
    let rounds = match args.get(2) {
        Some(Value::Int(rounds)) => *rounds,
        _ => {
            return Err(CompileError::runtime(
                "rt_aes_decrypt_block_with_expanded expects integer rounds".to_string(),
            ))
        }
    };
    let output = decrypt_block_with_expanded_bytes(&block, &expanded, rounds).unwrap_or([0; 16]);
    Ok(Value::array(
        output.into_iter().map(|byte| Value::Int(byte as i64)).collect::<Vec<Value>>(),
    ))
}

// ============================================================================
// AES-128 helper externs (FIPS 197 + NIST SP 800-38D)
// ============================================================================

pub fn rt_aes_sbox(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_aes_sbox expects 1 argument".to_string()));
    }
    match &args[0] {
        Value::Int(i) => Ok(Value::Int(sffi_aes_sbox(*i))),
        _ => Err(CompileError::runtime(
            "rt_aes_sbox expects an integer index".to_string(),
        )),
    }
}

pub fn rt_aes_rcon(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_aes_rcon expects 1 argument".to_string()));
    }
    match &args[0] {
        Value::Int(i) => Ok(Value::Int(sffi_aes_rcon(*i))),
        _ => Err(CompileError::runtime(
            "rt_aes_rcon expects an integer index".to_string(),
        )),
    }
}

// rt_aes128_encrypt_block_into(key: [u8], block: [u8], out: [u8]) -> i64
//
// Returns 0 on success, 1 on bad input. NOTE: in interpreter mode the runtime
// `Value::Array` is `Arc<Vec<Value>>`; the args we receive are clones of the
// caller's Arc, so mutation of `out` does NOT propagate back to the caller.
// This matches the AES-128-GCM caller's design (it's an unused fallback path
// when rt_tls13_aes128_gcm_encrypt returns non-empty). Compile-mode (raw SFFI
// pointer) does mutate the caller's array in place via rt_array_set.
pub fn rt_aes128_encrypt_block_into(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_aes128_encrypt_block_into expects 3 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_aes128_encrypt_block_into", &args[0])?;
    let block = expect_byte_array("rt_aes128_encrypt_block_into", &args[1])?;
    // Validate `out` is a byte array of correct length without keeping a Vec copy.
    let _out = expect_byte_array("rt_aes128_encrypt_block_into", &args[2])?;
    if key.len() != 16 || block.len() != 16 {
        return Ok(Value::Int(1));
    }
    if aes128_encrypt_one_block(&key, &block).is_some() {
        Ok(Value::Int(0))
    } else {
        Ok(Value::Int(1))
    }
}

// rt_aes128_encrypt_block_pure(key: [u8] (16B), block: [u8] (16B)) -> [u8]
// Pure-functional companion to rt_aes128_encrypt_block_into. Returns the 16-byte
// cipher as a fresh Value::array (interpreter mode); compile-mode form lives
// at src/compiler_rust/runtime/src/value/aes.rs:rt_aes128_encrypt_block_pure.
// Bug: doc/08_tracking/bug/rt_aes_encrypt_block_into_interpreter_arc_2026-05-02.md
pub fn rt_aes128_encrypt_block_pure(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_aes128_encrypt_block_pure expects 2 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_aes128_encrypt_block_pure", &args[0])?;
    let block = expect_byte_array("rt_aes128_encrypt_block_pure", &args[1])?;
    if key.len() != 16 || block.len() != 16 {
        return Err(CompileError::runtime(
            "rt_aes128_encrypt_block_pure requires a 16-byte key and block".to_string(),
        ));
    }
    let cipher = aes128_encrypt_one_block(&key, &block)
        .ok_or_else(|| CompileError::runtime("rt_aes128_encrypt_block_pure rejected its inputs".to_string()))?;
    Ok(Value::byte_array(cipher.to_vec()))
}

pub fn rt_aes128_decrypt_block_pure(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_aes128_decrypt_block_pure expects 2 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_aes128_decrypt_block_pure", &args[0])?;
    let block = expect_byte_array("rt_aes128_decrypt_block_pure", &args[1])?;
    let plain = aes128_decrypt_one_block(&key, &block).ok_or_else(|| {
        CompileError::runtime("rt_aes128_decrypt_block_pure requires a 16-byte key and block".to_string())
    })?;
    Ok(Value::byte_array(plain.to_vec()))
}

// rt_tls13_aes128_gcm_encrypt(key: [u8], nonce: [u8], plaintext: [u8], aad: [u8]) -> [u8]
// AES-128-GCM AEAD encrypt. Returns ciphertext || 16-byte tag, or empty array on error.
pub fn rt_tls13_aes128_gcm_encrypt(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_tls13_aes128_gcm_encrypt expects 4 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_tls13_aes128_gcm_encrypt", &args[0])?;
    let nonce = expect_byte_array("rt_tls13_aes128_gcm_encrypt", &args[1])?;
    let plaintext = expect_byte_array("rt_tls13_aes128_gcm_encrypt", &args[2])?;
    let aad = expect_byte_array("rt_tls13_aes128_gcm_encrypt", &args[3])?;
    let result = aes128_gcm_encrypt_bytes(&key, &nonce, &plaintext, &aad)
        .ok_or_else(|| CompileError::runtime("rt_tls13_aes128_gcm_encrypt rejected its inputs".to_string()))?;
    Ok(Value::array(
        result.into_iter().map(|byte| Value::Int(byte as i64)).collect::<Vec<Value>>(),
    ))
}

// rt_aes256_encrypt_block_into(key: [u8] (32B), block: [u8] (16B), out: [u8]) -> i64
// Returns 0 on success, 1 on bad input. Same Arc-clone caveat as AES-128.
pub fn rt_aes256_encrypt_block_into(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_aes256_encrypt_block_into expects 3 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_aes256_encrypt_block_into", &args[0])?;
    let block = expect_byte_array("rt_aes256_encrypt_block_into", &args[1])?;
    let _out = expect_byte_array("rt_aes256_encrypt_block_into", &args[2])?;
    if key.len() != 32 || block.len() != 16 {
        return Ok(Value::Int(1));
    }
    if aes256_encrypt_one_block(&key, &block).is_some() {
        Ok(Value::Int(0))
    } else {
        Ok(Value::Int(1))
    }
}

// rt_aes256_encrypt_block_pure(key: [u8] (32B), block: [u8] (16B)) -> [u8]
// Pure-functional companion to rt_aes256_encrypt_block_into. Returns the 16-byte
// cipher as a fresh Value::array. See rt_aes128_encrypt_block_pure above.
pub fn rt_aes256_encrypt_block_pure(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_aes256_encrypt_block_pure expects 2 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_aes256_encrypt_block_pure", &args[0])?;
    let block = expect_byte_array("rt_aes256_encrypt_block_pure", &args[1])?;
    if key.len() != 32 || block.len() != 16 {
        return Err(CompileError::runtime(
            "rt_aes256_encrypt_block_pure requires a 32-byte key and 16-byte block".to_string(),
        ));
    }
    let cipher = aes256_encrypt_one_block(&key, &block)
        .ok_or_else(|| CompileError::runtime("rt_aes256_encrypt_block_pure rejected its inputs".to_string()))?;
    Ok(Value::byte_array(cipher.to_vec()))
}

// rt_tls13_aes256_gcm_encrypt(key: [u8] (32B), nonce: [u8] (12B), plaintext: [u8], aad: [u8]) -> [u8]
// AES-256-GCM AEAD encrypt for TLS_AES_256_GCM_SHA384. Returns ciphertext || 16-byte tag.
pub fn rt_tls13_aes256_gcm_encrypt(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_tls13_aes256_gcm_encrypt expects 4 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_tls13_aes256_gcm_encrypt", &args[0])?;
    let nonce = expect_byte_array("rt_tls13_aes256_gcm_encrypt", &args[1])?;
    let plaintext = expect_byte_array("rt_tls13_aes256_gcm_encrypt", &args[2])?;
    let aad = expect_byte_array("rt_tls13_aes256_gcm_encrypt", &args[3])?;
    let result = aes256_gcm_encrypt_bytes(&key, &nonce, &plaintext, &aad)
        .ok_or_else(|| CompileError::runtime("rt_tls13_aes256_gcm_encrypt rejected its inputs".to_string()))?;
    Ok(Value::array(
        result.into_iter().map(|byte| Value::Int(byte as i64)).collect::<Vec<Value>>(),
    ))
}

// rt_tls13_aes128_gcm_decrypt(key, nonce, ciphertext, aad, tag) -> [u8]
// AES-128-GCM AEAD decrypt fast-path. Sidesteps the interpreter Arc-clone
// out-param issue (see history: T21 / aes128_gcm_decrypt_string_to_int).
//
// Status-prefixed encoding (sidesteps "[]" ambiguity for empty plaintext):
//   []          = invalid input (caller falls back to pure-Simple path)
//   [0x00]      = tag mismatch / authentication failure
//   [0x01, ...] = success; the trailing bytes are the recovered plaintext
//                 (which may itself be empty for TC1-style empty PT)
pub fn rt_tls13_aes128_gcm_decrypt(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_tls13_aes128_gcm_decrypt expects 5 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_tls13_aes128_gcm_decrypt", &args[0])?;
    let nonce = expect_byte_array("rt_tls13_aes128_gcm_decrypt", &args[1])?;
    let ciphertext = expect_byte_array("rt_tls13_aes128_gcm_decrypt", &args[2])?;
    let aad = expect_byte_array("rt_tls13_aes128_gcm_decrypt", &args[3])?;
    let tag = expect_byte_array("rt_tls13_aes128_gcm_decrypt", &args[4])?;
    let mut out: Vec<u8>;
    match aes128_gcm_decrypt_bytes(&key, &nonce, &ciphertext, &aad, &tag) {
        AesGcmDecryptOutcome::InvalidInput => {
            return Err(CompileError::runtime(
                "rt_tls13_aes128_gcm_decrypt rejected its inputs".to_string(),
            ));
        }
        AesGcmDecryptOutcome::TagMismatch => out = vec![0x00],
        AesGcmDecryptOutcome::Plaintext(pt) => {
            out = Vec::with_capacity(1 + pt.len());
            out.push(0x01);
            out.extend_from_slice(&pt);
        }
    }
    Ok(Value::byte_array(out))
}

// rt_tls13_aes256_gcm_decrypt(key (32B), nonce (12B), ciphertext, aad, tag (16B)) -> [u8]
// Same status-prefixed encoding as rt_tls13_aes128_gcm_decrypt above.
pub fn rt_tls13_aes256_gcm_decrypt(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_tls13_aes256_gcm_decrypt expects 5 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_tls13_aes256_gcm_decrypt", &args[0])?;
    let nonce = expect_byte_array("rt_tls13_aes256_gcm_decrypt", &args[1])?;
    let ciphertext = expect_byte_array("rt_tls13_aes256_gcm_decrypt", &args[2])?;
    let aad = expect_byte_array("rt_tls13_aes256_gcm_decrypt", &args[3])?;
    let tag = expect_byte_array("rt_tls13_aes256_gcm_decrypt", &args[4])?;
    let mut out: Vec<u8>;
    match aes256_gcm_decrypt_bytes(&key, &nonce, &ciphertext, &aad, &tag) {
        AesGcmDecryptOutcome::InvalidInput => {
            return Err(CompileError::runtime(
                "rt_tls13_aes256_gcm_decrypt rejected its inputs".to_string(),
            ));
        }
        AesGcmDecryptOutcome::TagMismatch => out = vec![0x00],
        AesGcmDecryptOutcome::Plaintext(pt) => {
            out = Vec::with_capacity(1 + pt.len());
            out.push(0x01);
            out.extend_from_slice(&pt);
        }
    }
    Ok(Value::byte_array(out))
}

/// Versioned SSH packet decrypt carrier.  Keep its status values identical to
/// the native Rust export so all execution lanes preserve the same failure
/// categories without a second decrypt or a fabricated empty payload.
pub fn rt_ssh_aes256_gcm_decrypt_packet_v2(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_ssh_aes256_gcm_decrypt_packet_v2 expects 4 arguments".to_string(),
        ));
    }
    let key = expect_byte_array("rt_ssh_aes256_gcm_decrypt_packet_v2", &args[0])?;
    let iv = expect_byte_array("rt_ssh_aes256_gcm_decrypt_packet_v2", &args[1])?;
    let seq = match &args[2] {
        Value::Int(value) => *value,
        Value::UInt { value, .. } => *value as i64,
        _ => {
            return Err(CompileError::runtime(
                "rt_ssh_aes256_gcm_decrypt_packet_v2 expects integer sequence".to_string(),
            ))
        }
    };
    let packet = expect_byte_array("rt_ssh_aes256_gcm_decrypt_packet_v2", &args[3])?;
    let out = match ssh_aes256_gcm_decrypt_packet_outcome(&key, &iv, seq, &packet) {
        SshAesGcmDecryptOutcome::InvalidInput => vec![0x00],
        SshAesGcmDecryptOutcome::AuthenticationFailed => vec![0x01],
        SshAesGcmDecryptOutcome::Plaintext(mut payload) => {
            // The runtime outcome retains its decrypt allocation after
            // compaction, so appending the v2 status needs no payload copy.
            payload.reserve(1);
            payload.push(0x02);
            payload
        }
    };
    Ok(Value::byte_array(out))
}

// ============================================================================
// Phase 1 SIMD int bitwise / shift externs (i32x4 + i32x8).
//
// Vec4i is a Simple record `struct Vec4i { x, y, z, w: i32 }`; Vec8i is
// `struct Vec8i { e0..e7: i32 }`. In interpreter mode they arrive as
// `Value::Object { class, fields }`. We unpack to lane arrays, run the kernel,
// and repack.
// ============================================================================

fn require_i32_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<i32, CompileError> {
    match fields.get(field) {
        Some(Value::Int(n)) => Ok(*n as i32),
        Some(other) => Err(CompileError::runtime(format!(
            "{name}: field {field} must be an integer, got {:?}",
            other
        ))),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

fn require_u32_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<u32, CompileError> {
    match fields.get(field) {
        Some(Value::UInt { value, .. }) => Ok(*value as u32),
        Some(Value::Int(n)) if *n >= 0 => Ok(*n as u32),
        Some(other) => Err(CompileError::runtime(format!(
            "{name}: field {field} must be a u32, got {:?}",
            other
        ))),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

fn require_i64_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<i64, CompileError> {
    match fields.get(field) {
        Some(Value::Int(n)) => Ok(*n),
        Some(Value::UInt { value, .. }) => Ok(*value as i64),
        Some(other) => Err(CompileError::runtime(format!(
            "{name}: field {field} must be an i64, got {:?}",
            other
        ))),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

fn require_f64_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<f64, CompileError> {
    match fields.get(field) {
        Some(Value::Float(n)) => Ok(*n),
        Some(Value::Float32(n)) => Ok(*n as f64),
        Some(Value::Int(n)) => Ok(*n as f64),
        Some(other) => Err(CompileError::runtime(format!(
            "{name}: field {field} must be a float, got {:?}",
            other
        ))),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

fn unpack_vec4u32(name: &str, value: &Value) -> Result<[u32; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4u32" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4u32, got {class}")));
            }
            Ok([
                require_u32_field(name, fields, "x")?,
                require_u32_field(name, fields, "y")?,
                require_u32_field(name, fields, "z")?,
                require_u32_field(name, fields, "w")?,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4u32 Object, got {:?}",
            other
        ))),
    }
}

fn unpack_vec4i64(name: &str, value: &Value) -> Result<[i64; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4i64" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4i64, got {class}")));
            }
            Ok([
                require_i64_field(name, fields, "x")?,
                require_i64_field(name, fields, "y")?,
                require_i64_field(name, fields, "z")?,
                require_i64_field(name, fields, "w")?,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4i64 Object, got {:?}",
            other
        ))),
    }
}

fn unpack_vec4i(name: &str, value: &Value) -> Result<[i32; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4i" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4i, got {class}")));
            }
            Ok([
                require_i32_field(name, fields, "x")?,
                require_i32_field(name, fields, "y")?,
                require_i32_field(name, fields, "z")?,
                require_i32_field(name, fields, "w")?,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4i Object, got {:?}",
            other
        ))),
    }
}

fn unpack_vec4f(name: &str, value: &Value) -> Result<[f32; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4f" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4f, got {class}")));
            }
            Ok([
                require_f64_field(name, fields, "x")? as f32,
                require_f64_field(name, fields, "y")? as f32,
                require_f64_field(name, fields, "z")? as f32,
                require_f64_field(name, fields, "w")? as f32,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4f Object, got {:?}",
            other
        ))),
    }
}

fn unpack_vec4d(name: &str, value: &Value) -> Result<[f64; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4d" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4d, got {class}")));
            }
            Ok([
                require_f64_field(name, fields, "x")?,
                require_f64_field(name, fields, "y")?,
                require_f64_field(name, fields, "z")?,
                require_f64_field(name, fields, "w")?,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4d Object, got {:?}",
            other
        ))),
    }
}

fn pack_vec4u32(lanes: [u32; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    fields.insert(
        "x".to_string(),
        Value::UInt {
            value: lanes[0] as u64,
            width: 32,
        },
    );
    fields.insert(
        "y".to_string(),
        Value::UInt {
            value: lanes[1] as u64,
            width: 32,
        },
    );
    fields.insert(
        "z".to_string(),
        Value::UInt {
            value: lanes[2] as u64,
            width: 32,
        },
    );
    fields.insert(
        "w".to_string(),
        Value::UInt {
            value: lanes[3] as u64,
            width: 32,
        },
    );
    Value::Object {
        class: "Vec4u32".to_string(),
        fields: Arc::new(fields),
    }
}

fn pack_vec4i64(lanes: [i64; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    fields.insert("x".to_string(), Value::Int(lanes[0]));
    fields.insert("y".to_string(), Value::Int(lanes[1]));
    fields.insert("z".to_string(), Value::Int(lanes[2]));
    fields.insert("w".to_string(), Value::Int(lanes[3]));
    Value::Object {
        class: "Vec4i64".to_string(),
        fields: Arc::new(fields),
    }
}

fn pack_vec4i(lanes: [i32; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    fields.insert("x".to_string(), Value::Int(lanes[0] as i64));
    fields.insert("y".to_string(), Value::Int(lanes[1] as i64));
    fields.insert("z".to_string(), Value::Int(lanes[2] as i64));
    fields.insert("w".to_string(), Value::Int(lanes[3] as i64));
    Value::Object {
        class: "Vec4i".to_string(),
        fields: Arc::new(fields),
    }
}

fn pack_vec4f(lanes: [f32; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    fields.insert("x".to_string(), Value::Float(lanes[0] as f64));
    fields.insert("y".to_string(), Value::Float(lanes[1] as f64));
    fields.insert("z".to_string(), Value::Float(lanes[2] as f64));
    fields.insert("w".to_string(), Value::Float(lanes[3] as f64));
    Value::Object {
        class: "Vec4f".to_string(),
        fields: Arc::new(fields),
    }
}

fn pack_vec4d(lanes: [f64; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    fields.insert("x".to_string(), Value::Float(lanes[0]));
    fields.insert("y".to_string(), Value::Float(lanes[1]));
    fields.insert("z".to_string(), Value::Float(lanes[2]));
    fields.insert("w".to_string(), Value::Float(lanes[3]));
    Value::Object {
        class: "Vec4d".to_string(),
        fields: Arc::new(fields),
    }
}

fn unpack_vec8f(name: &str, value: &Value) -> Result<[f32; 8], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec8f" {
                return Err(CompileError::runtime(format!("{name}: expected Vec8f, got {class}")));
            }
            Ok([
                require_f64_field(name, fields, "e0")? as f32,
                require_f64_field(name, fields, "e1")? as f32,
                require_f64_field(name, fields, "e2")? as f32,
                require_f64_field(name, fields, "e3")? as f32,
                require_f64_field(name, fields, "e4")? as f32,
                require_f64_field(name, fields, "e5")? as f32,
                require_f64_field(name, fields, "e6")? as f32,
                require_f64_field(name, fields, "e7")? as f32,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec8f Object, got {:?}",
            other
        ))),
    }
}

fn unpack_vec8i(name: &str, value: &Value) -> Result<[i32; 8], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec8i" {
                return Err(CompileError::runtime(format!("{name}: expected Vec8i, got {class}")));
            }
            Ok([
                require_i32_field(name, fields, "e0")?,
                require_i32_field(name, fields, "e1")?,
                require_i32_field(name, fields, "e2")?,
                require_i32_field(name, fields, "e3")?,
                require_i32_field(name, fields, "e4")?,
                require_i32_field(name, fields, "e5")?,
                require_i32_field(name, fields, "e6")?,
                require_i32_field(name, fields, "e7")?,
            ])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec8i Object, got {:?}",
            other
        ))),
    }
}

fn pack_vec8f(lanes: [f32; 8]) -> Value {
    let mut fields = HashMap::with_capacity(8);
    for (i, lane) in lanes.iter().enumerate() {
        fields.insert(format!("e{}", i), Value::Float(*lane as f64));
    }
    Value::Object {
        class: "Vec8f".to_string(),
        fields: Arc::new(fields),
    }
}

fn pack_vec8i(lanes: [i32; 8]) -> Value {
    let mut fields = HashMap::with_capacity(8);
    for (i, lane) in lanes.iter().enumerate() {
        fields.insert(format!("e{}", i), Value::Int(*lane as i64));
    }
    Value::Object {
        class: "Vec8i".to_string(),
        fields: Arc::new(fields),
    }
}

fn require_int_arg(name: &str, value: &Value) -> Result<i64, CompileError> {
    match value {
        Value::Int(n) => Ok(*n),
        other => Err(CompileError::runtime(format!(
            "{name}: expected integer shift count, got {:?}",
            other
        ))),
    }
}

fn binop_i32x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([i32; 4], [i32; 4]) -> [i32; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4i(name, &args[0])?;
    let b = unpack_vec4i(name, &args[1])?;
    Ok(pack_vec4i(op(a, b)))
}

fn binop_i32x8<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([i32; 8], [i32; 8]) -> [i32; 8],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec8i(name, &args[0])?;
    let b = unpack_vec8i(name, &args[1])?;
    Ok(pack_vec8i(op(a, b)))
}

fn binop_u32x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([u32; 4], [u32; 4]) -> [u32; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4u32(name, &args[0])?;
    let b = unpack_vec4u32(name, &args[1])?;
    Ok(pack_vec4u32(op(a, b)))
}

fn binop_i64x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([i64; 4], [i64; 4]) -> [i64; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4i64(name, &args[0])?;
    let b = unpack_vec4i64(name, &args[1])?;
    Ok(pack_vec4i64(op(a, b)))
}

fn binop_f64x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn(f64, f64) -> f64,
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4d(name, &args[0])?;
    let b = unpack_vec4d(name, &args[1])?;
    Ok(pack_vec4d([
        op(a[0], b[0]),
        op(a[1], b[1]),
        op(a[2], b[2]),
        op(a[3], b[3]),
    ]))
}

fn binop_f32x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn(f32, f32) -> f32,
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4f(name, &args[0])?;
    let b = unpack_vec4f(name, &args[1])?;
    Ok(pack_vec4f([
        op(a[0], b[0]),
        op(a[1], b[1]),
        op(a[2], b[2]),
        op(a[3], b[3]),
    ]))
}

fn binop_f32x8<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn(f32, f32) -> f32,
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec8f(name, &args[0])?;
    let b = unpack_vec8f(name, &args[1])?;
    Ok(pack_vec8f([
        op(a[0], b[0]),
        op(a[1], b[1]),
        op(a[2], b[2]),
        op(a[3], b[3]),
        op(a[4], b[4]),
        op(a[5], b[5]),
        op(a[6], b[6]),
        op(a[7], b[7]),
    ]))
}

fn fma_f64x4(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(format!("{name} expects 3 arguments")));
    }
    let a = unpack_vec4d(name, &args[0])?;
    let b = unpack_vec4d(name, &args[1])?;
    let c = unpack_vec4d(name, &args[2])?;
    Ok(pack_vec4d([
        a[0].mul_add(b[0], c[0]),
        a[1].mul_add(b[1], c[1]),
        a[2].mul_add(b[2], c[2]),
        a[3].mul_add(b[3], c[3]),
    ]))
}

fn fma_f32x4(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(format!("{name} expects 3 arguments")));
    }
    let a = unpack_vec4f(name, &args[0])?;
    let b = unpack_vec4f(name, &args[1])?;
    let c = unpack_vec4f(name, &args[2])?;
    Ok(pack_vec4f([
        a[0].mul_add(b[0], c[0]),
        a[1].mul_add(b[1], c[1]),
        a[2].mul_add(b[2], c[2]),
        a[3].mul_add(b[3], c[3]),
    ]))
}

fn fma_f32x8(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(format!("{name} expects 3 arguments")));
    }
    let a = unpack_vec8f(name, &args[0])?;
    let b = unpack_vec8f(name, &args[1])?;
    let c = unpack_vec8f(name, &args[2])?;
    Ok(pack_vec8f([
        a[0].mul_add(b[0], c[0]),
        a[1].mul_add(b[1], c[1]),
        a[2].mul_add(b[2], c[2]),
        a[3].mul_add(b[3], c[3]),
        a[4].mul_add(b[4], c[4]),
        a[5].mul_add(b[5], c[5]),
        a[6].mul_add(b[6], c[6]),
        a[7].mul_add(b[7], c[7]),
    ]))
}

fn shift_i32x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([i32; 4], i64) -> [i32; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4i(name, &args[0])?;
    let n = require_int_arg(name, &args[1])?;
    Ok(pack_vec4i(op(a, n)))
}

fn shift_i32x8<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([i32; 8], i64) -> [i32; 8],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec8i(name, &args[0])?;
    let n = require_int_arg(name, &args[1])?;
    Ok(pack_vec8i(op(a, n)))
}

pub fn rt_simd_add_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_add_i32x4", args, sffi_add_i32x4)
}

pub fn rt_simd_sub_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_sub_i32x4", args, sffi_sub_i32x4)
}

pub fn rt_simd_mul_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_mul_i32x4", args, sffi_mul_i32x4)
}

pub fn rt_simd_xor_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_xor_i32x4", args, sffi_xor_i32x4)
}

pub fn rt_simd_and_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_and_i32x4", args, sffi_and_i32x4)
}

pub fn rt_simd_or_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x4("rt_simd_or_i32x4", args, sffi_or_i32x4)
}

pub fn rt_simd_shl_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    shift_i32x4("rt_simd_shl_i32x4", args, sffi_shl_i32x4)
}

pub fn rt_simd_shr_i32x4(args: &[Value]) -> Result<Value, CompileError> {
    shift_i32x4("rt_simd_shr_i32x4", args, sffi_shr_i32x4)
}

pub fn rt_simd_add_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_add_i32x8", args, sffi_add_i32x8)
}

pub fn rt_simd_add_u32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u32x4("rt_simd_add_u32x4", args, |a, b| {
        [
            a[0].wrapping_add(b[0]),
            a[1].wrapping_add(b[1]),
            a[2].wrapping_add(b[2]),
            a[3].wrapping_add(b[3]),
        ]
    })
}

pub fn rt_simd_sub_u32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u32x4("rt_simd_sub_u32x4", args, |a, b| {
        [
            a[0].wrapping_sub(b[0]),
            a[1].wrapping_sub(b[1]),
            a[2].wrapping_sub(b[2]),
            a[3].wrapping_sub(b[3]),
        ]
    })
}

pub fn rt_simd_and_u32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u32x4("rt_simd_and_u32x4", args, |a, b| {
        [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
    })
}

pub fn rt_simd_or_u32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u32x4("rt_simd_or_u32x4", args, |a, b| {
        [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
    })
}

pub fn rt_simd_xor_u32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u32x4("rt_simd_xor_u32x4", args, |a, b| {
        [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
    })
}

pub fn rt_simd_add_i64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i64x4("rt_simd_add_i64x4", args, |a, b| {
        [
            a[0].wrapping_add(b[0]),
            a[1].wrapping_add(b[1]),
            a[2].wrapping_add(b[2]),
            a[3].wrapping_add(b[3]),
        ]
    })
}

pub fn rt_simd_sub_i64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_i64x4("rt_simd_sub_i64x4", args, |a, b| {
        [
            a[0].wrapping_sub(b[0]),
            a[1].wrapping_sub(b[1]),
            a[2].wrapping_sub(b[2]),
            a[3].wrapping_sub(b[3]),
        ]
    })
}

pub fn rt_simd_sub_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_sub_i32x8", args, sffi_sub_i32x8)
}

pub fn rt_simd_mul_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_mul_i32x8", args, sffi_mul_i32x8)
}

pub fn rt_simd_xor_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_xor_i32x8", args, sffi_xor_i32x8)
}

pub fn rt_simd_and_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_and_i32x8", args, sffi_and_i32x8)
}

pub fn rt_simd_or_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_i32x8("rt_simd_or_i32x8", args, sffi_or_i32x8)
}

pub fn rt_simd_shl_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    shift_i32x8("rt_simd_shl_i32x8", args, sffi_shl_i32x8)
}

pub fn rt_simd_shr_i32x8(args: &[Value]) -> Result<Value, CompileError> {
    shift_i32x8("rt_simd_shr_i32x8", args, sffi_shr_i32x8)
}

pub fn rt_simd_add_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x4("rt_simd_add_f32x4", args, |a, b| a + b)
}

pub fn rt_simd_sub_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x4("rt_simd_sub_f32x4", args, |a, b| a - b)
}

pub fn rt_simd_mul_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x4("rt_simd_mul_f32x4", args, |a, b| a * b)
}

pub fn rt_simd_div_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x4("rt_simd_div_f32x4", args, |a, b| a / b)
}

pub fn rt_simd_fma_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    fma_f32x4("rt_simd_fma_f32x4", args)
}

pub fn rt_simd_add_f32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x8("rt_simd_add_f32x8", args, |a, b| a + b)
}

pub fn rt_simd_sub_f32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x8("rt_simd_sub_f32x8", args, |a, b| a - b)
}

pub fn rt_simd_mul_f32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x8("rt_simd_mul_f32x8", args, |a, b| a * b)
}

pub fn rt_simd_div_f32x8(args: &[Value]) -> Result<Value, CompileError> {
    binop_f32x8("rt_simd_div_f32x8", args, |a, b| a / b)
}

pub fn rt_simd_fma_f32x8(args: &[Value]) -> Result<Value, CompileError> {
    fma_f32x8("rt_simd_fma_f32x8", args)
}

pub fn rt_simd_add_f64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f64x4("rt_simd_add_f64x4", args, |a, b| a + b)
}

pub fn rt_simd_sub_f64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f64x4("rt_simd_sub_f64x4", args, |a, b| a - b)
}

pub fn rt_simd_mul_f64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f64x4("rt_simd_mul_f64x4", args, |a, b| a * b)
}

pub fn rt_simd_div_f64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_f64x4("rt_simd_div_f64x4", args, |a, b| a / b)
}

pub fn rt_simd_fma_f64x4(args: &[Value]) -> Result<Value, CompileError> {
    fma_f64x4("rt_simd_fma_f64x4", args)
}

// ---------------------------------------------------------------------------
// Vec4f horizontal reduction ops (hadd, hmax, hmin)
// ---------------------------------------------------------------------------

pub fn rt_simd_hadd_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    let name = "rt_simd_hadd_f32x4";
    if args.len() != 1 {
        return Err(CompileError::runtime(format!("{name} expects 1 argument")));
    }
    let a = unpack_vec4f(name, &args[0])?;
    Ok(Value::Float(f64::from(a[0] + a[1] + a[2] + a[3])))
}

pub fn rt_simd_hmax_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    let name = "rt_simd_hmax_f32x4";
    if args.len() != 1 {
        return Err(CompileError::runtime(format!("{name} expects 1 argument")));
    }
    let a = unpack_vec4f(name, &args[0])?;
    let m = a[0].max(a[1]).max(a[2]).max(a[3]);
    Ok(Value::Float(f64::from(m)))
}

pub fn rt_simd_hmin_f32x4(args: &[Value]) -> Result<Value, CompileError> {
    let name = "rt_simd_hmin_f32x4";
    if args.len() != 1 {
        return Err(CompileError::runtime(format!("{name} expects 1 argument")));
    }
    let a = unpack_vec4f(name, &args[0])?;
    let m = a[0].min(a[1]).min(a[2]).min(a[3]);
    Ok(Value::Float(f64::from(m)))
}

// ============================================================================
// Phase 2 SEED — Vec16u8 byte-wise SIMD ops.
//
// Vec16u8 is a Simple record `struct Vec16u8 { u0..u7, u8_, u9..u15: u8 }`.
// Field name `u8_` (not `u8`) avoids the `u8` type-keyword clash. In
// interpreter mode the value arrives as `Value::Object { class, fields }`
// with each lane stored as an integer in 0..=255. Unsigned u8 fields retain
// their width in `Value::UInt { width: 8, .. }`.
// ============================================================================

fn require_u8_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<u8, CompileError> {
    match fields.get(field) {
        Some(Value::Int(n)) => {
            if (0..=255).contains(n) {
                Ok(*n as u8)
            } else {
                Err(CompileError::runtime(format!(
                    "{name}: field {field} must be in 0..=255, got {n}"
                )))
            }
        }
        Some(Value::UInt { value, width: 8 }) => u8::try_from(*value).map_err(|_| {
            CompileError::runtime(format!(
                "{name}: field {field} must be in 0..=255, got {value}"
            ))
        }),
        Some(other) => Err(CompileError::runtime(format!(
            "{name}: field {field} must be an integer in 0..=255, got {:?}",
            other
        ))),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

const VEC16U8_FIELDS: [&str; 16] = [
    "u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7", "u8_", "u9", "u10", "u11", "u12", "u13", "u14", "u15",
];

fn unpack_vec16u8(name: &str, value: &Value) -> Result<[u8; 16], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec16u8" {
                return Err(CompileError::runtime(format!("{name}: expected Vec16u8, got {class}")));
            }
            let mut lanes = [0_u8; 16];
            for (i, fname) in VEC16U8_FIELDS.iter().enumerate() {
                lanes[i] = require_u8_field(name, fields, fname)?;
            }
            Ok(lanes)
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec16u8 Object, got {:?}",
            other
        ))),
    }
}

fn pack_vec16u8(lanes: [u8; 16]) -> Value {
    let mut fields = HashMap::with_capacity(16);
    for (i, fname) in VEC16U8_FIELDS.iter().enumerate() {
        fields.insert(fname.to_string(), Value::Int(lanes[i] as i64));
    }
    Value::Object {
        class: "Vec16u8".to_string(),
        fields: Arc::new(fields),
    }
}

fn binop_u8x16<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([u8; 16], [u8; 16]) -> [u8; 16],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec16u8(name, &args[0])?;
    let b = unpack_vec16u8(name, &args[1])?;
    Ok(pack_vec16u8(op(a, b)))
}

pub fn rt_simd_add_u8x16(args: &[Value]) -> Result<Value, CompileError> {
    binop_u8x16("rt_simd_add_u8x16", args, sffi_add_u8x16)
}

pub fn rt_simd_xor_u8x16(args: &[Value]) -> Result<Value, CompileError> {
    binop_u8x16("rt_simd_xor_u8x16", args, sffi_xor_u8x16)
}

pub fn rt_simd_aes_round_u8x16(args: &[Value]) -> Result<Value, CompileError> {
    binop_u8x16("rt_simd_aes_round_u8x16", args, sffi_aes_round_u8x16)
}

pub fn rt_simd_aes_round_last_u8x16(args: &[Value]) -> Result<Value, CompileError> {
    binop_u8x16("rt_simd_aes_round_last_u8x16", args, sffi_aes_round_last_u8x16)
}

// ---------------------------------------------------------------------------
// SIMD Phase 3 — Vec2u64 + PCLMUL (carryless multiply for GHASH/Polyval)
// ---------------------------------------------------------------------------

/// Coerce a `Value` argument into a `u64`. Accepts:
/// - `Value::UInt { value, .. }` — direct u64 storage.
/// - `Value::Int(i)` — treats the i64 bit pattern as the u64 lane content
///   for round-trip semantics with the `lane_lo` / `lane_hi` accessors.
/// - `Value::Unit { value, .. }` — Simple suffix-typed numeric literals
///   like `0x1234u64` parse into a Unit wrapper around an inner Int/UInt;
///   we unwrap recursively.
fn require_u64_value(name: &str, value: &Value) -> Result<u64, CompileError> {
    match value {
        Value::UInt { value, .. } => Ok(*value),
        Value::Int(i) => Ok(*i as u64),
        Value::Unit { value, .. } => require_u64_value(name, value.as_ref()),
        // Untyped `0` literals assigned to u64 fields surface as Nil in
        // the interpreter (e.g. `Vec2u64(lo: 0, hi: 0)` from
        // `Vec2u64.zero()`); treat them as 0 here so callers don't have
        // to write `0_u64` everywhere.
        Value::Nil => Ok(0),
        other => Err(CompileError::runtime(format!(
            "{name}: expected u64-compatible numeric value, got {:?}",
            other
        ))),
    }
}

fn require_u64_field(name: &str, fields: &HashMap<String, Value>, field: &str) -> Result<u64, CompileError> {
    match fields.get(field) {
        Some(value) => require_u64_value(&format!("{name}: field {field}"), value),
        None => Err(CompileError::runtime(format!("{name}: missing field {field}"))),
    }
}

fn unpack_vec2u64(name: &str, value: &Value) -> Result<[u64; 2], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec2u64" {
                return Err(CompileError::runtime(format!("{name}: expected Vec2u64, got {class}")));
            }
            let lo = require_u64_field(name, fields, "lo")?;
            let hi = require_u64_field(name, fields, "hi")?;
            Ok([lo, hi])
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec2u64 Object, got {:?}",
            other
        ))),
    }
}

fn pack_vec2u64(lanes: [u64; 2]) -> Value {
    let mut fields = HashMap::with_capacity(2);
    fields.insert(
        "lo".to_string(),
        Value::UInt {
            value: lanes[0],
            width: 64,
        },
    );
    fields.insert(
        "hi".to_string(),
        Value::UInt {
            value: lanes[1],
            width: 64,
        },
    );
    Value::Object {
        class: "Vec2u64".to_string(),
        fields: Arc::new(fields),
    }
}

fn unpack_u64_array(name: &str, value: &Value) -> Result<Vec<u64>, CompileError> {
    match value {
        Value::Array(items) => items.iter().map(|item| require_u64_value(name, item)).collect(),
        other => Err(CompileError::runtime(format!(
            "{name}: expected [u64] array, got {:?}",
            other
        ))),
    }
}

fn pack_u64_array(words: Vec<u64>) -> Value {
    Value::array(
        words
            .into_iter()
            .map(|word| Value::UInt { value: word, width: 64 })
            .collect::<Vec<Value>>(),
    )
}

// ---------------------------------------------------------------------------
// Engine2D pixel-row SIMD kernels (NEON on aarch64 / SSE2 on x86_64).
// Back the rt_simd_fill_row_u32 / rt_simd_copy_row_u32 externs used by the CPU
// engine2d backend's hot raster rows. Output is bit-identical to scalar.
// ---------------------------------------------------------------------------

fn require_u32_value(name: &str, value: &Value) -> Result<u32, CompileError> {
    match value {
        Value::UInt { value, .. } => Ok(*value as u32),
        Value::Int(i) => Ok(*i as u32),
        Value::Unit { value, .. } => require_u32_value(name, value.as_ref()),
        Value::Nil => Ok(0),
        other => Err(CompileError::runtime(format!(
            "{name}: expected u32-compatible numeric value, got {:?}",
            other
        ))),
    }
}

fn unpack_u32_array(name: &str, value: &Value) -> Result<Vec<u32>, CompileError> {
    match value {
        Value::Array(items) => items.iter().map(|item| require_u32_value(name, item)).collect(),
        Value::FrozenArray(items) => items.iter().map(|item| require_u32_value(name, item)).collect(),
        other => Err(CompileError::runtime(format!(
            "{name}: expected [u32] array, got {:?}",
            other
        ))),
    }
}

fn pack_u32_array(pixels: Vec<u32>) -> Value {
    Value::array(
        pixels
            .into_iter()
            .map(|p| Value::UInt {
                value: p as u64,
                width: 32,
            })
            .collect::<Vec<Value>>(),
    )
}

/// rt_simd_fill_row_u32(count: i64, color: u32) -> [u32]
pub fn rt_simd_fill_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_fill_row_u32 expects 2 arguments (count, color)".to_string(),
        ));
    }
    let count = require_u64_value("rt_simd_fill_row_u32(count)", &args[0])? as usize;
    let color = require_u32_value("rt_simd_fill_row_u32(color)", &args[1])?;
    Ok(pack_u32_array(sffi_fill_row_u32(count, color)))
}

/// rt_simd_copy_row_u32(src: [u32]) -> [u32]
pub fn rt_simd_copy_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_simd_copy_row_u32 expects 1 argument (src)".to_string(),
        ));
    }
    let src = unpack_u32_array("rt_simd_copy_row_u32(src)", &args[0])?;
    Ok(pack_u32_array(sffi_copy_row_u32(&src)))
}

/// rt_engine2d_simd_fill_row_u32(count: i64, color: u32) -> [u32]
pub fn rt_engine2d_simd_fill_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_fill_row_u32 expects 2 arguments (count, color)".to_string(),
        ));
    }
    let count = require_u64_value("rt_engine2d_simd_fill_row_u32(count)", &args[0])? as usize;
    let color = require_u32_value("rt_engine2d_simd_fill_row_u32(color)", &args[1])?;
    Ok(pack_u32_array(sffi_fill_row_u32(count, color)))
}

/// Interpreter fallback for the native bounded row scheduler.
pub fn rt_engine2d_simd_fill_rows_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_fill_rows_u32 expects 4 arguments (width, height, color, worker_limit)".to_string(),
        ));
    }
    let width = require_u64_value("rt_engine2d_simd_fill_rows_u32(width)", &args[0])?;
    let height = require_u64_value("rt_engine2d_simd_fill_rows_u32(height)", &args[1])?;
    let count = width
        .checked_mul(height)
        .and_then(|value| usize::try_from(value).ok())
        .ok_or_else(|| CompileError::runtime("rt_engine2d_simd_fill_rows_u32 dimensions overflow".to_string()))?;
    let color = require_u32_value("rt_engine2d_simd_fill_rows_u32(color)", &args[2])?;
    Ok(pack_u32_array(sffi_fill_row_u32(count, color)))
}

/// Interpreter bridge for the native in-place span ABI. Interpreter arrays
/// are immutable Arc values, so return the updated array for Simple to retain.
pub fn rt_engine2d_simd_fill_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_fill_span_u32 expects 4 arguments (dst, offset, count, color)".to_string(),
        ));
    }
    let mut dst = unpack_u32_array("rt_engine2d_simd_fill_span_u32(dst)", &args[0])?;
    let offset_raw = require_u64_value("rt_engine2d_simd_fill_span_u32(offset)", &args[1])? as i64;
    let requested_raw = require_u64_value("rt_engine2d_simd_fill_span_u32(count)", &args[2])? as i64;
    let color = require_u32_value("rt_engine2d_simd_fill_span_u32(color)", &args[3])?;
    if offset_raw >= 0 && requested_raw > 0 {
        let offset = offset_raw as usize;
        let requested = requested_raw as usize;
        if offset >= dst.len() {
            return Ok(pack_u32_array(dst));
        }
        let count = requested.min(dst.len() - offset);
        let filled = sffi_fill_row_u32(count, color);
        dst[offset..offset + count].copy_from_slice(&filled);
    }
    Ok(pack_u32_array(dst))
}

/// Interpreter bridge for the native in-place copy ABI. Interpreter arrays
/// are immutable Arc values, so return the updated destination array.
pub fn rt_engine2d_simd_copy_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_copy_span_u32 expects 5 arguments (dst, dst_offset, src, src_offset, count)".to_string(),
        ));
    }
    let mut dst = unpack_u32_array("rt_engine2d_simd_copy_span_u32(dst)", &args[0])?;
    let dst_offset_raw = require_u64_value("rt_engine2d_simd_copy_span_u32(dst_offset)", &args[1])? as i64;
    let src = unpack_u32_array("rt_engine2d_simd_copy_span_u32(src)", &args[2])?;
    let src_offset_raw = require_u64_value("rt_engine2d_simd_copy_span_u32(src_offset)", &args[3])? as i64;
    let requested_raw = require_u64_value("rt_engine2d_simd_copy_span_u32(count)", &args[4])? as i64;
    if dst_offset_raw >= 0 && src_offset_raw >= 0 && requested_raw > 0 {
        let dst_offset = dst_offset_raw as usize;
        let src_offset = src_offset_raw as usize;
        let requested = requested_raw as usize;
        if dst_offset >= dst.len() || src_offset >= src.len() {
            return Ok(pack_u32_array(dst));
        }
        let count = requested.min(dst.len() - dst_offset).min(src.len() - src_offset);
        let copied = sffi_copy_row_u32(&src[src_offset..src_offset + count]);
        dst[dst_offset..dst_offset + count].copy_from_slice(&copied);
    }
    Ok(pack_u32_array(dst))
}

/// Chrome 159 (Skia) source-over of one straight-alpha pixel (0xAARRGGBB).
/// Opaque destination: `round(s*a/255) + ((d*(256-a)) >> 8)` for a solid
/// fill (`solid`), `round(s*a/255) + div255r(d*(255-a))` for an image.
/// Translucent destination (an opacity-group layer): Skia's premultiplied
/// 8-bit value stored straight; transparent destination returns src. Twin of
/// `engine2d_blend_u32` (runtime_simd_dispatch.c), `blend_pixel`
/// (runtime engine2d_simd_ops.rs) and color.spl `blend` / `blend_solid`.
#[inline]
fn engine2d_blend_pixel_u32(s: u32, d: u32, solid: bool) -> u32 {
    let sa = (s >> 24) & 0xFF;
    if sa == 255 {
        return s;
    }
    if sa == 0 {
        return d;
    }
    let da = (d >> 24) & 0xFF;
    let inv = 255 - sa;
    if da == 0 {
        return s;
    }
    if da != 255 {
        // Skia's premultiplied 8-bit layer value, stored straight; it
        // round-trips exactly, so a group composite sees Chrome's value.
        let dw = (da * inv + 127) / 255;
        let oa = sa + dw;
        let channel = |shift: u32| {
            let p = (((s >> shift) & 0xFF) * sa + 127) / 255
                + (((((d >> shift) & 0xFF) * da + 127) / 255) * inv + 127) / 255;
            ((p * 255 + oa / 2) / oa).min(255)
        };
        return (oa << 24) | (channel(16) << 16) | (channel(8) << 8) | channel(0);
    }
    let channel = |shift: u32| {
        let sc = (s >> shift) & 0xFF;
        let dc = (d >> shift) & 0xFF;
        let dterm = if solid {
            (dc * (inv + 1)) >> 8
        } else {
            let v = dc * inv + 128;
            (v + (v >> 8)) >> 8
        };
        (sc * sa + 127) / 255 + dterm
    };
    0xFF00_0000 | (channel(16) << 16) | (channel(8) << 8) | channel(0)
}

/// Interpreter bridge for the native in-place blend-span ABI. Blends
/// src[src_off..src_off+n) over dst[dst_off..dst_off+n) with straight-alpha
/// src-over, matching `rt_engine2d_simd_blend_span_u32`'s C kernel and
/// `oracle_src_over_image`. Interpreter arrays are immutable Arc values, so
/// return the updated destination array.
pub fn rt_engine2d_simd_blend_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_blend_span_u32 expects 5 arguments (dst, dst_offset, src, src_offset, count)".to_string(),
        ));
    }
    let mut dst = unpack_u32_array("rt_engine2d_simd_blend_span_u32(dst)", &args[0])?;
    let dst_offset_raw = require_u64_value("rt_engine2d_simd_blend_span_u32(dst_offset)", &args[1])? as i64;
    let src = unpack_u32_array("rt_engine2d_simd_blend_span_u32(src)", &args[2])?;
    let src_offset_raw = require_u64_value("rt_engine2d_simd_blend_span_u32(src_offset)", &args[3])? as i64;
    let requested_raw = require_u64_value("rt_engine2d_simd_blend_span_u32(count)", &args[4])? as i64;
    if dst_offset_raw >= 0 && src_offset_raw >= 0 && requested_raw > 0 {
        let dst_offset = dst_offset_raw as usize;
        let src_offset = src_offset_raw as usize;
        let requested = requested_raw as usize;
        if dst_offset >= dst.len() || src_offset >= src.len() {
            return Ok(pack_u32_array(dst));
        }
        let count = requested.min(dst.len() - dst_offset).min(src.len() - src_offset);
        for i in 0..count {
            let d = dst[dst_offset + i];
            let s = src[src_offset + i];
            dst[dst_offset + i] = engine2d_blend_pixel_u32(s, d, false);
        }
    }
    Ok(pack_u32_array(dst))
}

/// Interpreter bridge for the native in-place blend-const-span ABI. Blends
/// one constant colour over dst[offset..offset+count) with straight-alpha
/// src-over, matching `rt_engine2d_simd_blend_const_span_u32`'s C kernel and
/// `oracle_src_over_const`. Interpreter arrays are immutable Arc values, so
/// return the updated destination array.
pub fn rt_engine2d_simd_blend_const_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_blend_const_span_u32 expects 4 arguments (dst, offset, count, const_color)".to_string(),
        ));
    }
    let mut dst = unpack_u32_array("rt_engine2d_simd_blend_const_span_u32(dst)", &args[0])?;
    let offset_raw = require_u64_value("rt_engine2d_simd_blend_const_span_u32(offset)", &args[1])? as i64;
    let requested_raw = require_u64_value("rt_engine2d_simd_blend_const_span_u32(count)", &args[2])? as i64;
    let s = require_u32_value("rt_engine2d_simd_blend_const_span_u32(const_color)", &args[3])?;
    let sa = (s >> 24) & 0xFF;
    if offset_raw >= 0 && requested_raw > 0 && sa != 0 {
        let offset = offset_raw as usize;
        let requested = requested_raw as usize;
        if offset >= dst.len() {
            return Ok(pack_u32_array(dst));
        }
        let count = requested.min(dst.len() - offset);
        for i in 0..count {
            let d = dst[offset + i];
            dst[offset + i] = engine2d_blend_pixel_u32(s, d, true);
        }
    }
    Ok(pack_u32_array(dst))
}

/// rt_engine2d_simd_copy_row_u32(src: [u32]) -> [u32]
pub fn rt_engine2d_simd_copy_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_copy_row_u32 expects 1 argument (src)".to_string(),
        ));
    }
    let src = unpack_u32_array("rt_engine2d_simd_copy_row_u32(src)", &args[0])?;
    Ok(pack_u32_array(sffi_copy_row_u32(&src)))
}

/// rt_engine2d_simd_blend_row_u32(dst_row: [u32], src_row: [u32]) -> [u32]
/// Src-over blend of straight-alpha src over dst, element-wise (0xAARRGGBB).
pub fn rt_engine2d_simd_blend_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_engine2d_simd_blend_row_u32 expects 2 arguments (dst_row, src_row)".to_string(),
        ));
    }
    let dst = unpack_u32_array("rt_engine2d_simd_blend_row_u32(dst_row)", &args[0])?;
    let src = unpack_u32_array("rt_engine2d_simd_blend_row_u32(src_row)", &args[1])?;
    let n = dst.len().min(src.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let d = dst[i];
        let s = src[i];
        let pixel = engine2d_blend_pixel_u32(s, d, false);
        out.push(pixel);
    }
    Ok(pack_u32_array(out))
}

/// rt_simd_engine2d_neon_hits() -> i64
pub fn rt_simd_engine2d_neon_hits(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_engine2d_neon_hits", args)?;
    Ok(Value::Int(sffi_engine2d_simd_row_hits() as i64))
}

/// rt_simd_engine2d_neon_reset() -> i64 (returns 0)
pub fn rt_simd_engine2d_neon_reset(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_simd_engine2d_neon_reset", args)?;
    sffi_engine2d_simd_row_reset();
    Ok(Value::Int(0))
}

/// rt_mlkem_ntt_simd_backend() -> i64 (0=scalar, 1=AVX2, 2=NEON, 3=RVV)
pub fn rt_mlkem_ntt_simd_backend(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_mlkem_ntt_simd_backend", args)?;
    Ok(Value::Int(sffi_mlkem_ntt_simd_backend()))
}

/// rt_mlkem_ntt_simd_hits() -> i64
pub fn rt_mlkem_ntt_simd_hits(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_mlkem_ntt_simd_hits", args)?;
    Ok(Value::Int(sffi_mlkem_ntt_simd_hits()))
}

/// rt_mlkem_ntt_simd_observed_rvv_vlen_bits() -> i64
pub fn rt_mlkem_ntt_simd_observed_rvv_vlen_bits(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_mlkem_ntt_simd_observed_rvv_vlen_bits", args)?;
    Ok(Value::Int(sffi_mlkem_ntt_simd_observed_rvv_vlen_bits()))
}

/// rt_mlkem_ntt_simd_reset() -> i64 (returns 0)
pub fn rt_mlkem_ntt_simd_reset(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_mlkem_ntt_simd_reset", args)?;
    Ok(Value::Int(sffi_mlkem_ntt_simd_reset()))
}

/// rt_mlkem_ntt_simd_batch(coefficients: [i64], inverse: bool) -> [i64]
pub fn rt_mlkem_ntt_simd_batch(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_mlkem_ntt_simd_batch expects 2 arguments (coefficients, inverse)".to_string(),
        ));
    }
    let coeffs = match &args[0] {
        Value::Array(items) => items
            .iter()
            .map(|v| v.as_int())
            .collect::<Result<Vec<i64>, CompileError>>()?,
        Value::FrozenArray(items) => items
            .iter()
            .map(|v| v.as_int())
            .collect::<Result<Vec<i64>, CompileError>>()?,
        _ => {
            return Err(CompileError::runtime(
                "rt_mlkem_ntt_simd_batch expects an array of i64 coefficients".to_string(),
            ))
        }
    };
    let inverse = match &args[1] {
        Value::Bool(b) => *b,
        _ => {
            return Err(CompileError::runtime(
                "rt_mlkem_ntt_simd_batch expects bool inverse argument".to_string(),
            ))
        }
    };
    let out = sffi_mlkem_ntt_simd_batch_slice(&coeffs, inverse);
    Ok(Value::array(out.into_iter().map(Value::Int).collect::<Vec<Value>>()))
}

fn binop_u64x2<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([u64; 2], [u64; 2]) -> [u64; 2],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec2u64(name, &args[0])?;
    let b = unpack_vec2u64(name, &args[1])?;
    Ok(pack_vec2u64(op(a, b)))
}

pub fn rt_simd_vec2u64_new(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_vec2u64_new expects 2 arguments (lo, hi)".to_string(),
        ));
    }
    let lo = require_u64_value("rt_simd_vec2u64_new(lo)", &args[0])?;
    let hi = require_u64_value("rt_simd_vec2u64_new(hi)", &args[1])?;
    Ok(pack_vec2u64([lo, hi]))
}

pub fn rt_simd_vec2u64_lo(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_simd_vec2u64_lo expects 1 argument".to_string(),
        ));
    }
    let lanes = unpack_vec2u64("rt_simd_vec2u64_lo", &args[0])?;
    Ok(Value::UInt {
        value: lanes[0],
        width: 64,
    })
}

pub fn rt_simd_vec2u64_hi(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_simd_vec2u64_hi expects 1 argument".to_string(),
        ));
    }
    let lanes = unpack_vec2u64("rt_simd_vec2u64_hi", &args[0])?;
    Ok(Value::UInt {
        value: lanes[1],
        width: 64,
    })
}

pub fn rt_simd_clmul_lo_u64(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x2("rt_simd_clmul_lo_u64", args, sffi_clmul_lo_u64)
}

pub fn rt_simd_clmul_hi_u64(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x2("rt_simd_clmul_hi_u64", args, sffi_clmul_hi_u64)
}

pub fn rt_simd_xor_u64x2(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x2("rt_simd_xor_u64x2", args, sffi_xor_u64x2)
}

// ---------------------------------------------------------------------------
// SIMD Phase 4 — shuffle_u8x16 (AES ShiftRows) — scalar fallback
// ---------------------------------------------------------------------------

pub fn rt_simd_shuffle_u8x16(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_simd_shuffle_u8x16 expects 3 arguments (a, b, mask)".to_string(),
        ));
    }
    let a = unpack_vec16u8("rt_simd_shuffle_u8x16(a)", &args[0])?;
    let b = unpack_vec16u8("rt_simd_shuffle_u8x16(b)", &args[1])?;
    let mask = unpack_vec16u8("rt_simd_shuffle_u8x16(mask)", &args[2])?;
    // PSHUFB semantics: each mask byte selects a source lane.
    // If bit 7 of the mask byte is set, the output lane is 0.
    // Indices 0-15 select from `a`; indices 16-31 select from `b`.
    let mut out = [0u8; 16];
    for i in 0..16 {
        let m = mask[i];
        if m & 0x80 != 0 {
            out[i] = 0;
        } else {
            let idx = (m & 0x1f) as usize;
            out[i] = if idx < 16 { a[idx] } else { b[idx - 16] };
        }
    }
    Ok(pack_vec16u8(out))
}

// ---------------------------------------------------------------------------
// SIMD Phase 4 — Vec4u64 (u64×4 / 256-bit) — scalar fallback
// ---------------------------------------------------------------------------

const VEC4U64_FIELDS: [&str; 4] = ["u0", "u1", "u2", "u3"];

fn unpack_vec4u64(name: &str, value: &Value) -> Result<[u64; 4], CompileError> {
    match value {
        Value::Object { class, fields } => {
            if class != "Vec4u64" {
                return Err(CompileError::runtime(format!("{name}: expected Vec4u64, got {class}")));
            }
            let mut lanes = [0u64; 4];
            for (i, fname) in VEC4U64_FIELDS.iter().enumerate() {
                lanes[i] = require_u64_field(name, fields, fname)?;
            }
            Ok(lanes)
        }
        other => Err(CompileError::runtime(format!(
            "{name}: expected Vec4u64 Object, got {:?}",
            other
        ))),
    }
}

fn pack_vec4u64(lanes: [u64; 4]) -> Value {
    let mut fields = HashMap::with_capacity(4);
    for (i, fname) in VEC4U64_FIELDS.iter().enumerate() {
        fields.insert(
            fname.to_string(),
            Value::UInt {
                value: lanes[i],
                width: 64,
            },
        );
    }
    Value::Object {
        class: "Vec4u64".to_string(),
        fields: Arc::new(fields),
    }
}

fn binop_u64x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([u64; 4], [u64; 4]) -> [u64; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!("{name} expects 2 arguments")));
    }
    let a = unpack_vec4u64(name, &args[0])?;
    let b = unpack_vec4u64(name, &args[1])?;
    Ok(pack_vec4u64(op(a, b)))
}

fn shift_op_u64x4<F>(name: &str, args: &[Value], op: F) -> Result<Value, CompileError>
where
    F: Fn([u64; 4], u32) -> [u64; 4],
{
    if args.len() != 2 {
        return Err(CompileError::runtime(format!(
            "{name} expects 2 arguments (vec, shift)"
        )));
    }
    let a = unpack_vec4u64(name, &args[0])?;
    let shift = match &args[1] {
        Value::Int(n) => *n as u32,
        Value::UInt { value, .. } => *value as u32,
        other => {
            return Err(CompileError::runtime(format!(
                "{name}: shift must be integer, got {:?}",
                other
            )))
        }
    };
    Ok(pack_vec4u64(op(a, shift)))
}

pub fn rt_simd_xor_u64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x4("rt_simd_xor_u64x4", args, |a, b| {
        [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
    })
}

pub fn rt_simd_and_u64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x4("rt_simd_and_u64x4", args, |a, b| {
        [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
    })
}

pub fn rt_simd_or_u64x4(args: &[Value]) -> Result<Value, CompileError> {
    binop_u64x4("rt_simd_or_u64x4", args, |a, b| {
        [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
    })
}

pub fn rt_simd_shl_u64x4(args: &[Value]) -> Result<Value, CompileError> {
    shift_op_u64x4("rt_simd_shl_u64x4", args, |a, s| {
        let s = s & 63;
        [a[0] << s, a[1] << s, a[2] << s, a[3] << s]
    })
}

pub fn rt_simd_shr_u64x4(args: &[Value]) -> Result<Value, CompileError> {
    shift_op_u64x4("rt_simd_shr_u64x4", args, |a, s| {
        let s = s & 63;
        [a[0] >> s, a[1] >> s, a[2] >> s, a[3] >> s]
    })
}

pub fn rt_simd_vec4u64_new(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_simd_vec4u64_new expects 4 arguments (u0, u1, u2, u3)".to_string(),
        ));
    }
    let u0 = require_u64_value("rt_simd_vec4u64_new(u0)", &args[0])?;
    let u1 = require_u64_value("rt_simd_vec4u64_new(u1)", &args[1])?;
    let u2 = require_u64_value("rt_simd_vec4u64_new(u2)", &args[2])?;
    let u3 = require_u64_value("rt_simd_vec4u64_new(u3)", &args[3])?;
    Ok(pack_vec4u64([u0, u1, u2, u3]))
}

pub fn rt_simd_vec4u64_get(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_vec4u64_get expects 2 arguments (vec, index)".to_string(),
        ));
    }
    let lanes = unpack_vec4u64("rt_simd_vec4u64_get", &args[0])?;
    let idx = match &args[1] {
        Value::Int(n) => *n as usize,
        Value::UInt { value, .. } => *value as usize,
        other => {
            return Err(CompileError::runtime(format!(
                "rt_simd_vec4u64_get: index must be integer, got {:?}",
                other
            )))
        }
    };
    if idx >= 4 {
        return Err(CompileError::runtime(format!(
            "rt_simd_vec4u64_get: index {idx} out of range 0..4"
        )));
    }
    Ok(Value::UInt {
        value: lanes[idx],
        width: 64,
    })
}

pub fn rt_db_accel_bitmap_and_words(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_db_accel_bitmap_and_words expects 2 arguments".to_string(),
        ));
    }
    let lhs = unpack_u64_array("rt_db_accel_bitmap_and_words(lhs)", &args[0])?;
    let rhs = unpack_u64_array("rt_db_accel_bitmap_and_words(rhs)", &args[1])?;
    Ok(pack_u64_array(sffi_bitmap_and_words(&lhs, &rhs)))
}

pub fn rt_db_accel_bitmap_or_words(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_db_accel_bitmap_or_words expects 2 arguments".to_string(),
        ));
    }
    let lhs = unpack_u64_array("rt_db_accel_bitmap_or_words(lhs)", &args[0])?;
    let rhs = unpack_u64_array("rt_db_accel_bitmap_or_words(rhs)", &args[1])?;
    Ok(pack_u64_array(sffi_bitmap_or_words(&lhs, &rhs)))
}

// ============================================================================
// SIMD Text Operations — interpreter-mode scalar implementations
// ============================================================================

fn extract_str(name: &str, value: &Value) -> Result<String, CompileError> {
    match value {
        Value::Str(s) => Ok(s.to_string()),
        _ => Err(CompileError::runtime(format!("{name}: expected string argument"))),
    }
}

#[derive(Clone, Debug)]
struct Utf8WidthIndex {
    starts: Vec<usize>,
    byte_len: usize,
}

static WIDTH_INDEXES: LazyLock<Mutex<HashMap<i64, Utf8WidthIndex>>> = LazyLock::new(|| Mutex::new(HashMap::new()));
static NEXT_WIDTH_INDEX_HANDLE: LazyLock<Mutex<i64>> = LazyLock::new(|| Mutex::new(1));

fn expect_index_i64(name: &str, value: &Value) -> Result<i64, CompileError> {
    match value {
        Value::Int(n) => Ok(*n),
        other => Err(CompileError::runtime(format!(
            "{name}: expected integer argument, got {:?}",
            other
        ))),
    }
}

fn build_width_index(s: &str) -> Utf8WidthIndex {
    let bytes = s.as_bytes();
    let mut starts = Vec::with_capacity(s.chars().count());
    let mut idx = 0usize;
    while idx < bytes.len() {
        starts.push(idx);
        let byte = bytes[idx];
        idx += if byte < 0x80 {
            1
        } else if byte < 0xE0 {
            2
        } else if byte < 0xF0 {
            3
        } else {
            4
        };
    }
    Utf8WidthIndex {
        starts,
        byte_len: bytes.len(),
    }
}

fn register_width_index(index: Utf8WidthIndex) -> i64 {
    let mut next = NEXT_WIDTH_INDEX_HANDLE
        .lock()
        .expect("width index handle lock poisoned");
    let handle = *next;
    *next += 1;
    WIDTH_INDEXES
        .lock()
        .expect("width index registry lock poisoned")
        .insert(handle, index);
    handle
}

fn remove_width_index(handle: i64) {
    WIDTH_INDEXES
        .lock()
        .expect("width index registry lock poisoned")
        .remove(&handle);
}

fn with_width_index(handle: i64, f: impl FnOnce(&Utf8WidthIndex) -> i64) -> i64 {
    let indexes = WIDTH_INDEXES.lock().expect("width index registry lock poisoned");
    indexes.get(&handle).map(f).unwrap_or(-1)
}

fn width_index_char_to_byte(index: &Utf8WidthIndex, char_idx: i64) -> i64 {
    if char_idx < 0 {
        return -1;
    }
    let char_idx = char_idx as usize;
    if char_idx == index.starts.len() {
        return index.byte_len as i64;
    }
    index.starts.get(char_idx).copied().map(|pos| pos as i64).unwrap_or(-1)
}

fn width_index_byte_to_char(index: &Utf8WidthIndex, byte_idx: i64) -> i64 {
    if byte_idx < 0 || byte_idx as usize > index.byte_len {
        return -1;
    }
    let byte_idx = byte_idx as usize;
    index.starts.partition_point(|start| *start < byte_idx) as i64
}

pub fn rt_text_count_codepoints_cached(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_count_codepoints_cached expects 1 argument".to_string(),
        ));
    }
    let s = extract_str("rt_text_count_codepoints_cached", &args[0])?;
    Ok(Value::Int(
        s.as_bytes().iter().filter(|byte| (**byte & 0xC0) != 0x80).count() as i64,
    ))
}

pub fn rt_text_is_ascii(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_text_is_ascii expects 1 argument".to_string()));
    }
    let s = extract_str("rt_text_is_ascii", &args[0])?;
    Ok(Value::Bool(s.is_ascii()))
}

pub fn rt_text_validate_utf8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_validate_utf8 expects 1 argument".to_string(),
        ));
    }
    let _s = extract_str("rt_text_validate_utf8", &args[0])?;
    Ok(Value::Bool(true))
}

pub fn rt_text_find_invalid_utf8(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_find_invalid_utf8 expects 1 argument".to_string(),
        ));
    }
    let _s = extract_str("rt_text_find_invalid_utf8", &args[0])?;
    Ok(Value::Int(-1))
}

pub fn rt_simd_str_search(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_str_search expects 2 arguments".to_string(),
        ));
    }
    let haystack = extract_str("rt_simd_str_search", &args[0])?;
    let needle = extract_str("rt_simd_str_search", &args[1])?;
    if needle.is_empty() {
        return Ok(Value::Int(0));
    }
    match haystack.find(&needle) {
        Some(pos) => Ok(Value::Int(pos as i64)),
        None => Ok(Value::Int(-1)),
    }
}

pub fn rt_simd_str_last_index_of(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_str_last_index_of expects 2 arguments".to_string(),
        ));
    }
    let haystack = extract_str("rt_simd_str_last_index_of", &args[0])?;
    let needle = extract_str("rt_simd_str_last_index_of", &args[1])?;
    if needle.is_empty() {
        return Ok(Value::Int(haystack.len() as i64));
    }
    match haystack.rfind(&needle) {
        Some(pos) => Ok(Value::Int(pos as i64)),
        None => Ok(Value::Int(-1)),
    }
}

pub fn rt_simd_str_equal(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_simd_str_equal expects 2 arguments".to_string(),
        ));
    }
    let a = extract_str("rt_simd_str_equal", &args[0])?;
    let b = extract_str("rt_simd_str_equal", &args[1])?;
    Ok(Value::Bool(a == b))
}

pub fn rt_text_to_upper_ascii(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_to_upper_ascii expects 1 argument".to_string(),
        ));
    }
    let s = extract_str("rt_text_to_upper_ascii", &args[0])?;
    let bytes: Vec<u8> = s.bytes().map(|b| b.to_ascii_uppercase()).collect();
    Ok(Value::text(String::from_utf8_lossy(&bytes).into_owned()))
}

pub fn rt_text_to_lower_ascii(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_text_to_lower_ascii expects 1 argument".to_string(),
        ));
    }
    let s = extract_str("rt_text_to_lower_ascii", &args[0])?;
    let bytes: Vec<u8> = s.bytes().map(|b| b.to_ascii_lowercase()).collect();
    Ok(Value::text(String::from_utf8_lossy(&bytes).into_owned()))
}

pub fn rt_swi_build(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_swi_build expects 1 argument".to_string()));
    }
    let s = extract_str("rt_swi_build", &args[0])?;
    Ok(Value::Int(register_width_index(build_width_index(&s))))
}
pub fn rt_swi_char_to_byte(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_swi_char_to_byte expects 2 arguments".to_string(),
        ));
    }
    let handle = expect_index_i64("rt_swi_char_to_byte", &args[0])?;
    let char_idx = expect_index_i64("rt_swi_char_to_byte", &args[1])?;
    Ok(Value::Int(with_width_index(handle, |index| {
        width_index_char_to_byte(index, char_idx)
    })))
}
pub fn rt_swi_byte_to_char(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_swi_byte_to_char expects 2 arguments".to_string(),
        ));
    }
    let handle = expect_index_i64("rt_swi_byte_to_char", &args[0])?;
    let byte_idx = expect_index_i64("rt_swi_byte_to_char", &args[1])?;
    Ok(Value::Int(with_width_index(handle, |index| {
        width_index_byte_to_char(index, byte_idx)
    })))
}
pub fn rt_swi_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_swi_free expects 1 argument".to_string()));
    }
    let handle = expect_index_i64("rt_swi_free", &args[0])?;
    remove_width_index(handle);
    Ok(Value::Nil)
}
pub fn rt_rank_select_build(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_rank_select_build expects 1 argument".to_string(),
        ));
    }
    let s = extract_str("rt_rank_select_build", &args[0])?;
    Ok(Value::Int(register_width_index(build_width_index(&s))))
}
pub fn rt_rank_query(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime("rt_rank_query expects 2 arguments".to_string()));
    }
    let handle = expect_index_i64("rt_rank_query", &args[0])?;
    let byte_idx = expect_index_i64("rt_rank_query", &args[1])?;
    Ok(Value::Int(with_width_index(handle, |index| {
        width_index_byte_to_char(index, byte_idx)
    })))
}
pub fn rt_select_query(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime("rt_select_query expects 2 arguments".to_string()));
    }
    let handle = expect_index_i64("rt_select_query", &args[0])?;
    let char_idx = expect_index_i64("rt_select_query", &args[1])?;
    Ok(Value::Int(with_width_index(handle, |index| {
        width_index_char_to_byte(index, char_idx)
    })))
}
pub fn rt_rank_select_free(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_rank_select_free expects 1 argument".to_string(),
        ));
    }
    let handle = expect_index_i64("rt_rank_select_free", &args[0])?;
    remove_width_index(handle);
    Ok(Value::Nil)
}


// ---------------------------------------------------------------------------
// Separable box blur of one rect: interpreter twin of
// rt_engine2d_box_blur_rect_u32 in src/runtime/runtime_simd_dispatch.c and of
// oracle_box_blur_rect in src/lib/common/gpu/engine2d/scalar_oracle.spl.
//
// The window is clipped to the source, the divisor is the number of samples
// inside it, and every channel (alpha included) is a truncating integer mean;
// the vertical pass averages the truncated horizontal pixels. Both passes are
// "sum n byte rows, divide by n" with n <= 9, written as two flat loops so the
// compiler vectorizes them. (x * (65536/n + 1)) >> 16 == x / n for every
// x <= 255 * n with n <= 16.
// ---------------------------------------------------------------------------

const BOX_BLUR_MAX_RADIUS: i64 = 4;

fn box_blur_mean_rows(out: &mut [u8], rows: &[&[u8]], acc: &mut [u16]) {
    let len = out.len();
    let acc = &mut acc[..len];
    acc.fill(0);
    for row in rows {
        for (a, &b) in acc.iter_mut().zip(row[..len].iter()) {
            *a += b as u16;
        }
    }
    let n = rows.len() as u32;
    if n == 1 {
        for (o, &a) in out.iter_mut().zip(acc.iter()) {
            *o = a as u8;
        }
        return;
    }
    let recip = 65536 / n + 1;
    for (o, &a) in out.iter_mut().zip(acc.iter()) {
        *o = ((a as u32 * recip) >> 16) as u8;
    }
}

/// Blur the rect (x, y, w, h) of a `src_w` x `src_h` image with radius `r`.
/// The caller has checked that the rect is non-empty and inside the source
/// and that `r` is in 1..=BOX_BLUR_MAX_RADIUS.
fn box_blur_rect(src: &[u32], src_w: i64, src_h: i64, x: i64, y: i64, w: i64, h: i64, r: i64) -> Vec<u32> {
    let taps = 2 * r + 1;
    let rows = h + 2 * r;
    let tw = w + 2 * r;
    let row_bytes = w as usize * 4;
    let mut horizontal = vec![0u8; row_bytes * rows as usize];
    let mut line = vec![0u8; tw as usize * 4];
    let mut acc = vec![0u16; tw as usize * 4];
    // `line` column c is source column x - r + c; [c0, c1) lies inside it.
    let c0 = (r - x).max(0);
    let c1 = (src_w - x + r).min(tw);
    // Output pixels [full0, full1) have their whole window inside the source.
    let full0 = c0;
    let full1 = (c1 - 2 * r).max(full0);
    for j in 0..rows {
        let fy = y - r + j;
        if fy < 0 || fy >= src_h {
            continue;
        }
        let srow = &src[(fy * src_w) as usize..((fy + 1) * src_w) as usize];
        for c in c0..c1 {
            let at = c as usize * 4;
            line[at..at + 4].copy_from_slice(&srow[(x - r + c) as usize].to_le_bytes());
        }
        let hrow = &mut horizontal[j as usize * row_bytes..(j as usize + 1) * row_bytes];
        if full1 > full0 {
            let from = full0 as usize * 4;
            let len = (full1 - full0) as usize * 4;
            let views: Vec<&[u8]> = (0..taps as usize)
                .map(|k| &line[from + k * 4..from + k * 4 + len])
                .collect();
            box_blur_mean_rows(&mut hrow[from..from + len], &views, &mut acc);
        }
        for px in (0..w).filter(|px| *px < full0 || *px >= full1) {
            let lo = px.max(c0);
            let hi = (px + taps).min(c1);
            let n = (hi - lo) as u32;
            for ch in 0..4usize {
                let sum: u32 = (lo..hi).map(|c| line[c as usize * 4 + ch] as u32).sum();
                hrow[px as usize * 4 + ch] = (sum / n) as u8;
            }
        }
    }
    let mut out = Vec::with_capacity((w * h) as usize);
    let mut orow = vec![0u8; row_bytes];
    for py in 0..h {
        let views: Vec<&[u8]> = (py..py + taps)
            .filter(|j| (0..src_h).contains(&(y - r + j)))
            .map(|j| &horizontal[j as usize * row_bytes..(j as usize + 1) * row_bytes])
            .collect();
        box_blur_mean_rows(&mut orow, &views, &mut acc);
        out.extend(orow.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])));
    }
    out
}

/// rt_engine2d_box_blur_rect_u32(src, src_w, rect_xy, rect_wh, radius) -> [u32]?
/// `rect_xy` is `x << 32 | y`, `rect_wh` is `w << 32 | h`. Returns the w * h
/// blurred pixels, or nil when the rect is empty, not inside the source, or
/// the radius is outside 1..=4 (the caller then runs its scalar path).
pub fn rt_engine2d_box_blur_rect_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_engine2d_box_blur_rect_u32 expects 5 arguments (src, src_w, rect_xy, rect_wh, radius)".to_string(),
        ));
    }
    let src_w = require_u64_value("rt_engine2d_box_blur_rect_u32(src_w)", &args[1])? as i64;
    let rect_xy = require_u64_value("rt_engine2d_box_blur_rect_u32(rect_xy)", &args[2])? as i64;
    let rect_wh = require_u64_value("rt_engine2d_box_blur_rect_u32(rect_wh)", &args[3])? as i64;
    let radius = require_u64_value("rt_engine2d_box_blur_rect_u32(radius)", &args[4])? as i64;
    if src_w <= 0 || rect_xy < 0 || rect_wh < 0 || !(1..=BOX_BLUR_MAX_RADIUS).contains(&radius) {
        return Ok(Value::Nil);
    }
    let src = unpack_u32_array("rt_engine2d_box_blur_rect_u32(src)", &args[0])?;
    let len = src.len() as i64;
    let src_h = len / src_w;
    let (x, y) = (rect_xy >> 32, rect_xy & 0xFFFF_FFFF);
    let (w, h) = (rect_wh >> 32, rect_wh & 0xFFFF_FFFF);
    if src_h <= 0 || src_h * src_w != len || w <= 0 || h <= 0 || x + w > src_w || y + h > src_h {
        return Ok(Value::Nil);
    }
    Ok(pack_u32_array(box_blur_rect(&src, src_w, src_h, x, y, w, h, radius)))
}

// Image scale rows and the gradient ramp: interpreter twins of the C kernels
// in src/runtime/runtime_simd_dispatch.c, sharing the Rust runtime lane's
// rule functions (oracle_scale_nearest_row, oracle_scale_bilinear_row,
// oracle_gradient_ramp_span in scalar_oracle.spl).

fn row_kernel_arg(name: &str, args: &[Value], at: usize) -> Result<i64, CompileError> {
    Ok(require_u64_value(name, &args[at])? as i64)
}

/// rt_engine2d_scale_nearest_row_u32(src, src_w, sy, dst_w) -> [u32]?
pub fn rt_engine2d_scale_nearest_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    const NAME: &str = "rt_engine2d_scale_nearest_row_u32";
    if args.len() != 4 {
        return Err(CompileError::runtime(format!("{NAME} expects 4 arguments (src, src_w, sy, dst_w)")));
    }
    let src = unpack_u32_array(NAME, &args[0])?;
    let row = sffi_scale_nearest_row(
        &src,
        row_kernel_arg(NAME, args, 1)?,
        row_kernel_arg(NAME, args, 2)?,
        row_kernel_arg(NAME, args, 3)?,
    );
    Ok(row.map(pack_u32_array).unwrap_or(Value::Nil))
}

/// rt_engine2d_scale_bilinear_row_u32(src, src_w, rows_y01, wy, dst_w) -> [u32]?
pub fn rt_engine2d_scale_bilinear_row_u32(args: &[Value]) -> Result<Value, CompileError> {
    const NAME: &str = "rt_engine2d_scale_bilinear_row_u32";
    if args.len() != 5 {
        return Err(CompileError::runtime(format!(
            "{NAME} expects 5 arguments (src, src_w, rows_y01, wy, dst_w)"
        )));
    }
    let rows_y01 = row_kernel_arg(NAME, args, 2)?;
    if rows_y01 < 0 {
        return Ok(Value::Nil);
    }
    let src = unpack_u32_array(NAME, &args[0])?;
    let row = sffi_scale_bilinear_row(
        &src,
        row_kernel_arg(NAME, args, 1)?,
        rows_y01 >> 32,
        rows_y01 & 0xFFFF_FFFF,
        row_kernel_arg(NAME, args, 3)?,
        row_kernel_arg(NAME, args, 4)?,
    );
    Ok(row.map(pack_u32_array).unwrap_or(Value::Nil))
}

/// rt_engine2d_gradient_ramp_span_u32(left, right, count) -> [u32]?
pub fn rt_engine2d_gradient_ramp_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    const NAME: &str = "rt_engine2d_gradient_ramp_span_u32";
    if args.len() != 3 {
        return Err(CompileError::runtime(format!("{NAME} expects 3 arguments (left, right, count)")));
    }
    let row = sffi_gradient_ramp_span(
        row_kernel_arg(NAME, args, 0)? as u32,
        row_kernel_arg(NAME, args, 1)? as u32,
        row_kernel_arg(NAME, args, 2)?,
    );
    Ok(row.map(pack_u32_array).unwrap_or(Value::Nil))
}

#[cfg(test)]
mod box_blur_tests {
    use super::*;

    /// Per-pixel definition, no shared code with the kernel.
    fn reference(src: &[u32], src_w: i64, src_h: i64, x: i64, y: i64, w: i64, h: i64, r: i64) -> Vec<u32> {
        let mean = |pixels: &[u32]| -> u32 {
            let n = pixels.len() as u32;
            (0..4).fold(0u32, |acc, ch| {
                let sum: u32 = pixels.iter().map(|p| (p >> (ch * 8)) & 255).sum();
                acc | ((sum / n) << (ch * 8))
            })
        };
        let horizontal = |px: i64, fy: i64| -> u32 {
            let window: Vec<u32> = (x + px - r..=x + px + r)
                .filter(|fx| (0..src_w).contains(fx))
                .map(|fx| src[(fy * src_w + fx) as usize])
                .collect();
            mean(&window)
        };
        let mut out = Vec::new();
        for py in 0..h {
            for px in 0..w {
                let column: Vec<u32> = (y + py - r..=y + py + r)
                    .filter(|fy| (0..src_h).contains(fy))
                    .map(|fy| horizontal(px, fy))
                    .collect();
                out.push(mean(&column));
            }
        }
        out
    }

    #[test]
    fn box_blur_matches_the_per_pixel_definition_at_edges_and_inside() {
        let (src_w, src_h) = (41i64, 23i64);
        let mut seed = 0x9E37_79B9u32;
        let src: Vec<u32> = (0..src_w * src_h)
            .map(|i| {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                if i % 31 == 0 { 0xFFFF_FFFF } else if i % 29 == 0 { 0 } else { seed }
            })
            .collect();
        let mut checked = 0usize;
        for r in 1..=BOX_BLUR_MAX_RADIUS {
            for (x, y, w, h) in [(0, 0, 41, 23), (0, 0, 1, 1), (40, 22, 1, 1), (3, 2, 17, 9), (30, 15, 11, 8), (1, 0, 33, 1)] {
                let got = box_blur_rect(&src, src_w, src_h, x, y, w, h, r);
                assert_eq!(got, reference(&src, src_w, src_h, x, y, w, h, r), "r={r} rect=({x},{y},{w},{h})");
                checked += got.len();
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn box_blur_reciprocal_divide_is_exact_for_every_reachable_sum() {
        for n in 2u32..=9 {
            let recip = 65536 / n + 1;
            for x in 0..=255 * n {
                assert_eq!((x * recip) >> 16, x / n, "x={x} n={n}");
            }
        }
    }

    #[test]
    fn box_blur_extern_refuses_bad_geometry_with_nil() {
        let src = pack_u32_array(vec![0xFF00_00FFu32; 12]);
        let int = |v: i64| Value::Int(v);
        let call = |src_w: i64, xy: i64, wh: i64, r: i64| {
            rt_engine2d_box_blur_rect_u32(&[src.clone(), int(src_w), int(xy), int(wh), int(r)]).unwrap()
        };
        assert!(matches!(call(4, 0, (4 << 32) | 3, 1), Value::Array(_)));
        assert!(matches!(call(4, 0, (4 << 32) | 3, 5), Value::Nil));
        assert!(matches!(call(4, 0, (5 << 32) | 3, 1), Value::Nil));
        assert!(matches!(call(5, 0, (4 << 32) | 2, 1), Value::Nil));
    }
}

#[cfg(test)]
mod engine2d_span_tests {
    use super::*;

    #[test]
    fn const_span_pct_matches_per_pixel_solid_rule() {
        for pct in 0..=100i32 {
            for &src in &[0xFF00_0000u32, 0xFFFF_0000, 0x1280_E507, 0xFFFF_FFFF] {
                let dsts: Vec<u32> = (0..256u32).step_by(15).map(|v| 0x4000_0000 | (v << 16) | ((255 - v) << 8) | (v / 2)).collect();
                let mut span = dsts.clone();
                blend_const_span_pct_scalar(&mut span, src, pct);
                for (i, &d) in dsts.iter().enumerate() {
                    let want = if pct >= 100 {
                        src
                    } else if pct <= 0 {
                        d
                    } else {
                        let a = ((pct as u32) * 255 + 50) / 100;
                        engine2d_blend_pixel_u32((a << 24) | (src & 0x00FF_FFFF), d | 0xFF00_0000, true)
                    };
                    assert_eq!(span[i], want, "pct={pct} src={src:#x} dst={d:#x}");
                }
            }
        }
        // Chrome 159 cell: rgba(0,0,0,0.4) over rgb(128,128,128) = #4d4d4d.
        let mut cell = [0xFF80_8080u32];
        blend_const_span_pct_scalar(&mut cell, 0xFF00_0000, 40);
        assert_eq!(cell[0], 0xFF4D_4D4D);
    }

    use super::{pack_u32_array, rt_engine2d_simd_blend_row_u32, rt_engine2d_simd_copy_span_u32, unpack_u32_array};
    use crate::value::Value;

    #[test]
    fn copy_span_preserves_adjacent_pixels_and_rejects_negative_bounds() {
        let dst = pack_u32_array(vec![0; 8]);
        let src = pack_u32_array(vec![10, 11, 12, 13, 14, 15, 16, 17]);
        let copied = rt_engine2d_simd_copy_span_u32(&[dst, Value::Int(2), src, Value::Int(3), Value::Int(4)]).unwrap();
        assert_eq!(
            unpack_u32_array("copied", &copied).unwrap(),
            vec![0, 0, 13, 14, 15, 16, 0, 0]
        );

        let truncated = rt_engine2d_simd_copy_span_u32(&[
            copied.clone(),
            Value::Int(6),
            pack_u32_array(vec![10, 11, 12, 13, 14, 15, 16, 17]),
            Value::Int(6),
            Value::Int(8),
        ])
        .unwrap();
        assert_eq!(
            unpack_u32_array("truncated", &truncated).unwrap(),
            vec![0, 0, 13, 14, 15, 16, 16, 17]
        );

        let unchanged = rt_engine2d_simd_copy_span_u32(&[
            truncated.clone(),
            Value::Int(-1),
            truncated,
            Value::Int(0),
            Value::Int(2),
        ])
        .unwrap();
        assert_eq!(
            unpack_u32_array("unchanged", &unchanged).unwrap(),
            vec![0, 0, 13, 14, 15, 16, 16, 17]
        );
    }

    #[test]
    fn blend_row_preserves_straight_alpha_and_packed_pixels() {
        let dst = pack_u32_array(vec![0x0000_0000, 0x8000_00ff, 0x0011_2233]);
        let src = pack_u32_array(vec![0x80ff_ffff, 0x80ff_0000, 0x0000_0000]);
        let blended = rt_engine2d_simd_blend_row_u32(&[dst, src]).unwrap();
        assert_eq!(
            unpack_u32_array("blended", &blended).unwrap(),
            vec![0x80ff_ffff, 0xc0aa_0055, 0x0011_2233]
        );
    }
}

#[cfg(test)]
mod aes_bridge_contract_tests {
    use super::{
        expect_byte_array, rt_aes128_decrypt_block_pure, rt_aes128_encrypt_block_pure, rt_aes256_encrypt_block_pure,
        rt_tls13_aes128_gcm_decrypt, rt_tls13_aes128_gcm_encrypt, rt_tls13_aes256_gcm_decrypt,
        rt_tls13_aes256_gcm_encrypt, rt_ssh_aes256_gcm_decrypt_packet_v2,
    };
    use crate::value::Value;

    #[test]
    fn pure_block_bridges_reject_bad_lengths_instead_of_fabricating_bytes() {
        let empty = Value::byte_array(vec![]);
        let block = Value::byte_array(vec![0; 16]);
        assert!(rt_aes128_encrypt_block_pure(&[empty.clone(), block.clone()]).is_err());
        assert!(rt_aes128_decrypt_block_pure(&[empty.clone(), block.clone()]).is_err());
        assert!(rt_aes256_encrypt_block_pure(&[empty, block]).is_err());
    }

    #[test]
    fn aes128_zero_vector_returns_the_fips197_ciphertext() {
        let zero = Value::byte_array(vec![0; 16]);
        let cipher = rt_aes128_encrypt_block_pure(&[zero.clone(), zero]).unwrap();
        assert_eq!(
            expect_byte_array("cipher", &cipher).unwrap(),
            [0x66, 0xe9, 0x4b, 0xd4, 0xef, 0x8a, 0x2c, 0x3b, 0x88, 0x4c, 0xfa, 0x59, 0xca, 0x34, 0x2b, 0x2e,]
        );
    }

    #[test]
    fn tls_aes_gcm_bridges_reject_invalid_shapes_instead_of_empty_payloads() {
        let empty = Value::byte_array(vec![]);
        let nonce = Value::byte_array(vec![0; 12]);
        let block = Value::byte_array(vec![0; 16]);
        assert!(rt_tls13_aes128_gcm_encrypt(&[empty.clone(), nonce.clone(), empty.clone(), empty.clone(),]).is_err());
        assert!(rt_tls13_aes256_gcm_encrypt(&[empty.clone(), nonce.clone(), empty.clone(), empty.clone(),]).is_err());
        assert!(rt_tls13_aes128_gcm_decrypt(&[
            empty.clone(),
            nonce.clone(),
            empty.clone(),
            empty.clone(),
            block.clone(),
        ])
        .is_err());
        assert!(rt_tls13_aes256_gcm_decrypt(&[empty.clone(), nonce, empty.clone(), empty, block]).is_err());
    }

    #[test]
    fn ssh_gcm_v2_invalid_input_is_tagged_not_an_empty_payload() {
        let empty = Value::byte_array(vec![]);
        let result =
            rt_ssh_aes256_gcm_decrypt_packet_v2(&[empty.clone(), empty.clone(), Value::Int(0), empty]).unwrap();
        assert_eq!(expect_byte_array("ssh v2 result", &result).unwrap(), [0x00]);
    }

    #[test]
    fn ssh_gcm_v2_distinguishes_auth_failure_malformed_input_and_success() {
        let key = vec![7u8; 32];
        let iv = vec![9u8; 12];
        let body = [1u8, 0x11, 0x22, 0x33, 0x00];
        let aad = (body.len() as u32).to_be_bytes();
        let mut packet = aad.to_vec();
        packet.extend_from_slice(&super::aes256_gcm_encrypt_bytes(&key, &iv, &body, &aad).expect("gcm"));
        let call = |k: &[u8], v: &[u8], p: &[u8]| {
            let out = rt_ssh_aes256_gcm_decrypt_packet_v2(&[
                Value::byte_array(k.to_vec()),
                Value::byte_array(v.to_vec()),
                Value::Int(0),
                Value::byte_array(p.to_vec()),
            ])
            .unwrap();
            expect_byte_array("ssh v2 result", &out).unwrap()
        };
        assert_eq!(call(&key, &iv, &packet), [0x11, 0x22, 0x33, 0x02]);
        let mut tampered = packet.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 1;
        assert_eq!(call(&key, &iv, &tampered), [0x01]);
        assert_eq!(call(&key[..16], &iv, &packet), [0x00]);
        assert_eq!(call(&key, &iv, &packet[..3]), [0x00]);
    }
}

// --- CPU identity / CPUID -------------------------------------------------
//
// `src/compiler/30.types/simd_capabilities.spl` declares these four as
// `extern fn`, and the ONLY definitions in the tree were in
// `src/runtime/runtime_native.c`. Interpreter mode never links that C, so
// `detect_capabilities()` died with `unknown extern function:
// rt_cpu_is_x86_64` and took 12 of the 14 examples in
// `test/01_unit/compiler/native/simd_capabilities_spec.spl` with it.
// See doc/08_tracking/bug/interpreter_raw_array_and_glob_import_gaps_2026-08-21.md item 6.
//
// The arch predicates deliberately mirror the C's COMPILE-TIME `#if
// defined(__x86_64__)` with `cfg!(target_arch = ...)`, not a runtime host
// probe. That distinction is the reason the record rejected a pure-Simple
// `host_arch()` workaround: under cross-compilation the target arch and the
// running host disagree, and this predicate must answer for the target.

/// `rt_cpu_is_x86_64() -> i32` — 1 when built for x86_64, else 0.
pub fn rt_cpu_is_x86_64(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_cpu_is_x86_64", args)?;
    Ok(Value::Int(if cfg!(target_arch = "x86_64") { 1 } else { 0 }))
}

/// `rt_cpu_is_aarch64() -> i32` — 1 when built for aarch64, else 0.
pub fn rt_cpu_is_aarch64(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_cpu_is_aarch64", args)?;
    Ok(Value::Int(if cfg!(target_arch = "aarch64") { 1 } else { 0 }))
}

/// `rt_cpu_is_riscv64() -> i32` — 1 when built for 64-bit RISC-V, else 0.
pub fn rt_cpu_is_riscv64(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_cpu_is_riscv64", args)?;
    Ok(Value::Int(if cfg!(target_arch = "riscv64") { 1 } else { 0 }))
}

/// `rt_cpuid(leaf: i32, subleaf: i32) -> (i32, i32, i32, i32)` — raw CPUID
/// registers (eax, ebx, ecx, edx).
///
/// Off x86_64 this returns all zeros, exactly like the C implementation's
/// `#else` branch, so a caller on another arch reads "no features" rather
/// than failing — the arch predicates above are what gate the call.
pub fn rt_cpuid(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::semantic(format!(
            "rt_cpuid expects 2 arguments (leaf, subleaf), got {}",
            args.len()
        )));
    }
    let leaf = args[0].as_int()? as u32;
    let subleaf = args[1].as_int()? as u32;

    #[cfg(target_arch = "x86_64")]
    let (a, b, c, d) = {
        // SAFETY: `__cpuid_count` is always available on x86_64, and CPUID
        // with an out-of-range leaf is defined to return the highest
        // supported leaf's data rather than fault.
        let r = unsafe { std::arch::x86_64::__cpuid_count(leaf, subleaf) };
        (r.eax as i32, r.ebx as i32, r.ecx as i32, r.edx as i32)
    };
    #[cfg(not(target_arch = "x86_64"))]
    let (a, b, c, d) = {
        let _ = (leaf, subleaf);
        (0i32, 0i32, 0i32, 0i32)
    };

    Ok(Value::Tuple(vec![
        Value::Int(a as i64),
        Value::Int(b as i64),
        Value::Int(c as i64),
        Value::Int(d as i64),
    ]))
}

/// `rt_xgetbv(index: i32) -> i64` — raw x86 extended-control-register value.
/// Callers must first prove CPUID.OSXSAVE; off x86 this returns zero.
pub fn rt_xgetbv(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(format!(
            "rt_xgetbv expects 1 argument, got {}",
            args.len()
        )));
    }
    let index = args[0].as_int()? as u32;

    #[cfg(target_arch = "x86_64")]
    let value = {
        // SAFETY: simd_capabilities.spl calls this only after CPUID.OSXSAVE.
        unsafe { std::arch::x86_64::_xgetbv(index) as i64 }
    };
    #[cfg(not(target_arch = "x86_64"))]
    let value = {
        let _ = index;
        0i64
    };

    Ok(Value::Int(value))
}

// --- Host SIMD probes (interpreter twins) --------------------------------
//
// `src/compiler/30.types/simd_capabilities.spl` also declares these six as
// `extern fn`. They had C (runtime_native.c) and Rust-runtime
// (simple_runtime::value::sffi::env_process) owners but no interpreter twin, so
// the seed's hybrid-interp native-build worker died in native_compile with
// `semantic: unknown extern function: rt_is_darwin_arm64` (Phase 2 hello,
// 2026-10-31). Each twin delegates to the Rust-runtime owner, so the
// interpreter answers exactly what compiled code answers on the same host.
use simple_runtime::value::sffi::env_process as host_probe;

/// `rt_getauxval(key: i64) -> i64` — Linux auxv lookup, 0 elsewhere.
pub fn rt_getauxval(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(format!(
            "rt_getauxval expects 1 argument, got {}",
            args.len()
        )));
    }
    Ok(Value::Int(host_probe::rt_getauxval(args[0].as_int()?)))
}

/// `rt_is_darwin_arm64() -> bool`.
pub fn rt_is_darwin_arm64(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_is_darwin_arm64", args)?;
    Ok(Value::Bool(host_probe::rt_is_darwin_arm64()))
}

/// `rt_sysctlbyname_i32(name: text) -> i32` — a 32-bit Darwin sysctl, 0 when
/// absent, not 32-bit, off Darwin, or for a name of 128+ bytes (the runtime
/// owners' bound).
pub fn rt_sysctlbyname_i32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(format!(
            "rt_sysctlbyname_i32 expects 1 argument, got {}",
            args.len()
        )));
    }
    let name: String = match &args[0] {
        Value::Str(s) => s.as_ref().to_string(),
        other => {
            return Err(CompileError::semantic(format!(
                "rt_sysctlbyname_i32: argument must be text, got {other:?}"
            )))
        }
    };
    Ok(Value::Int(sysctlbyname_i32_host(&name) as i64))
}

#[cfg(target_os = "macos")]
fn sysctlbyname_i32_host(name: &str) -> i32 {
    if name.is_empty() || name.len() >= 128 {
        return 0;
    }
    let key = match std::ffi::CString::new(name) {
        Ok(key) => key,
        Err(_) => return 0,
    };
    let mut value = 0i32;
    let mut value_len = std::mem::size_of::<i32>();
    // SAFETY: key is a NUL-terminated C string; value/value_len point at live
    // locals sized for one i32; no new value is written (null, 0).
    let rc = unsafe {
        libc::sysctlbyname(
            key.as_ptr(),
            (&mut value as *mut i32).cast(),
            &mut value_len,
            std::ptr::null_mut(),
            0,
        )
    };
    if rc == 0 && value_len == std::mem::size_of::<i32>() {
        value
    } else {
        0
    }
}

#[cfg(not(target_os = "macos"))]
fn sysctlbyname_i32_host(_name: &str) -> i32 {
    0
}

/// `rt_riscv_read_vlenb() -> i32` — RVV vlenb, 0 without the V extension.
pub fn rt_riscv_read_vlenb(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_riscv_read_vlenb", args)?;
    Ok(Value::Int(host_probe::rt_riscv_read_vlenb() as i64))
}

/// `rt_sve_read_vl_bytes() -> i32` — SVE VL via `rdvl`, 0 without SVE.
pub fn rt_sve_read_vl_bytes(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_sve_read_vl_bytes", args)?;
    Ok(Value::Int(host_probe::rt_sve_read_vl_bytes() as i64))
}

/// `rt_riscv_has_v_ext() -> bool`.
pub fn rt_riscv_has_v_ext(args: &[Value]) -> Result<Value, CompileError> {
    expect_no_args("rt_riscv_has_v_ext", args)?;
    Ok(Value::Bool(host_probe::rt_riscv_has_v_ext()))
}

/// `rt_riscv_hwprobe(key: i64) -> i64` — 0 without the Linux RISC-V syscall.
pub fn rt_riscv_hwprobe(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(format!(
            "rt_riscv_hwprobe expects 1 argument, got {}",
            args.len()
        )));
    }
    Ok(Value::Int(host_probe::rt_riscv_hwprobe(args[0].as_int()?)))
}

/// `rt_cuda_sm_version(device: i32) -> i32` — 0 (no CUDA probe), matching
/// both runtime owners.
pub fn rt_cuda_sm_version(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::semantic(format!(
            "rt_cuda_sm_version expects 1 argument, got {}",
            args.len()
        )));
    }
    Ok(Value::Int(host_probe::rt_cuda_sm_version(args[0].as_int()? as i32) as i64))
}

#[cfg(test)]
mod host_probe_tests {
    use super::*;

    #[test]
    fn darwin_arm64_matches_target() {
        let expected = cfg!(all(target_os = "macos", target_arch = "aarch64"));
        assert!(matches!(rt_is_darwin_arm64(&[]).unwrap(), Value::Bool(b) if b == expected));
    }

    #[test]
    fn sysctlbyname_reads_a_real_key_on_darwin_and_zero_elsewhere() {
        let ncpu = rt_sysctlbyname_i32(&[Value::text("hw.ncpu")]).unwrap();
        let missing = rt_sysctlbyname_i32(&[Value::text("simple.no.such.key")]).unwrap();
        let long = rt_sysctlbyname_i32(&[Value::text(&"x".repeat(200))]).unwrap();
        assert!(matches!(missing, Value::Int(0)));
        assert!(matches!(long, Value::Int(0)));
        if cfg!(target_os = "macos") {
            assert!(matches!(ncpu, Value::Int(n) if n > 0));
        } else {
            assert!(matches!(ncpu, Value::Int(0)));
        }
        assert!(rt_sysctlbyname_i32(&[Value::Int(1)]).is_err());
    }

    #[test]
    fn remaining_probes_answer_like_the_runtime_owner() {
        assert!(matches!(rt_getauxval(&[Value::Int(0x7fff_ffff)]).unwrap(), Value::Int(0)));
        assert!(matches!(rt_cuda_sm_version(&[Value::Int(0)]).unwrap(), Value::Int(0)));
        let vlenb = rt_riscv_read_vlenb(&[]).unwrap();
        assert!(matches!(vlenb, Value::Int(n) if n >= 0));
        assert!(matches!(rt_riscv_has_v_ext(&[]).unwrap(), Value::Bool(_)));
        assert!(matches!(rt_riscv_hwprobe(&[Value::Int(-2)]).unwrap(), Value::Int(0)));
        assert!(rt_is_darwin_arm64(&[Value::Int(1)]).is_err());
    }
}

// ---------------------------------------------------------------------------
// Percent-opacity constant-colour span blend (web renderer row kernel).
//
// `rt_engine2d_simd_blend_const_span_u32` blends with STRAIGHT-ALPHA src-over
// (/255, +128 rounding, alpha taken from the colour). The web renderer's
// `blend_opacity` instead blends by an integer PERCENT (/100, +50 rounding),
// so the two are not interchangeable — substituting one for the other shifts
// every rendered pixel. This kernel exists because the renderer's row loop
// needs the percent semantics, bit for bit.
//
// The body is deliberately a plain indexed loop over a `&mut [u32]`: that is
// the shape LLVM auto-vectorizes, and the `blend_const_span_pct_avx512`
// wrapper below re-emits it under `avx512bw` so a capable host gets ZMM-width
// codegen without any hand-written intrinsics to get wrong. Correctness is
// therefore identical across all three paths by construction — they are the
// same source loop compiled three ways.
// ---------------------------------------------------------------------------

/// The percent blend over a span. MUST stay bit-identical to `blend_opacity`
/// in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl`
/// and the C kernel `rt_engine2d_blend_const_span_pct_u32`: the percent
/// becomes a = round(pct*255/100), dst is treated as opaque, and each channel
/// is Chrome's solid rule round(s*a/255) + ((d*(256-a)) >> 8) (the same
/// result as `engine2d_blend_pixel_u32(.., true)`). The constant source terms
/// are hoisted so the loop body is branch-free and widens.
#[inline(always)]
fn blend_const_span_pct_scalar(dst: &mut [u32], src: u32, opacity_pct: i32) {
    if opacity_pct >= 100 {
        dst.fill(src);
        return;
    }
    if opacity_pct <= 0 {
        return;
    }
    let a = ((opacity_pct as u32) * 255 + 50) / 100;
    let inv = 256 - a;
    let sr = (((src >> 16) & 0xFF) * a + 127) / 255;
    let sg = (((src >> 8) & 0xFF) * a + 127) / 255;
    let sb = ((src & 0xFF) * a + 127) / 255;
    for d in dst.iter_mut() {
        let v = *d;
        let r = sr + ((((v >> 16) & 0xFF) * inv) >> 8);
        let g = sg + ((((v >> 8) & 0xFF) * inv) >> 8);
        let b = sb + (((v & 0xFF) * inv) >> 8);
        *d = 0xFF00_0000 | (r << 16) | (g << 8) | b;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
unsafe fn blend_const_span_pct_avx512(dst: &mut [u32], src: u32, opacity_pct: i32) {
    blend_const_span_pct_scalar(dst, src, opacity_pct);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn blend_const_span_pct_avx2(dst: &mut [u32], src: u32, opacity_pct: i32) {
    blend_const_span_pct_scalar(dst, src, opacity_pct);
}

/// Dispatch on the widest admitted host tier. Every path runs the same source
/// loop, so this can change speed but never results.
fn blend_const_span_pct_dispatch(dst: &mut [u32], src: u32, opacity_pct: i32) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512bw") && std::is_x86_feature_detected!("avx512f") {
            // SAFETY: guarded by the runtime feature probe immediately above.
            unsafe { blend_const_span_pct_avx512(dst, src, opacity_pct) };
            return;
        }
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: guarded by the runtime feature probe immediately above.
            unsafe { blend_const_span_pct_avx2(dst, src, opacity_pct) };
            return;
        }
    }
    blend_const_span_pct_scalar(dst, src, opacity_pct);
}

/// Interpreter bridge: blend one constant colour over `dst[offset..offset+count)`
/// at an integer percent opacity. Interpreter arrays are immutable Arc values,
/// so the updated destination array is returned.
pub fn rt_engine2d_blend_const_span_pct_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_engine2d_blend_const_span_pct_u32 expects 5 arguments (dst, offset, count, color, opacity_pct)"
                .to_string(),
        ));
    }
    // Returns ONLY the blended span, never the whole destination.
    //
    // The first cut unpacked and repacked the ENTIRE framebuffer, and
    // fb_rect_opacity_clip calls this once per row — so the cost was
    // O(rows x fb_len) boxed Value copies instead of O(rows x span). The
    // original benchmark used rect == whole buffer, which hid it completely.
    // Re-measured with a 10x50 rect on a 1920x384 buffer: 1214 ms against the
    // scalar loop's 1116 ms, i.e. a REGRESSION on the shape that actually
    // occurs. Returning just the span removes the fb_len term entirely.
    let offset_raw = require_u64_value("rt_engine2d_blend_const_span_pct_u32(offset)", &args[1])? as i64;
    let count_raw = require_u64_value("rt_engine2d_blend_const_span_pct_u32(count)", &args[2])? as i64;
    let color = require_u32_value("rt_engine2d_blend_const_span_pct_u32(color)", &args[3])?;
    let opacity_pct = require_u64_value("rt_engine2d_blend_const_span_pct_u32(opacity_pct)", &args[4])? as i64;

    if offset_raw < 0 || count_raw <= 0 {
        return Ok(pack_u32_array(Vec::new()));
    }
    let offset = offset_raw as usize;
    // Read only the requested window out of the destination.
    let mut span = unpack_u32_window("rt_engine2d_blend_const_span_pct_u32(dst)", &args[0], offset, count_raw as usize)?;
    if span.is_empty() {
        return Ok(pack_u32_array(Vec::new()));
    }
    let pct = opacity_pct.clamp(i32::MIN as i64, i32::MAX as i64) as i32;
    blend_const_span_pct_dispatch(&mut span, color, pct);
    Ok(pack_u32_array(span))
}

/// Unpack `count` elements starting at `offset`, clamped to the array's real
/// length. O(count), not O(len) — the whole point of the span-returning ABI.
fn unpack_u32_window(
    name: &str,
    value: &Value,
    offset: usize,
    count: usize,
) -> Result<Vec<u32>, CompileError> {
    let items = match value {
        Value::Array(items) => items,
        Value::FrozenArray(items) => items,
        other => {
            return Err(CompileError::runtime(format!(
                "{name}: expected [u32] array, got {:?}",
                other
            )))
        }
    };
    if offset >= items.len() {
        return Ok(Vec::new());
    }
    let end = (offset + count).min(items.len());
    items[offset..end]
        .iter()
        .map(|item| require_u32_value(name, item))
        .collect()
}

// ---------------------------------------------------------------------------
// DB row-bitmap word kernels (query execution hot path).
//
// `RowBitmap::and_with` / `or_with` / `and_not` / `count` in
// src/lib/nogc_sync_mut/db/accel.spl are word-wise u32 loops over the row
// bitmap — the innermost work of every filtered scan, posting-list intersect
// and union. In the interpreter each iteration is an interpreted step; these
// kernels replace the whole loop with one call.
//
// `or_with` and `and_not` take explicit word counts because the Simple loops
// treat an index past the end of either operand as a zero word rather than
// clamping the span. The kernels reproduce that exactly instead of shortening
// the result, which would silently drop set rows.
//
// As with the renderer kernel, each tier is the SAME source loop re-emitted
// under `#[target_feature]`, so a wider tier changes speed and never results.
// ---------------------------------------------------------------------------

macro_rules! db_bitmap_tiers {
    ($scalar:ident, $avx512:ident, $avx2:ident, $dispatch:ident, $($arg:ident: $ty:ty),*) => {
        #[cfg(target_arch = "x86_64")]
        #[target_feature(enable = "avx512bw")]
        unsafe fn $avx512(out: &mut [u32], $($arg: $ty),*) { $scalar(out, $($arg),*) }

        #[cfg(target_arch = "x86_64")]
        #[target_feature(enable = "avx2")]
        unsafe fn $avx2(out: &mut [u32], $($arg: $ty),*) { $scalar(out, $($arg),*) }

        fn $dispatch(out: &mut [u32], $($arg: $ty),*) {
            #[cfg(target_arch = "x86_64")]
            {
                if std::is_x86_feature_detected!("avx512bw")
                    && std::is_x86_feature_detected!("avx512f")
                {
                    // SAFETY: guarded by the runtime feature probe above.
                    unsafe { $avx512(out, $($arg),*) };
                    return;
                }
                if std::is_x86_feature_detected!("avx2") {
                    // SAFETY: guarded by the runtime feature probe above.
                    unsafe { $avx2(out, $($arg),*) };
                    return;
                }
            }
            $scalar(out, $($arg),*)
        }
    };
}

#[inline(always)]
fn db_bitmap_and_scalar(out: &mut [u32], lhs: &[u32], rhs: &[u32]) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = lhs[i] & rhs[i];
    }
}
db_bitmap_tiers!(
    db_bitmap_and_scalar,
    db_bitmap_and_avx512,
    db_bitmap_and_avx2,
    db_bitmap_and_dispatch,
    lhs: &[u32],
    rhs: &[u32]
);

#[inline(always)]
fn db_bitmap_or_scalar(out: &mut [u32], lhs: &[u32], rhs: &[u32], lhs_words: usize, rhs_words: usize) {
    // The per-element `if i < words` bounds test is hoisted out of the loop.
    //
    // It is not cosmetic: with the test inside, llvm-objdump showed ZERO zmm
    // instructions in the avx512 variant of this kernel -- a data-dependent
    // branch per lane blocks vectorization outright, so the function was
    // AVX-512 in name only. Splitting the span into a both-operands region and
    // a single-operand tail leaves three straight-line loops LLVM can widen.
    let both = lhs_words.min(rhs_words).min(out.len());
    let (head, tail) = out.split_at_mut(both);
    for (i, o) in head.iter_mut().enumerate() {
        *o = lhs[i] | rhs[i];
    }
    for (k, o) in tail.iter_mut().enumerate() {
        let i = both + k;
        let l = if i < lhs_words { lhs[i] } else { 0 };
        let r = if i < rhs_words { rhs[i] } else { 0 };
        *o = l | r;
    }
}
db_bitmap_tiers!(
    db_bitmap_or_scalar,
    db_bitmap_or_avx512,
    db_bitmap_or_avx2,
    db_bitmap_or_dispatch,
    lhs: &[u32],
    rhs: &[u32],
    lhs_words: usize,
    rhs_words: usize
);

#[inline(always)]
fn db_bitmap_andnot_scalar(out: &mut [u32], lhs: &[u32], rhs: &[u32], rhs_words: usize) {
    // Same hoist as db_bitmap_or_scalar, for the same measured reason: the
    // per-element bounds test left the avx512 variant with zero zmm
    // instructions. Past rhs_words the right operand reads as zero, so
    // `x & !0` is just a copy of the left operand.
    let both = rhs_words.min(out.len());
    let (head, tail) = out.split_at_mut(both);
    for (i, o) in head.iter_mut().enumerate() {
        *o = lhs[i] & !rhs[i];
    }
    for (k, o) in tail.iter_mut().enumerate() {
        *o = lhs[both + k];
    }
}
db_bitmap_tiers!(
    db_bitmap_andnot_scalar,
    db_bitmap_andnot_avx512,
    db_bitmap_andnot_avx2,
    db_bitmap_andnot_dispatch,
    lhs: &[u32],
    rhs: &[u32],
    rhs_words: usize
);

/// Shared prologue: unpack both operands and the word limit, or return Nil so
/// the Simple caller falls back to its scalar twin rather than producing a
/// short bitmap (which would silently drop set rows).
fn db_bitmap_operands(
    name: &str,
    args: &[Value],
    expected: usize,
) -> Result<Option<(Vec<u32>, Vec<u32>, usize)>, CompileError> {
    if args.len() != expected {
        return Err(CompileError::runtime(format!(
            "{name} expects {expected} arguments"
        )));
    }
    let lhs = unpack_u32_array(name, &args[0])?;
    let rhs = unpack_u32_array(name, &args[1])?;
    let limit_raw = require_u64_value(name, &args[2])? as i64;
    if limit_raw < 0 {
        return Ok(None);
    }
    Ok(Some((lhs, rhs, limit_raw as usize)))
}

pub fn rt_db_bitmap_and_u32(args: &[Value]) -> Result<Value, CompileError> {
    let Some((lhs, rhs, limit)) = db_bitmap_operands("rt_db_bitmap_and_u32", args, 3)? else {
        return Ok(Value::Nil);
    };
    if limit > lhs.len() || limit > rhs.len() {
        return Ok(Value::Nil);
    }
    let mut out = vec![0u32; limit];
    db_bitmap_and_dispatch(&mut out, &lhs, &rhs);
    Ok(pack_u32_array(out))
}

pub fn rt_db_bitmap_or_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_db_bitmap_or_u32 expects 5 arguments (lhs, rhs, limit, lhs_words, rhs_words)".to_string(),
        ));
    }
    let Some((lhs, rhs, limit)) = db_bitmap_operands("rt_db_bitmap_or_u32", args, 5)? else {
        return Ok(Value::Nil);
    };
    let lhs_words = (require_u64_value("rt_db_bitmap_or_u32(lhs_words)", &args[3])? as usize).min(lhs.len());
    let rhs_words = (require_u64_value("rt_db_bitmap_or_u32(rhs_words)", &args[4])? as usize).min(rhs.len());
    let mut out = vec![0u32; limit];
    db_bitmap_or_dispatch(&mut out, &lhs, &rhs, lhs_words, rhs_words);
    Ok(pack_u32_array(out))
}

pub fn rt_db_bitmap_andnot_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_db_bitmap_andnot_u32 expects 4 arguments (lhs, rhs, limit, rhs_words)".to_string(),
        ));
    }
    let Some((lhs, rhs, limit)) = db_bitmap_operands("rt_db_bitmap_andnot_u32", args, 4)? else {
        return Ok(Value::Nil);
    };
    if limit > lhs.len() {
        return Ok(Value::Nil);
    }
    let rhs_words = (require_u64_value("rt_db_bitmap_andnot_u32(rhs_words)", &args[3])? as usize).min(rhs.len());
    let mut out = vec![0u32; limit];
    db_bitmap_andnot_dispatch(&mut out, &lhs, &rhs, rhs_words);
    Ok(pack_u32_array(out))
}

// ---------------------------------------------------------------------------
// Byte-span scan kernels (HTTP request parsing, DB span compare).
//
// `simd_find_byte` / `simd_bytes_equal` in src/lib/common/simd_scan.spl back
// the HTTP request-line and header scan (http_core.spl:_crlf_from) and the DB
// span compare (db/accel.spl:byte_span_equals). Their FixedVec implementation
// is both wrong and ~25x slower than scalar (see
// doc/08_tracking/bug/fixedvec_splat_boxing_mismatch_breaks_simd_scan_2026-09-13.md),
// so the public entry points currently run the scalar oracle.
//
// These kernels are the native alternative: the whole scan happens in one call
// instead of one interpreted step per byte. Same tiering discipline as the
// other kernels here — one source loop, three `#[target_feature]` emissions,
// so the tier changes speed and never results.
//
// NOTE the cost model: the interpreter stores arrays as Vec<Value>, so the
// unpack is O(n) boxed reads before the scan. Whether that pays for itself is
// an empirical question per call site, not an assumption — measure before
// routing a hot path through these.
// ---------------------------------------------------------------------------

#[inline(always)]
fn find_byte_scalar(hay: &[u8], needle: u8) -> i64 {
    // Chunked rather than `iter().position()`.
    //
    // `position` is an EARLY-EXIT loop: every iteration may leave the loop, so
    // LLVM cannot widen it, and llvm-objdump confirmed the avx512 variant of
    // this kernel contained ZERO zmm instructions -- AVX-512 in name only,
    // while the three sibling kernels here genuinely vectorized.
    //
    // The fix is the standard memchr shape: fold a whole chunk into one
    // "any match" flag with NO branch inside the fold, so the fold vectorizes,
    // and only pay a scalar scan for the single chunk that actually hits.
    const CHUNK: usize = 64;
    let mut base = 0usize;
    while base + CHUNK <= hay.len() {
        let block = &hay[base..base + CHUNK];
        let mut hit = 0u8;
        for &b in block {
            hit |= (b == needle) as u8;
        }
        if hit != 0 {
            for (k, &b) in block.iter().enumerate() {
                if b == needle {
                    return (base + k) as i64;
                }
            }
        }
        base += CHUNK;
    }
    for (k, &b) in hay[base..].iter().enumerate() {
        if b == needle {
            return (base + k) as i64;
        }
    }
    -1
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
unsafe fn find_byte_avx512(hay: &[u8], needle: u8) -> i64 { find_byte_scalar(hay, needle) }

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn find_byte_avx2(hay: &[u8], needle: u8) -> i64 { find_byte_scalar(hay, needle) }

fn find_byte_dispatch(hay: &[u8], needle: u8) -> i64 {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512bw") && std::is_x86_feature_detected!("avx512f") {
            // SAFETY: guarded by the runtime feature probe above.
            return unsafe { find_byte_avx512(hay, needle) };
        }
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: guarded by the runtime feature probe above.
            return unsafe { find_byte_avx2(hay, needle) };
        }
    }
    find_byte_scalar(hay, needle)
}

fn unpack_u8_array(name: &str, value: &Value) -> Result<Vec<u8>, CompileError> {
    let items = match value {
        // ByteArray/FrozenByteArray are already unboxed bytes — the common
        // representation for real HTTP buffers and file reads. Taking them
        // directly skips the O(n) boxed-read unpack entirely, so these kernels
        // are at their fastest on exactly the buffers that matter.
        Value::ByteArray(bytes) | Value::FrozenByteArray(bytes) => return Ok(bytes.to_vec()),
        Value::Array(items) => items,
        Value::FrozenArray(items) => items,
        other => {
            return Err(CompileError::runtime(format!(
                "{name}: expected [u8] array, got {:?}",
                other
            )))
        }
    };
    items
        .iter()
        .map(|item| require_u64_value(name, item).map(|v| v as u8))
        .collect()
}

/// First index of `needle` at or after `start`, or -1. Returns -1 for an
/// out-of-range start rather than erroring, matching the Simple oracle's
/// span-validation contract.
pub fn rt_simd_find_byte_span(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_simd_find_byte_span expects 3 arguments (bytes, start, needle)".to_string(),
        ));
    }
    let bytes = unpack_u8_array("rt_simd_find_byte_span(bytes)", &args[0])?;
    let start_raw = require_u64_value("rt_simd_find_byte_span(start)", &args[1])? as i64;
    let needle = require_u64_value("rt_simd_find_byte_span(needle)", &args[2])? as u8;
    if start_raw < 0 || start_raw as usize >= bytes.len() {
        return Ok(Value::Int(-1));
    }
    let start = start_raw as usize;
    let found = find_byte_dispatch(&bytes[start..], needle);
    Ok(Value::Int(if found < 0 { -1 } else { start as i64 + found }))
}

/// Span equality. False for any out-of-range span, matching the oracle.
pub fn rt_simd_bytes_equal_span(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_simd_bytes_equal_span expects 5 arguments (lhs, lhs_start, rhs, rhs_start, len)"
                .to_string(),
        ));
    }
    let lhs = unpack_u8_array("rt_simd_bytes_equal_span(lhs)", &args[0])?;
    let lhs_start = require_u64_value("rt_simd_bytes_equal_span(lhs_start)", &args[1])? as i64;
    let rhs = unpack_u8_array("rt_simd_bytes_equal_span(rhs)", &args[2])?;
    let rhs_start = require_u64_value("rt_simd_bytes_equal_span(rhs_start)", &args[3])? as i64;
    let len = require_u64_value("rt_simd_bytes_equal_span(len)", &args[4])? as i64;
    if lhs_start < 0 || rhs_start < 0 || len < 0 {
        return Ok(Value::Bool(false));
    }
    let (ls, rs, n) = (lhs_start as usize, rhs_start as usize, len as usize);
    if ls + n > lhs.len() || rs + n > rhs.len() {
        return Ok(Value::Bool(false));
    }
    Ok(Value::Bool(lhs[ls..ls + n] == rhs[rs..rs + n]))
}

// ---------------------------------------------------------------------------
// Glyph mask-blend span kernel (text rendering).
//
// `blit_glyph` (src/lib/nogc_sync_mut/text_layout/font_rasterizer.spl:791)
// blends a rasterized glyph's u8 coverage mask into an ARGB buffer, one pixel
// at a time with five branches and ~15 integer ops each. Text is the other
// high-volume path in the web renderer after solid fills.
//
// Semantics MUST mirror blit_glyph exactly, and it is NOT the same blend as
// either of the two kernels already here:
//   * it is straight-alpha src-over with FLOOR /255 (not the percent blend's
//     /100 + 50),
//   * and it always writes opaque alpha, ignoring the destination's alpha
//     entirely -- so it must take the opaque-dst branch unconditionally rather
//     than reusing a general Porter-Duff path.
//
// Span-returning, like the percent kernel: returning the whole destination
// would make the cost O(rows x buffer) instead of O(rows x span).
// ---------------------------------------------------------------------------

#[inline(always)]
fn blend_mask_span_scalar(dst: &mut [u32], mask: &[u8], color: u32) {
    let fg_r = ((color >> 16) & 0xFF) as u32;
    let fg_g = ((color >> 8) & 0xFF) as u32;
    let fg_b = (color & 0xFF) as u32;
    for (i, d) in dst.iter_mut().enumerate() {
        let a = mask[i] as u32;
        // `a == 255` falls out of the general formula (inv=0 -> fg). `a == 0`
        // does not: blit_glyph and the C kernel leave the whole pixel alone,
        // alpha included, so a translucent destination must not turn opaque.
        // The select keeps the loop widenable.
        let inv = 255 - a;
        let cur = *d;
        let r = (fg_r * a + ((cur >> 16) & 0xFF) * inv) / 255;
        let g = (fg_g * a + ((cur >> 8) & 0xFF) * inv) / 255;
        let b = (fg_b * a + (cur & 0xFF) * inv) / 255;
        *d = if a == 0 { cur } else { 0xFF00_0000u32 | (r << 16) | (g << 8) | b };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
unsafe fn blend_mask_span_avx512(dst: &mut [u32], mask: &[u8], color: u32) {
    blend_mask_span_scalar(dst, mask, color)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn blend_mask_span_avx2(dst: &mut [u32], mask: &[u8], color: u32) {
    blend_mask_span_scalar(dst, mask, color)
}

fn blend_mask_span_dispatch(dst: &mut [u32], mask: &[u8], color: u32) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512bw") && std::is_x86_feature_detected!("avx512f") {
            // SAFETY: guarded by the runtime feature probe above.
            unsafe { blend_mask_span_avx512(dst, mask, color) };
            return;
        }
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: guarded by the runtime feature probe above.
            unsafe { blend_mask_span_avx2(dst, mask, color) };
            return;
        }
    }
    blend_mask_span_scalar(dst, mask, color)
}

// ---------------------------------------------------------------------------
// Soft box-shadow coverage span.
//
// `fb_soft_box_shadow` blended one pixel at a time with ~15 integer ops each.
// Its coverage is SEPARABLE — `colcov[x] * cov_y / 256` — so a whole row is one
// precomputed column table scaled by a per-row constant, which is exactly the
// shape a span kernel wants.
//
// The arithmetic is `/256` FLOOR with alpha in 0..=256 inclusive, and it is NOT
// interchangeable with either kernel already here: the percent blend rounds via
// `/100 + 50`, and the mask blend uses `/255` with `inv = 255 - a`. At a = 128
// this computes `(s*128 + d*128)/256` where the mask kernel computes
// `(s*128 + d*127)/255`. Substituting either shifts every shadow pixel, which
// is why this is a new kernel rather than a reuse.
// ---------------------------------------------------------------------------

#[inline(always)]
fn blend_cov_one(dst: u32, cov: i32, alpha: i32, sr: i32, sg: i32, sb: i32) -> u32 {
    if cov <= 0 {
        return dst;
    }
    let mut a = (cov * alpha) / 255;
    if a > 256 {
        a = 256;
    }
    let dr = ((dst >> 16) & 255) as i32;
    let dg = ((dst >> 8) & 255) as i32;
    let db = (dst & 255) as i32;
    let inv = 256 - a;
    let nr = (sr * a + dr * inv) / 256;
    let ng = (sg * a + dg * inv) / 256;
    let nb = (sb * a + db * inv) / 256;
    0xFF00_0000u32 | ((nr as u32) << 16) | ((ng as u32) << 8) | (nb as u32)
}

fn blend_cov_span_scalar(dst: &mut [u32], colcov: &[i32], cov_y: i32, alpha: i32, color: u32) {
    let sr = ((color >> 16) & 255) as i32;
    let sg = ((color >> 8) & 255) as i32;
    let sb = (color & 255) as i32;
    // Hoisted out of the loop: a per-element branch on bounds is a
    // data-dependent branch per lane and blocks vectorization outright, which
    // is how three earlier kernels ended up with zero zmm despite carrying the
    // attribute.
    let n = dst.len().min(colcov.len());
    for i in 0..n {
        let cov = (colcov[i] * cov_y) / 256;
        dst[i] = blend_cov_one(dst[i], cov, alpha, sr, sg, sb);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
unsafe fn blend_cov_span_avx512(dst: &mut [u32], colcov: &[i32], cov_y: i32, alpha: i32, color: u32) {
    blend_cov_span_scalar(dst, colcov, cov_y, alpha, color)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn blend_cov_span_avx2(dst: &mut [u32], colcov: &[i32], cov_y: i32, alpha: i32, color: u32) {
    blend_cov_span_scalar(dst, colcov, cov_y, alpha, color)
}

fn blend_cov_span_dispatch(dst: &mut [u32], colcov: &[i32], cov_y: i32, alpha: i32, color: u32) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512bw") && std::is_x86_feature_detected!("avx512f") {
            // SAFETY: guarded by the runtime feature probe above.
            unsafe { blend_cov_span_avx512(dst, colcov, cov_y, alpha, color) };
            return;
        }
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: guarded by the runtime feature probe above.
            unsafe { blend_cov_span_avx2(dst, colcov, cov_y, alpha, color) };
            return;
        }
    }
    blend_cov_span_scalar(dst, colcov, cov_y, alpha, color)
}

fn unpack_i32_array(name: &str, value: &Value) -> Result<Vec<i32>, CompileError> {
    let items = match value {
        Value::Array(items) => items,
        Value::FrozenArray(items) => items,
        other => {
            return Err(CompileError::runtime(format!(
                "{name}: expected [i32] array, got {:?}",
                other
            )))
        }
    };
    items
        .iter()
        .map(|item| require_u64_value(name, item).map(|v| v as i32))
        .collect()
}

/// Blend one soft-shadow row: `dst[offset..offset+count]` against
/// `colcov[0..count]` scaled by `cov_y`, returning ONLY that span. An
/// out-of-range request returns an empty array, which the caller treats as
/// "not backed" and falls back rather than painting a short row.
pub fn rt_engine2d_blend_cov_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 6 {
        return Err(CompileError::runtime(
            "rt_engine2d_blend_cov_span_u32 expects 6 arguments (dst, offset, colcov, count, cov_y_and_alpha, color)"
                .to_string(),
        ));
    }
    let dst_off = require_u64_value("rt_engine2d_blend_cov_span_u32(offset)", &args[1])? as i64;
    let count_raw = require_u64_value("rt_engine2d_blend_cov_span_u32(count)", &args[3])? as i64;
    // cov_y and alpha are packed as cov_y * 1024 + alpha to keep the extern at
    // six arguments; both are bounded well below 1024 by their construction
    // (cov_y <= 256 from _phi256, alpha <= 255).
    let packed = require_u64_value("rt_engine2d_blend_cov_span_u32(cov_y_and_alpha)", &args[4])? as i64;
    let color = require_u32_value("rt_engine2d_blend_cov_span_u32(color)", &args[5])?;
    if dst_off < 0 || count_raw <= 0 || packed < 0 {
        return Ok(pack_u32_array(Vec::new()));
    }
    let cov_y = (packed / 1024) as i32;
    let alpha = (packed % 1024) as i32;
    let count = count_raw as usize;
    let mut span = unpack_u32_window(
        "rt_engine2d_blend_cov_span_u32(dst)",
        &args[0],
        dst_off as usize,
        count,
    )?;
    let colcov = unpack_i32_array("rt_engine2d_blend_cov_span_u32(colcov)", &args[2])?;
    if span.len() != count || colcov.len() < count {
        return Ok(pack_u32_array(Vec::new()));
    }
    blend_cov_span_dispatch(&mut span, &colcov[..count], cov_y, alpha, color);
    Ok(pack_u32_array(span))
}

/// Blend `count` mask pixels into `dst[offset..]`, returning ONLY that span.
/// An out-of-range span returns an empty array, which the caller treats as
/// "not backed" and falls back rather than writing a short row.
pub fn rt_engine2d_blend_mask_span_u32(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 6 {
        return Err(CompileError::runtime(
            "rt_engine2d_blend_mask_span_u32 expects 6 arguments (dst, offset, mask, mask_offset, count, color)"
                .to_string(),
        ));
    }
    let dst_off = require_u64_value("rt_engine2d_blend_mask_span_u32(offset)", &args[1])? as i64;
    let mask_off = require_u64_value("rt_engine2d_blend_mask_span_u32(mask_offset)", &args[3])? as i64;
    let count_raw = require_u64_value("rt_engine2d_blend_mask_span_u32(count)", &args[4])? as i64;
    let color = require_u32_value("rt_engine2d_blend_mask_span_u32(color)", &args[5])?;
    if dst_off < 0 || mask_off < 0 || count_raw <= 0 {
        return Ok(pack_u32_array(Vec::new()));
    }
    let count = count_raw as usize;
    let mut span = unpack_u32_window(
        "rt_engine2d_blend_mask_span_u32(dst)",
        &args[0],
        dst_off as usize,
        count,
    )?;
    let mask_all = unpack_u8_array("rt_engine2d_blend_mask_span_u32(mask)", &args[2])?;
    let m0 = mask_off as usize;
    if span.len() != count || m0 + count > mask_all.len() {
        return Ok(pack_u32_array(Vec::new()));
    }
    blend_mask_span_dispatch(&mut span, &mask_all[m0..m0 + count], color);
    Ok(pack_u32_array(span))
}

#[cfg(test)]
mod vec16u8_tests {
    use super::*;

    fn vec16(fields: impl Fn(usize) -> Value) -> Value {
        let mut object_fields = HashMap::with_capacity(VEC16U8_FIELDS.len());
        for (i, field) in VEC16U8_FIELDS.iter().enumerate() {
            object_fields.insert((*field).to_string(), fields(i));
        }
        Value::Object {
            class: "Vec16u8".to_string(),
            fields: Arc::new(object_fields),
        }
    }

    fn result_lanes(value: Value) -> [i64; 16] {
        let Value::Object { class, fields } = value else {
            panic!("expected Vec16u8 result, got {value:?}");
        };
        assert_eq!(class, "Vec16u8");
        std::array::from_fn(|i| match fields.get(VEC16U8_FIELDS[i]) {
            Some(Value::Int(n)) => *n,
            other => panic!("unexpected result lane {:?}: {other:?}", VEC16U8_FIELDS[i]),
        })
    }

    fn assert_add_rejects(field: &str, value: Value, expected_error: &str) {
        let lhs = vec16(|_| Value::UInt { value: 0, width: 8 });
        let mut fields = match lhs {
            Value::Object { fields, .. } => (*fields).clone(),
            _ => unreachable!(),
        };
        fields.insert(field.to_string(), value);
        let lhs = Value::Object {
            class: "Vec16u8".to_string(),
            fields: Arc::new(fields),
        };
        let rhs = vec16(|_| Value::Int(0));
        let error = rt_simd_add_u8x16(&[lhs, rhs]).unwrap_err();
        let message = format!("{error}");
        assert!(message.contains(expected_error), "unexpected error: {message}");
    }

    #[test]
    fn add_accepts_unsigned_u8_fields_across_all_lanes() {
        let lhs = vec16(|i| Value::UInt {
            value: if i == 8 { 255 } else { i as u64 },
            width: 8,
        });
        let rhs = vec16(|_| Value::UInt { value: 0, width: 8 });

        let result = rt_simd_add_u8x16(&[lhs, rhs]).unwrap();

        let mut expected = std::array::from_fn(|i| i as i64);
        expected[8] = 255;
        assert_eq!(result_lanes(result), expected);
    }

    #[test]
    fn add_accepts_mixed_signed_and_unsigned_u8_fields() {
        let lhs = vec16(|i| {
            if i % 2 == 0 {
                Value::Int(i as i64)
            } else {
                Value::UInt {
                    value: i as u64,
                    width: 8,
                }
            }
        });
        let rhs = vec16(|_| Value::Int(1));

        assert_eq!(
            result_lanes(rt_simd_add_u8x16(&[lhs, rhs]).unwrap()),
            std::array::from_fn(|i| i as i64 + 1)
        );
    }

    #[test]
    fn add_rejects_out_of_range_int_and_unsigned_fields() {
        assert_add_rejects("u0", Value::Int(-1), "field u0 must be in 0..=255");
        assert_add_rejects("u0", Value::Int(256), "field u0 must be in 0..=255");
        assert_add_rejects(
            "u0",
            Value::UInt { value: 256, width: 8 },
            "field u0 must be in 0..=255",
        );
        assert_add_rejects(
            "u0",
            Value::UInt {
                value: u64::MAX,
                width: 8,
            },
            "field u0 must be in 0..=255",
        );
    }

    #[test]
    fn add_rejects_non_u8_uint_widths_and_non_integer_fields() {
        assert_add_rejects(
            "u0",
            Value::UInt { value: 1, width: 16 },
            "field u0 must be an integer",
        );
        assert_add_rejects("u0", Value::Bool(true), "field u0 must be an integer");
    }

    #[test]
    fn add_rejects_missing_field() {
        let mut fields = match vec16(|_| Value::Int(0)) {
            Value::Object { fields, .. } => (*fields).clone(),
            _ => unreachable!(),
        };
        fields.remove("u8_");
        let lhs = Value::Object {
            class: "Vec16u8".to_string(),
            fields: Arc::new(fields),
        };
        let rhs = vec16(|_| Value::Int(0));
        let error = rt_simd_add_u8x16(&[lhs, rhs]).unwrap_err();
        assert!(format!("{error}").contains("missing field u8_"));
    }
}

/// Bugs: simd_f32x4_vec_field_boxed_float32_not_unwrapped_2026-07-20 and
/// simd_lane_ops_reject_f32_cast_values_2026-08-25. A `Vec4f`/`Vec8f` lane
/// built from an `f32` value (`x as f32`, a `Float32.value` field) is a
/// `Value::Float32`; the f32 lane extractor must accept it, not reject it as
/// "must be a float".
#[cfg(test)]
mod f32_lane_value_tests {
    use super::{rt_simd_fma_f32x8, rt_simd_mul_f32x4, unpack_vec4f, unpack_vec8f};
    use crate::value::Value;
    use std::collections::HashMap;

    fn vec_obj(class: &str, names: &[&str], lanes: &[f32]) -> Value {
        let mut fields = HashMap::new();
        for (n, v) in names.iter().zip(lanes) {
            fields.insert((*n).to_string(), Value::Float32(*v));
        }
        Value::Object {
            class: class.to_string(),
            fields: std::sync::Arc::new(fields),
        }
    }

    #[test]
    fn f32x4_lane_ops_accept_float32_fields() {
        let xyzw = ["x", "y", "z", "w"];
        let a = vec_obj("Vec4f", &xyzw, &[1.0, 2.0, 1.0, 2.0]);
        let b = vec_obj("Vec4f", &xyzw, &[2.0, 2.0, 2.0, 2.0]);
        let r = rt_simd_mul_f32x4(&[a, b]).expect("Float32 lanes must be accepted");
        assert_eq!(unpack_vec4f("r", &r).unwrap(), [2.0, 4.0, 2.0, 4.0]);
    }

    #[test]
    fn f32x8_lane_ops_accept_float32_fields() {
        let e = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7"];
        let a = vec_obj("Vec8f", &e, &[1.0; 8]);
        let b = vec_obj("Vec8f", &e, &[2.0; 8]);
        let c = vec_obj("Vec8f", &e, &[0.5; 8]);
        let r = rt_simd_fma_f32x8(&[a, b, c]).expect("Float32 lanes must be accepted");
        assert_eq!(unpack_vec8f("r", &r).unwrap(), [2.5; 8]);
    }
}

#[cfg(test)]
mod mask_span_zero_coverage_tests {
    use super::*;

    /// blit_glyph and the C kernel skip a pixel whose coverage is 0; the span
    /// twin used to store it back opaque, which changed a translucent pixel.
    #[test]
    fn zero_coverage_keeps_a_translucent_pixel_whole() {
        let mut dst = [0x40AB_CDEFu32, 0x40AB_CDEF, 0x0000_0000, 0xFF10_2030];
        blend_mask_span_dispatch(&mut dst, &[0, 255, 0, 0], 0xFFF8_FAFC);
        assert_eq!(dst, [0x40AB_CDEF, 0xFFF8_FAFC, 0x0000_0000, 0xFF10_2030]);
    }

    #[test]
    fn partial_coverage_still_stores_opaque_floor_255() {
        let mut dst = [0x40FF_0000u32];
        blend_mask_span_dispatch(&mut dst, &[128], 0xFF00_00FF);
        // r = (0*128 + 255*127)/255 = 127, b = (255*128 + 0)/255 = 128
        assert_eq!(dst, [0xFF7F_0080]);
    }
}
