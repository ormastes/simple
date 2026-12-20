//! SHA256 hash function SFFI.
//!
//! Provides cryptographic SHA256 hashing functionality for compiled Simple code.
//! SHA256 produces a 256-bit (32-byte) hash value.

use crate::value::core::RuntimeValue;

use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256, Sha384, Sha512};
use std::collections::HashMap;
use std::sync::Mutex;
use zeroize::Zeroize;

lazy_static::lazy_static! {
    static ref SHA256_MAP: Mutex<HashMap<i64, Sha256>> = Mutex::new(HashMap::new());
}

static SHA256_COUNTER: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);

fn runtime_byte_array_to_vec(data: RuntimeValue) -> Option<Vec<u8>> {
    // PERF (2026-10-04): one validated borrow instead of a registry-checked
    // `rt_array_get` per byte. That per-byte round trip made `sha256_text`
    // cost ~1/3 of the ~360 s Stage 2 cold SCV inventory (x86_64 Linux); see
    // doc/08_tracking/bug/stage2_x86_64_hir_shard_worker_segv_startup_2026-10-04.md.
    // Same accept/reject contract; undecided shapes keep the loop below.
    if let Some(decided) = crate::value::collections::checked_byte_array_bytes(data) {
        return decided;
    }
    let len = crate::value::collections::rt_array_len(data);
    if len < 0 {
        return None;
    }
    let mut out = Vec::with_capacity(len as usize);
    for i in 0..len {
        let value = crate::value::collections::rt_array_get(data, i);
        if !value.is_int() {
            return None;
        }
        let byte = value.as_int();
        if !(0..=255).contains(&byte) {
            return None;
        }
        out.push(byte as u8);
    }
    Some(out)
}

fn vec_to_runtime_byte_array(bytes: &[u8]) -> RuntimeValue {
    let array = crate::value::collections::rt_byte_array_new_len(bytes.len() as u64);
    if array.is_nil() {
        return RuntimeValue::NIL;
    }
    if !crate::value::byte_array_write(array, bytes) {
        return RuntimeValue::NIL;
    }
    array
}

#[no_mangle]
pub extern "C" fn rt_sha256_new() -> i64 {
    let Ok(handle) = simple_common::atomic_update::update_i64(&SHA256_COUNTER,
        std::sync::atomic::Ordering::SeqCst,
        std::sync::atomic::Ordering::SeqCst,
        |current| current.checked_add(1),
    ) else {
        return -1;
    };
    SHA256_MAP.lock().unwrap().insert(handle, Sha256::new());
    handle
}

/// Bytes of a `text` or `[u8]` (byte-packed or slot) runtime value, bounded by
/// `len`. This is the payload contract the interpreter's `rt_sha256_write` /
/// `rt_sha1_write` already implement (`interpreter_extern/sha256.rs`). `None`
/// when the payload is neither, or `len` is negative or exceeds it.
pub(crate) fn runtime_hash_payload(data: RuntimeValue, len: i64) -> Option<Vec<u8>> {
    let limit = usize::try_from(len).ok()?;
    let ptr = crate::value::collections::rt_string_data(data);
    let mut bytes = if ptr.is_null() {
        runtime_byte_array_to_vec(data)?
    } else {
        let text_len = usize::try_from(crate::value::collections::rt_string_len(data)).ok()?;
        unsafe { std::slice::from_raw_parts(ptr, text_len) }.to_vec()
    };
    if limit > bytes.len() {
        return None;
    }
    bytes.truncate(limit);
    Some(bytes)
}

/// `rt_sha256_write(hasher, data: text | [u8], len)`.
///
/// Compiled code passes `data` as a tagged `RuntimeValue`. This used to be
/// declared `(*const u8, u64)`, so the JIT handed the TAGGED word in as a raw
/// byte pointer and the digest hashed whatever memory it pointed at
/// (`"abc"` -> `faee9357...` instead of `ba7816bf...`, an out-of-bounds read).
/// An unusable payload drops the handle so `finish` fails closed (NIL) rather
/// than returning a digest of the wrong bytes.
#[no_mangle]
pub extern "C" fn rt_sha256_write(handle: i64, data: RuntimeValue, len: i64) {
    let mut map = SHA256_MAP.lock().unwrap();
    match runtime_hash_payload(data, len) {
        Some(bytes) => {
            if let Some(hasher) = map.get_mut(&handle) {
                hasher.update(&bytes);
            }
        }
        None => {
            map.remove(&handle);
        }
    }
}

#[no_mangle]
pub extern "C" fn rt_sha256_finish(handle: i64) -> RuntimeValue {
    let mut map = SHA256_MAP.lock().unwrap();
    if let Some(hasher) = map.remove(&handle) {
        let result = hasher.finalize();
        let hex = format!("{:x}", result);
        unsafe { crate::value::collections::rt_string_new(hex.as_ptr(), hex.len() as u64) }
    } else {
        RuntimeValue::NIL
    }
}

#[no_mangle]
pub extern "C" fn rt_sha256_finish_bytes(handle: i64) -> RuntimeValue {
    let mut map = SHA256_MAP.lock().unwrap();
    if let Some(hasher) = map.remove(&handle) {
        let result = hasher.finalize();
        vec_to_runtime_byte_array(result.as_slice())
    } else {
        RuntimeValue::NIL
    }
}

#[no_mangle]
pub extern "C" fn rt_sha256_reset(handle: i64) {
    let mut map = SHA256_MAP.lock().unwrap();
    if let Some(hasher) = map.get_mut(&handle) {
        *hasher = Sha256::new();
    }
}

#[no_mangle]
pub extern "C" fn rt_sha256_free(handle: i64) {
    SHA256_MAP.lock().unwrap().remove(&handle);
}

pub fn clear_sha256_registry() {
    SHA256_MAP.lock().unwrap().clear();
}

/// One-shot SHA-256 returning 64-char lowercase hex (`text | [u8] -> text`).
/// Backs `@extern("runtime", "rt_sha256")` in `std.tooling.core.incremental` (TODO #1428).
#[no_mangle]
pub extern "C" fn rt_sha256(data: RuntimeValue) -> RuntimeValue {
    let ptr = crate::value::collections::rt_string_data(data);
    let bytes: Vec<u8> = if !ptr.is_null() {
        let Ok(len) = usize::try_from(crate::value::collections::rt_string_len(data)) else {
            return RuntimeValue::NIL;
        };
        unsafe { std::slice::from_raw_parts(ptr, len) }.to_vec()
    } else if let Some(arr) = runtime_byte_array_to_vec(data) {
        arr
    } else {
        return RuntimeValue::NIL;
    };
    let digest = Sha256::digest(&bytes);
    let hex = format!("{:x}", digest);
    unsafe { crate::value::collections::rt_string_new(hex.as_ptr(), hex.len() as u64) }
}

#[no_mangle]
pub extern "C" fn rt_tls13_sha256(data: RuntimeValue) -> RuntimeValue {
    let Some(bytes) = runtime_byte_array_to_vec(data) else {
        return RuntimeValue::NIL;
    };
    let digest = Sha256::digest(&bytes);
    vec_to_runtime_byte_array(digest.as_slice())
}

const TLS13_HKDF_SHA256_LEN: usize = 32;
const TLS13_HKDF_MAX_OKM_LEN: usize = 255 * TLS13_HKDF_SHA256_LEN;

type HmacSha256 = Hmac<Sha256>;

fn checked_tls13_bytes(data: RuntimeValue) -> Option<Vec<u8>> {
    crate::value::collections::checked_byte_array_bytes(data).flatten()
}

fn write_exact_runtime_byte_array(target: RuntimeValue, bytes: &[u8]) -> i64 {
    let Some(existing) = checked_tls13_bytes(target) else {
        return 0;
    };
    if existing.len() != bytes.len() {
        return 0;
    }
    if bytes.is_empty() {
        return 1;
    }
    if crate::value::byte_array_write(target, bytes) {
        return 1;
    }
    for (idx, &byte) in bytes.iter().enumerate() {
        if !crate::value::collections::rt_array_set(
            target,
            idx as i64,
            RuntimeValue::from_int(i64::from(byte)),
        ) {
            return 0;
        }
    }
    1
}

fn tls13_hmac_sha256(key: &[u8], parts: &[&[u8]]) -> [u8; TLS13_HKDF_SHA256_LEN] {
    let mut mac = HmacSha256::new_from_slice(key).expect("HMAC-SHA256 accepts arbitrary key length");
    for part in parts {
        mac.update(part);
    }
    let result = mac.finalize().into_bytes();
    let mut out = [0u8; TLS13_HKDF_SHA256_LEN];
    out.copy_from_slice(&result);
    out
}

fn tls13_hkdf_extract_raw(salt: &[u8], ikm: &[u8]) -> [u8; TLS13_HKDF_SHA256_LEN] {
    const ZERO_SALT: [u8; TLS13_HKDF_SHA256_LEN] = [0u8; TLS13_HKDF_SHA256_LEN];
    let effective_salt = if salt.is_empty() { &ZERO_SALT[..] } else { salt };
    tls13_hmac_sha256(effective_salt, &[ikm])
}

fn tls13_hkdf_expand_raw(prk: &[u8], info: &[u8], length: usize) -> Option<Vec<u8>> {
    if length > TLS13_HKDF_MAX_OKM_LEN {
        return None;
    }
    if length == 0 {
        return Some(Vec::new());
    }
    let mut okm = Vec::with_capacity(length);
    let mut prev = [0u8; TLS13_HKDF_SHA256_LEN];
    let mut has_prev = false;
    let mut counter: u8 = 1;
    while okm.len() < length {
        let counter_buf = [counter];
        let next = if has_prev {
            tls13_hmac_sha256(prk, &[&prev, info, &counter_buf])
        } else {
            tls13_hmac_sha256(prk, &[info, &counter_buf])
        };
        prev = next;
        has_prev = true;
        let take = (length - okm.len()).min(TLS13_HKDF_SHA256_LEN);
        okm.extend_from_slice(&prev[..take]);
        counter = counter.wrapping_add(1);
    }
    prev.zeroize();
    Some(okm)
}

fn tls13_hkdf_expand_label_raw(
    secret: &[u8],
    label_tail: &[u8],
    context: &[u8],
    length: usize,
) -> Option<Vec<u8>> {
    if label_tail.len() > 249 || context.len() > 255 || length > TLS13_HKDF_MAX_OKM_LEN {
        return None;
    }
    let full_label_len = 6 + label_tail.len();
    let mut info = Vec::with_capacity(2 + 1 + full_label_len + 1 + context.len());
    info.push(((length >> 8) & 0xff) as u8);
    info.push((length & 0xff) as u8);
    info.push(full_label_len as u8);
    info.extend_from_slice(b"tls13 ");
    info.extend_from_slice(label_tail);
    info.push(context.len() as u8);
    info.extend_from_slice(context);
    let res = tls13_hkdf_expand_raw(secret, &info, length);
    info.zeroize();
    res
}

fn tls13_hkdf_expand_fixed_abi(
    secret_val: RuntimeValue,
    label_tail: &[u8],
    context_val: Option<RuntimeValue>,
    out_len: usize,
) -> RuntimeValue {
    let Some(mut secret) = checked_tls13_bytes(secret_val) else {
        return RuntimeValue::NIL;
    };
    let mut context = match context_val {
        Some(cv) => match checked_tls13_bytes(cv) {
            Some(bytes) => bytes,
            None => {
                secret.zeroize();
                return RuntimeValue::NIL;
            }
        },
        None => Vec::new(),
    };
    let out = match tls13_hkdf_expand_label_raw(&secret, label_tail, &context, out_len) {
        Some(mut okm) => {
            let rv = vec_to_runtime_byte_array(&okm);
            okm.zeroize();
            rv
        }
        None => RuntimeValue::NIL,
    };
    secret.zeroize();
    context.zeroize();
    out
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_extract(salt: RuntimeValue, ikm: RuntimeValue) -> RuntimeValue {
    let Some(mut salt_bytes) = checked_tls13_bytes(salt) else {
        return RuntimeValue::NIL;
    };
    let Some(mut ikm_bytes) = checked_tls13_bytes(ikm) else {
        salt_bytes.zeroize();
        return RuntimeValue::NIL;
    };
    let mut prk = tls13_hkdf_extract_raw(&salt_bytes, &ikm_bytes);
    salt_bytes.zeroize();
    ikm_bytes.zeroize();
    let rv = vec_to_runtime_byte_array(&prk);
    prk.zeroize();
    rv
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_extract_into(
    salt: RuntimeValue,
    ikm: RuntimeValue,
    out: RuntimeValue,
) -> i64 {
    let Some(mut salt_bytes) = checked_tls13_bytes(salt) else {
        return 0;
    };
    let Some(mut ikm_bytes) = checked_tls13_bytes(ikm) else {
        salt_bytes.zeroize();
        return 0;
    };
    let mut prk = tls13_hkdf_extract_raw(&salt_bytes, &ikm_bytes);
    salt_bytes.zeroize();
    ikm_bytes.zeroize();
    let rc = write_exact_runtime_byte_array(out, &prk);
    prk.zeroize();
    rc
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_into(
    prk: RuntimeValue,
    info: RuntimeValue,
    out: RuntimeValue,
    length: i64,
) -> i64 {
    let Ok(out_len) = usize::try_from(length) else {
        return 0;
    };
    if out_len > TLS13_HKDF_MAX_OKM_LEN {
        return 0;
    }
    let Some(mut prk_bytes) = checked_tls13_bytes(prk) else {
        return 0;
    };
    let Some(mut info_bytes) = checked_tls13_bytes(info) else {
        prk_bytes.zeroize();
        return 0;
    };
    let rc = match tls13_hkdf_expand_raw(&prk_bytes, &info_bytes, out_len) {
        Some(mut okm) => {
            let written = write_exact_runtime_byte_array(out, &okm);
            okm.zeroize();
            written
        }
        None => 0,
    };
    prk_bytes.zeroize();
    info_bytes.zeroize();
    rc
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label(
    secret: RuntimeValue,
    label: RuntimeValue,
    context: RuntimeValue,
    length: i64,
) -> RuntimeValue {
    let Ok(out_len) = usize::try_from(length) else {
        return RuntimeValue::NIL;
    };
    if out_len > TLS13_HKDF_MAX_OKM_LEN {
        return RuntimeValue::NIL;
    };
    let Some(mut secret_bytes) = checked_tls13_bytes(secret) else {
        return RuntimeValue::NIL;
    };
    let Some(label_bytes) = checked_tls13_bytes(label) else {
        secret_bytes.zeroize();
        return RuntimeValue::NIL;
    };
    let Some(mut context_bytes) = checked_tls13_bytes(context) else {
        secret_bytes.zeroize();
        return RuntimeValue::NIL;
    };
    let rv = match tls13_hkdf_expand_label_raw(&secret_bytes, &label_bytes, &context_bytes, out_len) {
        Some(mut okm) => {
            let arr = vec_to_runtime_byte_array(&okm);
            okm.zeroize();
            arr
        }
        None => RuntimeValue::NIL,
    };
    secret_bytes.zeroize();
    context_bytes.zeroize();
    rv
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_into(
    secret: RuntimeValue,
    label: RuntimeValue,
    context: RuntimeValue,
    out: RuntimeValue,
    length: i64,
) -> i64 {
    let Ok(out_len) = usize::try_from(length) else {
        return 0;
    };
    if out_len > TLS13_HKDF_MAX_OKM_LEN {
        return 0;
    }
    let Some(mut secret_bytes) = checked_tls13_bytes(secret) else {
        return 0;
    };
    let Some(label_bytes) = checked_tls13_bytes(label) else {
        secret_bytes.zeroize();
        return 0;
    };
    let Some(mut context_bytes) = checked_tls13_bytes(context) else {
        secret_bytes.zeroize();
        return 0;
    };
    let rc = match tls13_hkdf_expand_label_raw(&secret_bytes, &label_bytes, &context_bytes, out_len) {
        Some(mut okm) => {
            let written = write_exact_runtime_byte_array(out, &okm);
            okm.zeroize();
            written
        }
        None => 0,
    };
    secret_bytes.zeroize();
    context_bytes.zeroize();
    rc
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_derived(
    secret: RuntimeValue,
    context: RuntimeValue,
) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"derived", Some(context), TLS13_HKDF_SHA256_LEN)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_key(secret: RuntimeValue) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"key", None, 16)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_iv(secret: RuntimeValue) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"iv", None, 12)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_finished(secret: RuntimeValue) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"finished", None, TLS13_HKDF_SHA256_LEN)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_client_hs(
    secret: RuntimeValue,
    context: RuntimeValue,
) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"c hs traffic", Some(context), TLS13_HKDF_SHA256_LEN)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_server_hs(
    secret: RuntimeValue,
    context: RuntimeValue,
) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"s hs traffic", Some(context), TLS13_HKDF_SHA256_LEN)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_client_app(
    secret: RuntimeValue,
    context: RuntimeValue,
) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"c ap traffic", Some(context), TLS13_HKDF_SHA256_LEN)
}

#[no_mangle]
pub extern "C" fn rt_tls13_hkdf_expand_label_server_app(
    secret: RuntimeValue,
    context: RuntimeValue,
) -> RuntimeValue {
    tls13_hkdf_expand_fixed_abi(secret, b"s ap traffic", Some(context), TLS13_HKDF_SHA256_LEN)
}

/// One-shot SHA-512 (FIPS 180-4), `extern fn rt_sha512_digest(data: [u8]) -> [u8]`.
/// Rust twin of `rt_sha512_digest` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_sha512_digest(data: RuntimeValue) -> RuntimeValue {
    let Some(bytes) = runtime_byte_array_to_vec(data) else {
        return RuntimeValue::NIL;
    };
    vec_to_runtime_byte_array(Sha512::digest(&bytes).as_slice())
}

fn pbkdf2_hmac_abi(
    password: RuntimeValue,
    salt: RuntimeValue,
    iterations: i64,
    dk_len: i64,
    h_len: u64,
    derive: fn(&[u8], &[u8], i64, i64) -> Vec<u8>,
) -> RuntimeValue {
    let Some(password) = crate::value::collections::checked_byte_array_bytes(password).flatten() else {
        return RuntimeValue::NIL;
    };
    let Some(salt) = crate::value::collections::checked_byte_array_bytes(salt).flatten() else {
        return RuntimeValue::NIL;
    };
    if dk_len > 0
        && (dk_len as u64 > u64::from(u32::MAX) * h_len || usize::try_from(dk_len).is_err())
    {
        return RuntimeValue::NIL;
    }
    let derived = derive(&password, &salt, iterations, dk_len);
    vec_to_runtime_byte_array(&derived)
}

/// Compiled-runtime ABI twin of the native C PBKDF2-SHA1 provider.
#[no_mangle]
pub extern "C" fn rt_pbkdf2_hmac_sha1(
    password: RuntimeValue,
    salt: RuntimeValue,
    iterations: i64,
    dk_len: i64,
) -> RuntimeValue {
    pbkdf2_hmac_abi(
        password,
        salt,
        iterations,
        dk_len,
        20,
        crate::value::pbkdf2_native::pbkdf2_hmac_sha1,
    )
}

/// Compiled-runtime ABI twin of the native C PBKDF2-SHA256 provider.
#[no_mangle]
pub extern "C" fn rt_pbkdf2_hmac_sha256(
    password: RuntimeValue,
    salt: RuntimeValue,
    iterations: i64,
    dk_len: i64,
) -> RuntimeValue {
    pbkdf2_hmac_abi(
        password,
        salt,
        iterations,
        dk_len,
        32,
        crate::value::pbkdf2_native::pbkdf2_hmac_sha256,
    )
}

/// Compiled-runtime ABI twin of the native C PBKDF2-SHA384 provider.
#[no_mangle]
pub extern "C" fn rt_pbkdf2_hmac_sha384(
    password: RuntimeValue,
    salt: RuntimeValue,
    iterations: i64,
    dk_len: i64,
) -> RuntimeValue {
    pbkdf2_hmac_abi(
        password,
        salt,
        iterations,
        dk_len,
        48,
        crate::value::pbkdf2_native::pbkdf2_hmac_sha384,
    )
}

/// Compiled-runtime ABI twin of the native C PBKDF2-SHA512 provider.
#[no_mangle]
pub extern "C" fn rt_pbkdf2_hmac_sha512(
    password: RuntimeValue,
    salt: RuntimeValue,
    iterations: i64,
    dk_len: i64,
) -> RuntimeValue {
    pbkdf2_hmac_abi(
        password,
        salt,
        iterations,
        dk_len,
        64,
        crate::value::pbkdf2_native::pbkdf2_hmac_sha512,
    )
}

/// One-shot SHA-384 (FIPS 180-4), `extern fn rt_sha384_digest(data: [u8]) -> [u8]`.
/// Rust twin of `rt_sha384_digest` in `src/runtime/runtime_native.c`.
#[no_mangle]
pub extern "C" fn rt_sha384_digest(data: RuntimeValue) -> RuntimeValue {
    let Some(bytes) = runtime_byte_array_to_vec(data) else {
        return RuntimeValue::NIL;
    };
    vec_to_runtime_byte_array(Sha384::digest(&bytes).as_slice())
}

/// Contract: `int rt_sha256_file_raw_v1(const char *path, uint8_t out[32])`
/// (`src/runtime/runtime_native.c:13186`). Reads the file at `path` and
/// writes its raw 32-byte SHA-256 digest to `out`; returns `1` on success,
/// `0` on any failure (`path` null/empty, `out` null, the file cannot be
/// opened, or a read error occurs), matching the C function's fail paths
/// exactly (`runtime_native.c:13187,13189,13206`). `path` is a C string that
/// need not be valid UTF-8 (`fopen` places no such requirement on it), so
/// this decodes it as raw bytes rather than rejecting non-UTF-8 paths the C
/// side accepts.
#[no_mangle]
pub unsafe extern "C" fn rt_sha256_file_raw_v1(
    path: *const std::os::raw::c_char,
    out: *mut u8,
) -> std::os::raw::c_int {
    if path.is_null() || out.is_null() {
        return 0;
    }
    let bytes = std::ffi::CStr::from_ptr(path).to_bytes();
    if bytes.is_empty() {
        return 0;
    }
    #[cfg(unix)]
    let path_buf: std::path::PathBuf = {
        use std::os::unix::ffi::OsStrExt;
        std::ffi::OsStr::from_bytes(bytes).into()
    };
    #[cfg(not(unix))]
    let path_buf: std::path::PathBuf = {
        let Ok(s) = std::str::from_utf8(bytes) else {
            return 0;
        };
        std::path::PathBuf::from(s)
    };

    let mut file = match std::fs::File::open(&path_buf) {
        Ok(f) => f,
        Err(_) => return 0,
    };
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        match std::io::Read::read(&mut file, &mut buf) {
            Ok(0) => break,
            Ok(n) => hasher.update(&buf[..n]),
            Err(_) => return 0,
        }
    }
    let digest = hasher.finalize();
    std::ptr::copy_nonoverlapping(digest.as_slice().as_ptr(), out, 32);
    1
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_pbkdf2_sha512_runtime_abi_vectors() {
        let cases = [
            (vec![112, 97, 115, 115, 119, 111, 114, 100], vec![115, 97, 108, 116], 1, 64, "867f70cf1ade02cff3752599a3a53dc4af34c7a669815ae5d513554e1c8cf252c02d470a285a0501bad999bfe943c08f050235d7d68b1da55e63f73b60a57fce"),
            (vec![112, 97, 115, 115, 119, 111, 114, 100], vec![115, 97, 108, 116], 2, 96, "e1d9c16aa681708a45f5c7c4e215ceb66e011a2e9f0040713f18aefdb866d53cf76cab2868a39b9f7840edce4fef5a82be67335c77a6068e04112754f27ccf4e473e311ad827b68945f4e2dddb204c78e40e2495141e411cd272d020640d673c"),
            (vec![112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112, 112], vec![115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115], 3, 65, "752e4df4bd150754735ec8966b6fbd5160bd270bd0ae18909860f9154bbc226d0cd62bf2b26143bdd01b35b59b0ebf4dc66a9da1412a0f34dd2ec74676845f36cc"),
            (vec![], vec![], 0, 32, "6d2ecbbbfb2e6dcd7056faf9af6aa06eae594391db983279a6bf27e0eb228614"),
            (vec![0, 255, 128], vec![0, 128], 5, 73, "31d70c6dbc4f6dc5979c00ac5c14ceebc0f9af1dc28b3966da6a392157ac43f17fb7665e3894846dea0293a430e6b4d6efbb19e4e5998465a2b1894567cfcff2199105e7a76e462d2e"),
            (vec![112, 97, 115, 115, 119, 111, 114, 100], vec![115, 97, 108, 116], 4096, 32, "d197b1b33db0143e018b12f3d1d1479e6cdebdcc97c5c0f87f6902e072f457b5"),
            (vec![112, 97, 115, 115, 119, 111, 114, 100], vec![115, 97, 108, 116], 1, 0, ""),
        ];
        for (password, salt, rounds, length, expected) in cases {
            let result = rt_pbkdf2_hmac_sha512(
                vec_to_runtime_byte_array(&password), vec_to_runtime_byte_array(&salt), rounds, length);
            assert!(!result.is_nil());
            let bytes = crate::value::collections::checked_byte_array_bytes(result).flatten().unwrap();
            let actual: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn test_pbkdf2_sha512_runtime_abi_rejects_invalid_inputs() {
        let empty = vec_to_runtime_byte_array(&[]);
        assert!(rt_pbkdf2_hmac_sha512(RuntimeValue::NIL, empty, 1, 32).is_nil());
        assert!(rt_pbkdf2_hmac_sha512(empty, RuntimeValue::NIL, 1, 32).is_nil());
        assert!(rt_pbkdf2_hmac_sha512(empty, empty, 1, i64::MAX).is_nil());
    }

    #[test]
    fn test_pbkdf2_sha1_sha256_sha384_runtime_abi_vectors() {
        let pw = vec_to_runtime_byte_array(b"password");
        let salt = vec_to_runtime_byte_array(b"salt");
        let hex_of = |rv: RuntimeValue| -> String {
            assert!(!rv.is_nil());
            let bytes = crate::value::collections::checked_byte_array_bytes(rv).flatten().unwrap();
            bytes.iter().map(|b| format!("{b:02x}")).collect()
        };
        assert_eq!(
            hex_of(rt_pbkdf2_hmac_sha1(pw, salt, 4096, 20)),
            "4b007901b765489abead49d926f721d065a429c1"
        );
        assert_eq!(
            hex_of(rt_pbkdf2_hmac_sha256(pw, salt, 1, 32)),
            "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
        );
        assert_eq!(
            hex_of(rt_pbkdf2_hmac_sha256(pw, salt, 4096, 32)),
            "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"
        );
        assert_eq!(
            hex_of(rt_pbkdf2_hmac_sha384(pw, salt, 1, 48)),
            "c0e14f06e49e32d73f9f52ddf1d0c5c7191609233631dadd76a567db42b78676b38fc800cc53ddb642f5c74442e62be4"
        );
        assert_eq!(
            hex_of(rt_pbkdf2_hmac_sha384(pw, salt, 4096, 48)),
            "559726be38db125bc85ed7895f6e3cf574c7a01c080c3447db1e8a76764deb3c307b94853fbe424f6488c5f4f1289626"
        );
        assert!(rt_pbkdf2_hmac_sha1(RuntimeValue::NIL, salt, 1, 20).is_nil());
        assert!(rt_pbkdf2_hmac_sha256(pw, RuntimeValue::NIL, 1, 32).is_nil());
        assert!(rt_pbkdf2_hmac_sha384(pw, salt, 1, i64::MAX).is_nil());
    }


    fn test_text(bytes: &[u8]) -> RuntimeValue {
        unsafe { crate::value::collections::rt_string_new(bytes.as_ptr(), bytes.len() as u64) }
    }

    fn finish_hex(handle: i64) -> String {
        let result = rt_sha256_finish(handle);
        assert!(!result.is_nil());
        let ptr = crate::value::collections::rt_string_data(result);
        let len = crate::value::collections::rt_string_len(result);
        unsafe { std::str::from_utf8(std::slice::from_raw_parts(ptr, len as usize)).unwrap().to_string() }
    }

    /// Compiled code passes a tagged text / [u8] value (JIT "abc" used to hash
    /// the pointed-at memory: faee9357... instead of ba7816bf...).
    #[test]
    fn test_sha256_write_takes_runtime_payload() {
        const ABC: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        let h = rt_sha256_new();
        rt_sha256_write(h, test_text(b"abc"), 3);
        assert_eq!(finish_hex(h), ABC);

        let packed = crate::value::collections::rt_byte_array_new(1);
        for b in [97, 98, 99, 100] {
            assert!(crate::value::collections::rt_typed_bytes_u8_push(packed, b));
        }
        let h = rt_sha256_new();
        rt_sha256_write(h, packed, 3);
        assert_eq!(finish_hex(h), ABC);

        let slots = crate::value::collections::rt_array_new(3);
        for b in [97, 98, 99] {
            crate::value::collections::rt_array_push(slots, RuntimeValue::from_int(b));
        }
        let h = rt_sha256_new();
        rt_sha256_write(h, slots, 3);
        assert_eq!(finish_hex(h), ABC);

        // len past the payload, a negative len, or a non-payload value: no digest.
        for (data, len) in [(test_text(b"abc"), 4), (test_text(b"abc"), -1), (RuntimeValue::from_int(7), 1)] {
            let h = rt_sha256_new();
            rt_sha256_write(h, data, len);
            assert!(rt_sha256_finish(h).is_nil());
        }
    }
    use crate::value::collections::rt_string_data;

    #[test]
    fn test_sha256_basic() {
        let handle = rt_sha256_new();
        assert!(handle > 0);

            rt_sha256_write(handle, test_text(b"hello"), (5) as i64);

        let result = rt_sha256_finish(handle);
        let hash_str = unsafe {
            let ptr = rt_string_data(result);
            let len = crate::value::collections::rt_string_len(result);
            std::str::from_utf8(std::slice::from_raw_parts(ptr, len as usize)).unwrap()
        };

        assert_eq!(
            hash_str,
            "2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"
        );
    }

    #[test]
    fn test_sha256_finish_bytes_is_typed_array() {
        let handle = rt_sha256_new();
            rt_sha256_write(handle, test_text(b"hello"), (5) as i64);
        let result = rt_sha256_finish_bytes(handle);
        let bytes = crate::value::byte_array_bytes(result).unwrap();
        assert_eq!(
            bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>(),
            "2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"
        );
    }

    #[test]
    fn test_rt_tls13_sha256_basic() {
        let input = b"hello";
        let input_arr = crate::value::collections::rt_byte_array_new_len(input.len() as u64);
        for (i, b) in input.iter().enumerate() {
            assert!(
                crate::value::collections::rt_bytes_u8_set(input_arr, i as i64, i64::from(*b)),
                "failed to set input byte"
            );
        }

        assert_eq!(crate::value::collections::rt_array_len(input_arr), 5);
        let first = crate::value::collections::rt_array_get(input_arr, 0);
        assert!(first.is_int());
        assert_eq!(first.as_int(), 104);
        assert!(runtime_byte_array_to_vec(input_arr).is_some());
        assert_eq!(runtime_byte_array_to_vec(input_arr).unwrap(), input.to_vec());

        let result = rt_tls13_sha256(input_arr);
        assert!(!result.is_nil(), "rt_tls13_sha256 returned nil");
        let mut got = Vec::with_capacity(crate::value::collections::rt_array_len(result) as usize);
        let len = crate::value::collections::rt_array_len(result);
        for i in 0..len {
            let value = crate::value::collections::rt_array_get(result, i);
            assert!(value.is_int(), "non-int output");
            let byte = value.as_int();
            assert!((0..=255).contains(&byte));
            got.push(byte as u8);
        }
        assert_eq!(
            got.iter().map(|b| format!("{:02x}", b)).collect::<String>(),
            "2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"
        );
    }

    fn sha2_512_family_hex(f: extern "C" fn(RuntimeValue) -> RuntimeValue, input: &[u8]) -> String {
        let arr = vec_to_runtime_byte_array(input);
        let result = f(arr);
        assert!(!result.is_nil(), "digest returned nil");
        runtime_byte_array_to_vec(result)
            .expect("digest is a byte array")
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    #[test]
    fn test_rt_sha512_sha384_digest_fips_180_4_vectors() {
        let m896 = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(
            sha2_512_family_hex(rt_sha512_digest, b""),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
        assert_eq!(
            sha2_512_family_hex(rt_sha512_digest, b"abc"),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );
        assert_eq!(
            sha2_512_family_hex(rt_sha512_digest, m896),
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
        );
        assert_eq!(
            sha2_512_family_hex(rt_sha384_digest, b"abc"),
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        );
        assert_eq!(
            sha2_512_family_hex(rt_sha384_digest, m896),
            "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039"
        );
    }

    // Reference: the per-element loop the bulk read replaced.
    fn per_element_bytes(data: RuntimeValue) -> Option<Vec<u8>> {
        let len = crate::value::collections::rt_array_len(data);
        if len < 0 {
            return None;
        }
        let mut out = Vec::new();
        for i in 0..len {
            let value = crate::value::collections::rt_array_get(data, i);
            if !value.is_int() || !(0..=255).contains(&value.as_int()) {
                return None;
            }
            out.push(value.as_int() as u8);
        }
        Some(out)
    }

    #[test]
    fn test_bulk_byte_read_matches_per_element_contract() {
        use crate::value::collections::{rt_array_new, rt_array_push, rt_string_bytes, rt_string_new};
        let text = "pub fn x(): 1 -- \u{e9}";
        let string = unsafe { rt_string_new(text.as_ptr(), text.len() as u64) };
        // Boxed-element (tagged) array, the shape `rt_text_to_bytes` returns.
        let tagged = rt_string_bytes(string);
        assert!(crate::value::collections::checked_byte_array_bytes(tagged).is_some());
        assert_eq!(runtime_byte_array_to_vec(tagged), Some(text.as_bytes().to_vec()));
        assert_eq!(runtime_byte_array_to_vec(tagged), per_element_bytes(tagged));
        // Rejections stay rejections: out of range, negative, non-int.
        for bad in [RuntimeValue::from_int(256), RuntimeValue::from_int(-1), string] {
            let array = rt_array_new(2);
            assert!(rt_array_push(array, RuntimeValue::from_int(7)));
            assert!(rt_array_push(array, bad));
            assert_eq!(per_element_bytes(array), None);
            assert_eq!(runtime_byte_array_to_vec(array), None);
        }
        // Empty and non-array inputs keep their previous answers.
        let empty = rt_array_new(0);
        assert_eq!(runtime_byte_array_to_vec(empty), Some(Vec::new()));
        assert_eq!(runtime_byte_array_to_vec(string), per_element_bytes(string));
        assert_eq!(runtime_byte_array_to_vec(RuntimeValue::NIL), per_element_bytes(RuntimeValue::NIL));
    }

    fn digest_hex(out: &[u8; 32]) -> String {
        out.iter().map(|b| format!("{:02x}", b)).collect()
    }

    #[test]
    fn test_rt_sha256_file_raw_v1_known_vector() {
        let dir = std::env::temp_dir();
        let path = dir.join(format!("rt_sha256_file_raw_v1_test_{}.txt", std::process::id()));
        std::fs::write(&path, b"abc").unwrap();
        let c_path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
        let mut out = [0u8; 32];
        let rc = unsafe { rt_sha256_file_raw_v1(c_path.as_ptr(), out.as_mut_ptr()) };
        std::fs::remove_file(&path).ok();
        assert_eq!(rc, 1);
        assert_eq!(
            digest_hex(&out),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn test_rt_sha256_file_raw_v1_empty_file() {
        let dir = std::env::temp_dir();
        let path = dir.join(format!("rt_sha256_file_raw_v1_empty_{}.txt", std::process::id()));
        std::fs::write(&path, b"").unwrap();
        let c_path = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
        let mut out = [0u8; 32];
        let rc = unsafe { rt_sha256_file_raw_v1(c_path.as_ptr(), out.as_mut_ptr()) };
        std::fs::remove_file(&path).ok();
        assert_eq!(rc, 1);
        assert_eq!(
            digest_hex(&out),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn test_rt_sha256_file_raw_v1_fails_closed() {
        let mut out = [0u8; 32];
        // Null path.
        assert_eq!(
            unsafe { rt_sha256_file_raw_v1(std::ptr::null(), out.as_mut_ptr()) },
            0
        );
        // Empty path.
        let empty = std::ffi::CString::new("").unwrap();
        assert_eq!(unsafe { rt_sha256_file_raw_v1(empty.as_ptr(), out.as_mut_ptr()) }, 0);
        // Null out.
        let some_path = std::ffi::CString::new("/does/not/exist").unwrap();
        assert_eq!(
            unsafe { rt_sha256_file_raw_v1(some_path.as_ptr(), std::ptr::null_mut()) },
            0
        );
        // Nonexistent file.
        assert_eq!(
            unsafe { rt_sha256_file_raw_v1(some_path.as_ptr(), out.as_mut_ptr()) },
            0
        );
    }

    #[test]
    fn test_rt_tls13_hkdf_rfc5869_and_rfc8448_vectors() {
        let hex_of = |rv: RuntimeValue| -> String {
            assert!(!rv.is_nil(), "expected byte array, got NIL");
            runtime_byte_array_to_vec(rv)
                .expect("expected valid byte array")
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect()
        };

        // RFC 5869 Appendix A.1 Test Case 1
        let ikm1 = vec_to_runtime_byte_array(&[0x0bu8; 22]);
        let salt1 = vec_to_runtime_byte_array(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c,
        ]);
        let info1 = vec_to_runtime_byte_array(&[0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9]);
        let prk1 = rt_tls13_hkdf_extract(salt1, ikm1);
        assert_eq!(
            hex_of(prk1),
            "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
        );

        // Slot-backed output array (matches Simple `var out: [u8] = []; out.push(0)`).
        let slot_out32 = crate::value::collections::rt_array_new(32);
        for _ in 0..32 {
            crate::value::collections::rt_array_push(slot_out32, RuntimeValue::from_int(0));
        }
        assert_eq!(rt_tls13_hkdf_extract_into(salt1, ikm1, slot_out32), 1);
        assert_eq!(
            hex_of(slot_out32),
            "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
        );

        let okm1 = vec_to_runtime_byte_array(&[0u8; 42]);
        assert_eq!(rt_tls13_hkdf_expand_into(prk1, info1, okm1, 42), 1);
        assert_eq!(
            hex_of(okm1),
            "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
        );

        // RFC 5869 Appendix A.3 Test Case 3 (empty salt, empty info)
        let empty = vec_to_runtime_byte_array(&[]);
        let prk3 = rt_tls13_hkdf_extract(empty, ikm1);
        assert_eq!(
            hex_of(prk3),
            "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
        );

        // RFC 8448 §3 TLS 1.3 Early Secret & Derived Secret
        let zero32 = vec_to_runtime_byte_array(&[0u8; 32]);
        let early = rt_tls13_hkdf_extract(empty, zero32);
        assert_eq!(
            hex_of(early),
            "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a"
        );
        let empty_sha256 = rt_tls13_sha256(empty);
        let derived = rt_tls13_hkdf_expand_label_derived(early, empty_sha256);
        assert_eq!(
            hex_of(derived),
            "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"
        );

        // Generic expand_label + expand_label_into + specialized TLS 1.3 label helpers
        let lbl_derived = vec_to_runtime_byte_array(b"derived");
        assert_eq!(
            hex_of(rt_tls13_hkdf_expand_label(early, lbl_derived, empty_sha256, 32)),
            "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"
        );
        let into32 = vec_to_runtime_byte_array(&[0u8; 32]);
        assert_eq!(
            rt_tls13_hkdf_expand_label_into(early, lbl_derived, empty_sha256, into32, 32),
            1
        );
        assert_eq!(
            hex_of(into32),
            "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"
        );

        assert_eq!(runtime_byte_array_to_vec(rt_tls13_hkdf_expand_label_key(early)).unwrap().len(), 16);
        assert_eq!(runtime_byte_array_to_vec(rt_tls13_hkdf_expand_label_iv(early)).unwrap().len(), 12);
        assert_eq!(runtime_byte_array_to_vec(rt_tls13_hkdf_expand_label_finished(early)).unwrap().len(), 32);
        assert_eq!(
            hex_of(rt_tls13_hkdf_expand_label_client_hs(early, empty_sha256)),
            hex_of(rt_tls13_hkdf_expand_label(
                early,
                vec_to_runtime_byte_array(b"c hs traffic"),
                empty_sha256,
                32
            ))
        );
        assert_eq!(
            hex_of(rt_tls13_hkdf_expand_label_server_hs(early, empty_sha256)),
            hex_of(rt_tls13_hkdf_expand_label(
                early,
                vec_to_runtime_byte_array(b"s hs traffic"),
                empty_sha256,
                32
            ))
        );
        assert_eq!(
            hex_of(rt_tls13_hkdf_expand_label_client_app(early, empty_sha256)),
            hex_of(rt_tls13_hkdf_expand_label(
                early,
                vec_to_runtime_byte_array(b"c ap traffic"),
                empty_sha256,
                32
            ))
        );
        assert_eq!(
            hex_of(rt_tls13_hkdf_expand_label_server_app(early, empty_sha256)),
            hex_of(rt_tls13_hkdf_expand_label(
                early,
                vec_to_runtime_byte_array(b"s ap traffic"),
                empty_sha256,
                32
            ))
        );

        // Fail-closed negative cases: mismatched buffer sizes, negative/oversized length, NIL inputs
        let short_out = vec_to_runtime_byte_array(&[0u8; 16]);
        assert_eq!(rt_tls13_hkdf_extract_into(salt1, ikm1, short_out), 0);
        assert_eq!(rt_tls13_hkdf_expand_into(prk1, info1, short_out, 32), 0);
        assert_eq!(rt_tls13_hkdf_expand_into(prk1, info1, short_out, -1), 0);
        assert!(rt_tls13_hkdf_expand_label(early, lbl_derived, empty_sha256, -1).is_nil());
        assert!(rt_tls13_hkdf_expand_label(early, lbl_derived, empty_sha256, 255 * 32 + 1).is_nil());
        assert!(rt_tls13_hkdf_extract(RuntimeValue::NIL, ikm1).is_nil());
    }
}
