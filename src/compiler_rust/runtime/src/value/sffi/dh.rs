//! Curve25519 Diffie-Hellman key exchange SFFI.
//!
//! Provides ephemeral X25519 DH primitives for SSH key exchange (ECDH).
//! Uses `ring::agreement` for all cryptographic operations.
//!
//! ## Usage pattern (SSH KEX)
//! ```text
//! handle = rt_dh_curve25519_keypair()
//! my_pub = rt_dh_curve25519_public_key(handle)   // [u8; 32]
//! secret = rt_dh_curve25519_shared_secret(handle, their_pub)  // [u8; 32], consumes key
//! rt_dh_curve25519_free(handle)                  // no-op after shared_secret; safe to call
//! ```

use crate::value::RuntimeValue;
use ring::agreement::{self, EphemeralPrivateKey, PublicKey, UnparsedPublicKey, X25519};
use std::collections::HashMap;
use std::sync::Mutex;

struct Keypair {
    private_key: EphemeralPrivateKey,
    public_key_bytes: [u8; 32],
}

lazy_static::lazy_static! {
    static ref DH_MAP: Mutex<HashMap<i64, Keypair>> = Mutex::new(HashMap::new());
}

static DH_COUNTER: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);

/// Generate an ephemeral X25519 keypair and return an opaque handle.
///
/// Returns handle (> 0) on success, -1 on failure.
#[no_mangle]
pub extern "C" fn rt_dh_curve25519_keypair() -> i64 {
    let rng = ring::rand::SystemRandom::new();
    let private_key = match EphemeralPrivateKey::generate(&X25519, &rng) {
        Ok(k) => k,
        Err(_) => return -1,
    };
    let public_key: PublicKey = match private_key.compute_public_key() {
        Ok(k) => k,
        Err(_) => return -1,
    };
    let pub_bytes = public_key.as_ref();
    if pub_bytes.len() != 32 {
        return -1;
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(pub_bytes);

    let handle = DH_COUNTER.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    DH_MAP.lock().unwrap().insert(
        handle,
        Keypair {
            private_key,
            public_key_bytes: arr,
        },
    );
    handle
}

/// Return the public key bytes ([u8; 32]) as a RuntimeValue byte array.
///
/// Returns empty array if handle is invalid.
#[no_mangle]
pub extern "C" fn rt_dh_curve25519_public_key(handle: i64) -> RuntimeValue {
    let map = DH_MAP.lock().unwrap();
    match map.get(&handle) {
        Some(kp) => vec_to_runtime_byte_array(&kp.public_key_bytes),
        None => crate::value::collections::rt_array_new(0),
    }
}

/// Compute the shared secret from our private key and their public key.
///
/// `their_pub` must be a RuntimeValue byte array of exactly 32 bytes.
/// Consumes the private key (removes from store).
/// Returns [u8; 32] shared secret as a RuntimeValue byte array, or empty on error.
#[no_mangle]
pub extern "C" fn rt_dh_curve25519_shared_secret(handle: i64, their_pub: RuntimeValue) -> RuntimeValue {
    let their_bytes = match runtime_byte_array_to_vec(their_pub) {
        Some(v) if v.len() == 32 => v,
        _ => return crate::value::collections::rt_array_new(0),
    };

    let kp = {
        let mut map = DH_MAP.lock().unwrap();
        map.remove(&handle)
    };
    let kp = match kp {
        Some(k) => k,
        None => return crate::value::collections::rt_array_new(0),
    };

    let peer_pub = UnparsedPublicKey::new(&X25519, &their_bytes);
    let result = agreement::agree_ephemeral(kp.private_key, &peer_pub, |secret| {
        let mut out = [0u8; 32];
        out.copy_from_slice(secret);
        out
    });

    match result {
        Ok(secret) => vec_to_runtime_byte_array(&secret),
        Err(_) => crate::value::collections::rt_array_new(0),
    }
}

/// Free the keypair identified by `handle`.
///
/// Safe to call after `rt_dh_curve25519_shared_secret` (already removed) or
/// with an invalid handle.
#[no_mangle]
pub extern "C" fn rt_dh_curve25519_free(handle: i64) {
    DH_MAP.lock().unwrap().remove(&handle);
}

// ---------------------------------------------------------------------------
// Internal helpers (mirrors ws_mask.rs pattern)
// ---------------------------------------------------------------------------

fn runtime_byte_array_to_vec(data: RuntimeValue) -> Option<Vec<u8>> {
    let len = crate::value::collections::rt_array_len(data);
    if len < 0 {
        return None;
    }
    let mut out = Vec::with_capacity(len as usize);
    for i in 0..len {
        let v = crate::value::collections::rt_array_get(data, i);
        if !v.is_int() {
            return None;
        }
        let byte = v.as_int();
        if !(0..=255).contains(&byte) {
            return None;
        }
        out.push(byte as u8);
    }
    Some(out)
}

fn vec_to_runtime_byte_array(bytes: &[u8]) -> RuntimeValue {
    let array = crate::value::collections::rt_array_new(bytes.len() as u64);
    for &b in bytes {
        let val = RuntimeValue::from_int(b as i64);
        crate::value::collections::rt_array_push(array, val);
    }
    array
}

// ---------------------------------------------------------------------------
// RFC 7748 X25519 raw scalar multiplication ABI (`rt_tls13_x25519_*`)
// ---------------------------------------------------------------------------

type X25519Gf = [i64; 16];

const X25519_121665: X25519Gf = [0xdb41, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

#[inline]
fn x25519_car(o: &mut X25519Gf) {
    for _ in 0..2 {
        for i in 0..16 {
            let v = o[i];
            let c = if v >= 0 { v >> 16 } else { -((-v + 65535) >> 16) };
            o[i] = v - c * 65536;
            if i < 15 {
                o[i + 1] += c;
            } else {
                o[0] += c * 38;
            }
        }
    }
}

#[inline]
fn x25519_add(a: &X25519Gf, b: &X25519Gf) -> X25519Gf {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = a[i] + b[i];
    }
    o
}

#[inline]
fn x25519_sub(a: &X25519Gf, b: &X25519Gf) -> X25519Gf {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = a[i] - b[i];
    }
    o
}

#[inline]
fn x25519_mul(a: &X25519Gf, b: &X25519Gf) -> X25519Gf {
    let mut t = [0i64; 31];
    for i in 0..16 {
        for j in 0..16 {
            t[i + j] += a[i] * b[j];
        }
    }
    for i in 0..15 {
        t[i] += 38 * t[i + 16];
    }
    let mut o = [0i64; 16];
    o.copy_from_slice(&t[..16]);
    x25519_car(&mut o);
    x25519_car(&mut o);
    o
}

#[inline]
fn x25519_sq(a: &X25519Gf) -> X25519Gf {
    x25519_mul(a, a)
}

#[inline]
fn x25519_sel(p: &mut X25519Gf, q: &mut X25519Gf, b: i64) {
    let c = !(b - 1);
    for i in 0..16 {
        let t = c & (p[i] ^ q[i]);
        p[i] ^= t;
        q[i] ^= t;
    }
}

fn x25519_inv(input: &X25519Gf) -> X25519Gf {
    let mut c = *input;
    for a in (0..=253).rev() {
        c = x25519_sq(&c);
        if a != 2 && a != 4 {
            c = x25519_mul(&c, input);
        }
    }
    c
}

fn x25519_unpack(bytes: &[u8; 32]) -> X25519Gf {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = i64::from(bytes[2 * i]) + (i64::from(bytes[2 * i + 1]) << 8);
    }
    o[15] &= 0x7fff;
    o
}

fn x25519_pack(n: &X25519Gf) -> [u8; 32] {
    let mut t = *n;
    let mut m = [0i64; 16];
    x25519_car(&mut t);
    x25519_car(&mut t);
    x25519_car(&mut t);
    for _ in 0..2 {
        m[0] = t[0] - 0xffed;
        for i in 1..15 {
            m[i] = t[i] - 0xffff - ((m[i - 1] >> 16) & 1);
            m[i - 1] &= 0xffff;
        }
        m[15] = t[15] - 0x7fff - ((m[14] >> 16) & 1);
        let b = (m[15] >> 16) & 1;
        m[14] &= 0xffff;
        x25519_sel(&mut t, &mut m, 1 - b);
    }
    let mut out = [0u8; 32];
    for i in 0..16 {
        out[2 * i] = (t[i] & 0xff) as u8;
        out[2 * i + 1] = ((t[i] >> 8) & 0xff) as u8;
    }
    out
}

pub(crate) fn x25519_scalarmult_rfc7748(scalar: &[u8; 32], point: &[u8; 32]) -> [u8; 32] {
    use zeroize::Zeroize;

    let mut z = *scalar;
    z[0] &= 248;
    z[31] = (z[31] & 127) | 64;

    let mut x = x25519_unpack(point);
    let mut a = [0i64; 16];
    let mut b = x;
    let mut c = [0i64; 16];
    let mut d = [0i64; 16];
    a[0] = 1;
    d[0] = 1;

    for i in (0..=254).rev() {
        let r = i64::from((z[i >> 3] >> (i & 7)) & 1);
        x25519_sel(&mut a, &mut b, r);
        x25519_sel(&mut c, &mut d, r);
        let e = x25519_add(&a, &c);
        a = x25519_sub(&a, &c);
        c = x25519_add(&b, &d);
        b = x25519_sub(&b, &d);
        d = x25519_sq(&e);
        let f = x25519_sq(&a);
        a = x25519_mul(&c, &a);
        c = x25519_mul(&b, &e);
        let e2 = x25519_add(&a, &c);
        a = x25519_sub(&a, &c);
        b = x25519_sq(&a);
        c = x25519_sub(&d, &f);
        a = x25519_mul(&c, &X25519_121665);
        a = x25519_add(&a, &d);
        c = x25519_mul(&c, &a);
        a = x25519_mul(&d, &f);
        d = x25519_mul(&b, &x);
        b = x25519_sq(&e2);
        x25519_sel(&mut a, &mut b, r);
        x25519_sel(&mut c, &mut d, r);
    }

    let inv_c = x25519_inv(&c);
    let res_gf = x25519_mul(&a, &inv_c);
    let out = x25519_pack(&res_gf);

    z.zeroize();
    a.zeroize();
    b.zeroize();
    c.zeroize();
    d.zeroize();
    x.zeroize();
    out
}

/// RFC 7748 X25519 public key derivation (`X25519(scalar, 9)`).
/// Returns 32-byte `[u8]` array on success, or empty `[]` on invalid input.
#[no_mangle]
pub extern "C" fn rt_tls13_x25519_public_key(scalar: RuntimeValue) -> RuntimeValue {
    use zeroize::Zeroize;

    let Some(mut scalar_vec) = crate::value::collections::checked_byte_array_bytes(scalar)
        .flatten()
        .or_else(|| runtime_byte_array_to_vec(scalar))
    else {
        return crate::value::collections::rt_array_new(0);
    };
    if scalar_vec.len() != 32 {
        scalar_vec.zeroize();
        return crate::value::collections::rt_array_new(0);
    }
    let mut scalar_arr = [0u8; 32];
    scalar_arr.copy_from_slice(&scalar_vec);
    scalar_vec.zeroize();

    let mut basepoint = [0u8; 32];
    basepoint[0] = 9;
    let mut pub_bytes = x25519_scalarmult_rfc7748(&scalar_arr, &basepoint);
    scalar_arr.zeroize();
    let rv = vec_to_runtime_byte_array(&pub_bytes);
    pub_bytes.zeroize();
    rv
}

/// RFC 7748 X25519 shared secret (`X25519(scalar, point)`).
/// Rejects low-order peer points that produce an all-zero shared secret (RFC 7748 §6.1 / RFC 8446 §7.4.2),
/// returning empty `[]` on any malformed or low-order input.
#[no_mangle]
pub extern "C" fn rt_tls13_x25519_shared_secret(
    scalar: RuntimeValue,
    point: RuntimeValue,
) -> RuntimeValue {
    use zeroize::Zeroize;

    let Some(mut scalar_vec) = crate::value::collections::checked_byte_array_bytes(scalar)
        .flatten()
        .or_else(|| runtime_byte_array_to_vec(scalar))
    else {
        return crate::value::collections::rt_array_new(0);
    };
    let Some(mut point_vec) = crate::value::collections::checked_byte_array_bytes(point)
        .flatten()
        .or_else(|| runtime_byte_array_to_vec(point))
    else {
        scalar_vec.zeroize();
        return crate::value::collections::rt_array_new(0);
    };
    if scalar_vec.len() != 32 || point_vec.len() != 32 {
        scalar_vec.zeroize();
        point_vec.zeroize();
        return crate::value::collections::rt_array_new(0);
    }
    let mut scalar_arr = [0u8; 32];
    let mut point_arr = [0u8; 32];
    scalar_arr.copy_from_slice(&scalar_vec);
    point_arr.copy_from_slice(&point_vec);
    scalar_vec.zeroize();
    point_vec.zeroize();

    let mut out = x25519_scalarmult_rfc7748(&scalar_arr, &point_arr);
    scalar_arr.zeroize();
    point_arr.zeroize();

    let mut nz = 0u8;
    for &b in &out {
        nz |= b;
    }
    if nz == 0 {
        out.zeroize();
        return crate::value::collections::rt_array_new(0);
    }
    let rv = vec_to_runtime_byte_array(&out);
    out.zeroize();
    rv
}

#[cfg(test)]
mod x25519_tests {
    use super::*;

    #[test]
    fn test_rt_tls13_x25519_rfc7748_vectors_and_low_order_rejection() {
        const A_PRIV: [u8; 32] = [
            0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66, 0x45,
            0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x2a,
        ];
        const A_PUB_EXP: [u8; 32] = [
            0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7, 0x5a,
            0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4, 0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a,
        ];
        const B_PRIV: [u8; 32] = [
            0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e, 0xe6,
            0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88, 0xe0, 0xeb,
        ];
        const B_PUB_EXP: [u8; 32] = [
            0xde, 0x9e, 0xdb, 0x7d, 0x7b, 0x7d, 0xc1, 0xb4, 0xd3, 0x5b, 0x61, 0xc2, 0xec, 0xe4, 0x35, 0x37,
            0x3f, 0x83, 0x43, 0xc8, 0x5b, 0x78, 0x67, 0x4d, 0xad, 0xfc, 0x7e, 0x14, 0x6f, 0x88, 0x2b, 0x4f,
        ];
        const SHARED_EXP: [u8; 32] = [
            0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
            0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42,
        ];

        let ap = vec_to_runtime_byte_array(&A_PRIV);
        let bp = vec_to_runtime_byte_array(&B_PRIV);
        let apub = rt_tls13_x25519_public_key(ap);
        let bpub = rt_tls13_x25519_public_key(bp);
        assert_eq!(runtime_byte_array_to_vec(apub).as_deref(), Some(A_PUB_EXP.as_slice()));
        assert_eq!(runtime_byte_array_to_vec(bpub).as_deref(), Some(B_PUB_EXP.as_slice()));

        let s1 = rt_tls13_x25519_shared_secret(ap, bpub);
        let s2 = rt_tls13_x25519_shared_secret(bp, apub);
        assert_eq!(runtime_byte_array_to_vec(s1).as_deref(), Some(SHARED_EXP.as_slice()));
        assert_eq!(runtime_byte_array_to_vec(s2).as_deref(), Some(SHARED_EXP.as_slice()));

        let low_order = vec_to_runtime_byte_array(&[0u8; 32]);
        let rejected = rt_tls13_x25519_shared_secret(ap, low_order);
        assert_eq!(crate::value::collections::rt_array_len(rejected), 0);

        let short_scalar = vec_to_runtime_byte_array(&A_PRIV[..31]);
        assert_eq!(
            crate::value::collections::rt_array_len(rt_tls13_x25519_public_key(short_scalar)),
            0
        );
    }
}
