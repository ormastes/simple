use crate::error::CompileError;
use crate::value::Value;
use ring::{digest, hmac};
use zeroize::Zeroize;

const SHA256_LEN: usize = 32;

fn expect_byte_array(name: &str, value: &Value) -> Result<Vec<u8>, CompileError> {
    value
        .try_array_bytes()
        .ok_or_else(|| CompileError::runtime(format!("{name} expects an array of byte values")))
}

fn expect_length(name: &str, value: &Value) -> Result<usize, CompileError> {
    match value {
        Value::Int(n) if *n >= 0 => Ok(*n as usize),
        Value::UInt { value, .. } => Ok(*value as usize),
        _ => Err(CompileError::runtime(format!(
            "{name} expects a non-negative integer length"
        ))),
    }
}

fn bytes_value(bytes: &[u8]) -> Value {
    Value::byte_array(bytes.to_vec())
}

fn sha256_bytes(data: &[u8]) -> Vec<u8> {
    digest::digest(&digest::SHA256, data).as_ref().to_vec()
}

fn hmac_sha256(key: &[u8], data_parts: &[&[u8]]) -> Vec<u8> {
    let key = hmac::Key::new(hmac::HMAC_SHA256, key);
    let mut ctx = hmac::Context::with_key(&key);
    for part in data_parts {
        ctx.update(part);
    }
    ctx.sign().as_ref().to_vec()
}

fn hkdf_extract_sha256(salt: &[u8], ikm: &[u8]) -> Vec<u8> {
    hmac_sha256(salt, &[ikm])
}

fn hkdf_expand_sha256(prk: &[u8], info: &[u8], length: usize) -> Vec<u8> {
    let mut okm = Vec::with_capacity(length);
    let mut prev: Vec<u8> = Vec::new();
    let mut counter: u8 = 1;

    while okm.len() < length {
        let counter_buf = [counter];
        prev = hmac_sha256(prk, &[&prev, info, &counter_buf]);
        okm.extend_from_slice(&prev);
        counter = counter.wrapping_add(1);
    }

    okm.truncate(length);
    okm
}

fn tls13_hkdf_label(label_tail: &[u8], context: &[u8], length: usize) -> Vec<u8> {
    let mut label = Vec::with_capacity(6 + label_tail.len());
    label.extend_from_slice(b"tls13 ");
    label.extend_from_slice(label_tail);

    let mut info = Vec::with_capacity(2 + 1 + label.len() + 1 + context.len());
    info.push(((length >> 8) & 0xFF) as u8);
    info.push((length & 0xFF) as u8);
    info.push(label.len() as u8);
    info.extend_from_slice(&label);
    info.push(context.len() as u8);
    info.extend_from_slice(context);
    info
}

fn hkdf_expand_label_sha256(secret: &[u8], label_tail: &[u8], context: &[u8], length: usize) -> Vec<u8> {
    let info = tls13_hkdf_label(label_tail, context, length);
    hkdf_expand_sha256(secret, &info, length)
}

fn expand_label_fixed(
    args: &[Value],
    label_tail: &[u8],
    context_arg: Option<&Value>,
    length: usize,
    name: &str,
) -> Result<Value, CompileError> {
    let secret = expect_byte_array(name, &args[0])?;
    let context = if let Some(value) = context_arg {
        expect_byte_array(name, value)?
    } else {
        Vec::new()
    };
    Ok(bytes_value(&hkdf_expand_label_sha256(
        &secret, label_tail, &context, length,
    )))
}

pub fn rt_tls13_sha256(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime("rt_tls13_sha256 expects 1 argument".to_string()));
    }
    let data = expect_byte_array("rt_tls13_sha256", &args[0])?;
    Ok(bytes_value(&sha256_bytes(&data)))
}

pub fn rt_tls13_hkdf_extract(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_extract expects 2 arguments".to_string(),
        ));
    }
    let salt = expect_byte_array("rt_tls13_hkdf_extract", &args[0])?;
    let ikm = expect_byte_array("rt_tls13_hkdf_extract", &args[1])?;
    Ok(bytes_value(&hkdf_extract_sha256(&salt, &ikm)))
}

pub fn rt_tls13_hkdf_extract_into(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 3 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_extract_into expects 3 arguments".to_string(),
        ));
    }
    let _salt = expect_byte_array("rt_tls13_hkdf_extract_into", &args[0])?;
    let _ikm = expect_byte_array("rt_tls13_hkdf_extract_into", &args[1])?;
    let _out = expect_byte_array("rt_tls13_hkdf_extract_into", &args[2])?;
    Ok(Value::Int(0))
}

pub fn rt_tls13_hkdf_expand_into(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_into expects 4 arguments".to_string(),
        ));
    }
    let _prk = expect_byte_array("rt_tls13_hkdf_expand_into", &args[0])?;
    let _info = expect_byte_array("rt_tls13_hkdf_expand_into", &args[1])?;
    let _out = expect_byte_array("rt_tls13_hkdf_expand_into", &args[2])?;
    let _len = expect_length("rt_tls13_hkdf_expand_into", &args[3])?;
    Ok(Value::Int(0))
}

pub fn rt_tls13_hkdf_expand_label(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 4 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label expects 4 arguments".to_string(),
        ));
    }
    let secret = expect_byte_array("rt_tls13_hkdf_expand_label", &args[0])?;
    let label_tail = expect_byte_array("rt_tls13_hkdf_expand_label", &args[1])?;
    let context = expect_byte_array("rt_tls13_hkdf_expand_label", &args[2])?;
    let length = expect_length("rt_tls13_hkdf_expand_label", &args[3])?;
    Ok(bytes_value(&hkdf_expand_label_sha256(
        &secret,
        &label_tail,
        &context,
        length,
    )))
}

pub fn rt_tls13_hkdf_expand_label_into(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 5 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_into expects 5 arguments".to_string(),
        ));
    }
    let _secret = expect_byte_array("rt_tls13_hkdf_expand_label_into", &args[0])?;
    let _label_tail = expect_byte_array("rt_tls13_hkdf_expand_label_into", &args[1])?;
    let _context = expect_byte_array("rt_tls13_hkdf_expand_label_into", &args[2])?;
    let _out = expect_byte_array("rt_tls13_hkdf_expand_label_into", &args[3])?;
    let _len = expect_length("rt_tls13_hkdf_expand_label_into", &args[4])?;
    Ok(Value::Int(0))
}

pub fn rt_tls13_hkdf_expand_label_derived(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_derived expects 2 arguments".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"derived",
        Some(&args[1]),
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_derived",
    )
}

pub fn rt_tls13_hkdf_expand_label_key(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_key expects 1 argument".to_string(),
        ));
    }
    expand_label_fixed(args, b"key", None, 16, "rt_tls13_hkdf_expand_label_key")
}

pub fn rt_tls13_hkdf_expand_label_iv(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_iv expects 1 argument".to_string(),
        ));
    }
    expand_label_fixed(args, b"iv", None, 12, "rt_tls13_hkdf_expand_label_iv")
}

pub fn rt_tls13_hkdf_expand_label_finished(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_finished expects 1 argument".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"finished",
        None,
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_finished",
    )
}

pub fn rt_tls13_hkdf_expand_label_client_hs(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_client_hs expects 2 arguments".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"c hs traffic",
        Some(&args[1]),
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_client_hs",
    )
}

pub fn rt_tls13_hkdf_expand_label_server_hs(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_server_hs expects 2 arguments".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"s hs traffic",
        Some(&args[1]),
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_server_hs",
    )
}

pub fn rt_tls13_hkdf_expand_label_client_app(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_client_app expects 2 arguments".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"c ap traffic",
        Some(&args[1]),
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_client_app",
    )
}

pub fn rt_tls13_hkdf_expand_label_server_app(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Err(CompileError::runtime(
            "rt_tls13_hkdf_expand_label_server_app expects 2 arguments".to_string(),
        ));
    }
    expand_label_fixed(
        args,
        b"s ap traffic",
        Some(&args[1]),
        SHA256_LEN,
        "rt_tls13_hkdf_expand_label_server_app",
    )
}

// ---------------------------------------------------------------------------
// RFC 7748 X25519 raw scalar multiplication (`rt_tls13_x25519_*`)
// ---------------------------------------------------------------------------

type X25519Fe = [i64; 16];

#[inline]
fn x25519_fe_carry(o: &mut X25519Fe) {
    for i in 0..16 {
        o[i] += 1_i64 << 16;
        let c = o[i] >> 16;
        if i < 15 {
            o[i + 1] += c - 1;
        } else {
            o[0] += 38 * (c - 1);
        }
        o[i] -= c << 16;
    }
}

#[inline]
fn x25519_fe_cswap(p: &mut X25519Fe, q: &mut X25519Fe, b: i64) {
    let mask = !(b - 1);
    for i in 0..16 {
        let t = mask & (p[i] ^ q[i]);
        p[i] ^= t;
        q[i] ^= t;
    }
}

#[inline]
fn x25519_fe_add(a: &X25519Fe, b: &X25519Fe) -> X25519Fe {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = a[i] + b[i];
    }
    o
}

#[inline]
fn x25519_fe_sub(a: &X25519Fe, b: &X25519Fe) -> X25519Fe {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = a[i] - b[i];
    }
    o
}

fn x25519_fe_mul(a: &X25519Fe, b: &X25519Fe) -> X25519Fe {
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
    x25519_fe_carry(&mut o);
    x25519_fe_carry(&mut o);
    o
}

#[inline]
fn x25519_fe_sq(a: &X25519Fe) -> X25519Fe {
    x25519_fe_mul(a, a)
}

fn x25519_fe_inv(i_in: &X25519Fe) -> X25519Fe {
    let mut c = *i_in;
    for a in (0..=253).rev() {
        c = x25519_fe_sq(&c);
        if a != 2 && a != 4 {
            c = x25519_fe_mul(&c, i_in);
        }
    }
    c
}

fn x25519_fe_unpack(s: &[u8; 32]) -> X25519Fe {
    let mut o = [0i64; 16];
    for i in 0..16 {
        o[i] = i64::from(s[2 * i]) + (i64::from(s[2 * i + 1]) << 8);
    }
    o[15] &= 0x7fff;
    o
}

fn x25519_fe_pack(n: &X25519Fe) -> [u8; 32] {
    let mut t = *n;
    x25519_fe_carry(&mut t);
    x25519_fe_carry(&mut t);
    x25519_fe_carry(&mut t);
    let mut m = [0i64; 16];
    for _ in 0..2 {
        m[0] = t[0] - 0xffed;
        for i in 1..15 {
            m[i] = t[i] - 0xffff - ((m[i - 1] >> 16) & 1);
            m[i - 1] &= 0xffff;
        }
        m[15] = t[15] - 0x7fff - ((m[14] >> 16) & 1);
        let b = (m[15] >> 16) & 1;
        m[14] &= 0xffff;
        x25519_fe_cswap(&mut t, &mut m, 1 - b);
    }
    let mut out = [0u8; 32];
    for i in 0..16 {
        out[2 * i] = (t[i] & 0xff) as u8;
        out[2 * i + 1] = ((t[i] >> 8) & 0xff) as u8;
    }
    out
}

fn x25519_scalarmult(scalar: &[u8; 32], u_point: &[u8; 32]) -> [u8; 32] {
    const A24: X25519Fe = [0xdb41, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut z = *scalar;
    z[0] &= 248;
    z[31] = (z[31] & 127) | 64;

    let x = x25519_fe_unpack(u_point);
    let mut a = [0i64; 16];
    a[0] = 1;
    let mut b = x;
    let mut c = [0i64; 16];
    let mut d = [0i64; 16];
    d[0] = 1;

    for i in (0..=254).rev() {
        let bit = i64::from((z[i >> 3] >> (i & 7)) & 1);
        x25519_fe_cswap(&mut a, &mut b, bit);
        x25519_fe_cswap(&mut c, &mut d, bit);
        let e = x25519_fe_add(&a, &c);
        a = x25519_fe_sub(&a, &c);
        c = x25519_fe_add(&b, &d);
        b = x25519_fe_sub(&b, &d);
        d = x25519_fe_sq(&e);
        let f = x25519_fe_sq(&a);
        a = x25519_fe_mul(&c, &a);
        c = x25519_fe_mul(&b, &e);
        let e2 = x25519_fe_add(&a, &c);
        a = x25519_fe_sub(&a, &c);
        b = x25519_fe_sq(&a);
        c = x25519_fe_sub(&d, &f);
        a = x25519_fe_mul(&c, &A24);
        a = x25519_fe_add(&a, &d);
        c = x25519_fe_mul(&c, &a);
        a = x25519_fe_mul(&d, &f);
        d = x25519_fe_mul(&b, &x);
        b = x25519_fe_sq(&e2);
        x25519_fe_cswap(&mut a, &mut b, bit);
        x25519_fe_cswap(&mut c, &mut d, bit);
    }

    z.zeroize();
    let inv_c = x25519_fe_inv(&c);
    let out_fe = x25519_fe_mul(&a, &inv_c);
    x25519_fe_pack(&out_fe)
}

pub fn rt_tls13_x25519_public_key(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 1 {
        return Ok(bytes_value(&[]));
    }
    let Some(mut scalar) = args[0].try_array_bytes() else {
        return Ok(bytes_value(&[]));
    };
    if scalar.len() != 32 {
        scalar.zeroize();
        return Ok(bytes_value(&[]));
    }
    let mut k = [0u8; 32];
    k.copy_from_slice(&scalar);
    scalar.zeroize();
    let mut basepoint = [0u8; 32];
    basepoint[0] = 9;
    let pubkey = x25519_scalarmult(&k, &basepoint);
    k.zeroize();
    Ok(bytes_value(&pubkey))
}

pub fn rt_tls13_x25519_shared_secret(args: &[Value]) -> Result<Value, CompileError> {
    if args.len() != 2 {
        return Ok(bytes_value(&[]));
    }
    let Some(mut scalar) = args[0].try_array_bytes() else {
        return Ok(bytes_value(&[]));
    };
    let Some(point) = args[1].try_array_bytes() else {
        scalar.zeroize();
        return Ok(bytes_value(&[]));
    };
    if scalar.len() != 32 || point.len() != 32 {
        scalar.zeroize();
        return Ok(bytes_value(&[]));
    }
    let mut k = [0u8; 32];
    k.copy_from_slice(&scalar);
    scalar.zeroize();
    let mut u = [0u8; 32];
    u.copy_from_slice(&point);
    let mut shared = x25519_scalarmult(&k, &u);
    k.zeroize();
    let mut acc = 0u8;
    for &b in &shared {
        acc |= b;
    }
    if acc == 0 {
        shared.zeroize();
        return Ok(bytes_value(&[]));
    }
    let val = bytes_value(&shared);
    shared.zeroize();
    Ok(val)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_interp_rt_tls13_x25519_rfc7748_and_low_order_rejection() {
        let a_priv: [u8; 32] = [
            0x77, 0x07, 0x6d, 0x0a, 0x73, 0x18, 0xa5, 0x7d, 0x3c, 0x16, 0xc1, 0x72, 0x51, 0xb2, 0x66, 0x45,
            0xdf, 0x4c, 0x2f, 0x87, 0xeb, 0xc0, 0x99, 0x2a, 0xb1, 0x77, 0xfb, 0xa5, 0x1d, 0xb9, 0x2c, 0x2a,
        ];
        let a_pub_exp: [u8; 32] = [
            0x85, 0x20, 0xf0, 0x09, 0x89, 0x30, 0xa7, 0x54, 0x74, 0x8b, 0x7d, 0xdc, 0xb4, 0x3e, 0xf7, 0x5a,
            0x0d, 0xbf, 0x3a, 0x0d, 0x26, 0x38, 0x1a, 0xf4, 0xeb, 0xa4, 0xa9, 0x8e, 0xaa, 0x9b, 0x4e, 0x6a,
        ];
        let b_priv: [u8; 32] = [
            0x5d, 0xab, 0x08, 0x7e, 0x62, 0x4a, 0x8a, 0x4b, 0x79, 0xe1, 0x7f, 0x8b, 0x83, 0x80, 0x0e, 0xe6,
            0x6f, 0x3b, 0xb1, 0x29, 0x26, 0x18, 0xb6, 0xfd, 0x1c, 0x2f, 0x8b, 0x27, 0xff, 0x88, 0xe0, 0xeb,
        ];
        let shared_exp: [u8; 32] = [
            0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1, 0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
            0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33, 0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42,
        ];
        let apub = rt_tls13_x25519_public_key(&[bytes_value(&a_priv)]).unwrap();
        assert_eq!(apub.try_array_bytes().unwrap().as_slice(), &a_pub_exp);
        let bpub = rt_tls13_x25519_public_key(&[bytes_value(&b_priv)]).unwrap();
        let s1 = rt_tls13_x25519_shared_secret(&[bytes_value(&a_priv), bpub]).unwrap();
        assert_eq!(s1.try_array_bytes().unwrap().as_slice(), &shared_exp);
        let rejected = rt_tls13_x25519_shared_secret(&[bytes_value(&a_priv), bytes_value(&[0u8; 32])]).unwrap();
        assert!(rejected.try_array_bytes().unwrap().is_empty());
    }
}
