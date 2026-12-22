//! Portable scalar fallback for ML-KEM q=3329 NTT/INTT runtime externs.
//!
//! Matches the `backend == 0` contract in `src/runtime/runtime_simd_dispatch.c`:
//! the Rust seed does not execute AVX2/NEON/RVV intrinsics here, so
//! `rt_mlkem_ntt_simd_backend` honestly reports `0`, `rt_mlkem_ntt_simd_hits`
//! reports `0`, and `rt_mlkem_ntt_simd_observed_rvv_vlen_bits` reports `0`.
//! `rt_mlkem_ntt_simd_batch` runs the real portable q=3329 NTT/INTT transform
//! over 256-coefficient polynomial blocks and wipes its scratch buffer.

use core::cell::Cell;

use super::collections::{rt_array_get, rt_array_len_safe, rt_array_new, rt_array_push};
use super::core::RuntimeValue;

const MLKEM_Q: i64 = 3329;
const MLKEM_INV_SCALE: i64 = 3303;

const MLKEM_NTT_ZETAS: [i32; 128] = [
       1, 1729, 2580, 3289, 2642,  630, 1897,  848,
    1062, 1919,  193,  797, 2786, 3260,  569, 1746,
     296, 2447, 1339, 1476, 3046,   56, 2240, 1333,
    1426, 2094,  535, 2882, 2393, 2879, 1974,  821,
     289,  331, 3253, 1756, 1197, 2304, 2277, 2055,
     650, 1977, 2513,  632, 2865,   33, 1320, 1915,
    2319, 1435,  807,  452, 1438, 2868, 1534, 2402,
    2647, 2617, 1481,  648, 2474, 3110, 1227,  910,
      17, 2761,  583, 2649, 1637,  723, 2288, 1100,
    1409, 2662, 3281,  233,  756, 2156, 3015, 3050,
    1703, 1651, 2789, 1789, 1847,  952, 1461, 2687,
     939, 2308, 2437, 2388,  733, 2337,  268,  641,
    1584, 2298, 2037, 3220,  375, 2549, 2090, 1645,
    1063,  319, 2773,  757, 2099,  561, 2466, 2594,
    2804, 1092,  403, 1026, 1143, 2150, 2775,  886,
    1722, 1212, 1874, 1029, 2110, 2935,  885, 2154,
];

thread_local! {
    static MLKEM_NTT_SIMD_HITS: Cell<u64> = const { Cell::new(0) };
    static MLKEM_NTT_SIMD_OBSERVED_RVV_VLEN_BITS: Cell<u64> = const { Cell::new(0) };
}

#[inline]
fn mlkem_modq_i64(value: i64) -> i32 {
    let reduced = value % MLKEM_Q;
    (if reduced < 0 { reduced + MLKEM_Q } else { reduced }) as i32
}

fn mlkem_ntt_one_scalar(f: &mut [i32; 256], inverse: bool) {
    let mut k: isize = if inverse { 127 } else { 1 };
    let mut len: usize = if inverse { 2 } else { 128 };
    while if inverse { len <= 128 } else { len >= 2 } {
        let mut start = 0usize;
        while start < 256 {
            let zeta = MLKEM_NTT_ZETAS[k as usize] as i64;
            k += if inverse { -1 } else { 1 };
            let end = start + len;
            for j in start..end {
                let lo = f[j] as i64;
                let hi = f[j + len] as i64;
                if inverse {
                    f[j] = mlkem_modq_i64(lo + hi);
                    f[j + len] = mlkem_modq_i64(zeta * mlkem_modq_i64(hi - lo) as i64);
                } else {
                    let product = mlkem_modq_i64(zeta * hi) as i64;
                    f[j] = mlkem_modq_i64(lo + product);
                    f[j + len] = mlkem_modq_i64(lo - product);
                }
            }
            start += 2 * len;
        }
        len = if inverse { len * 2 } else { len / 2 };
    }
    if inverse {
        for coeff in f.iter_mut() {
            *coeff = mlkem_modq_i64((*coeff as i64) * MLKEM_INV_SCALE);
        }
    }
}

/// Execute the portable scalar ML-KEM NTT or inverse NTT over zero or more
/// 256-coefficient polynomial blocks.
///
/// Returns an empty vector when `coefficients.len()` is `0` or not a multiple
/// of `256`, matching `rt_mlkem_ntt_simd_batch` in `runtime_simd_dispatch.c`.
pub fn mlkem_ntt_simd_batch_slice(coefficients: &[i64], inverse: bool) -> Vec<i64> {
    let count = coefficients.len();
    if count == 0 || count % 256 != 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(count);
    for chunk in coefficients.chunks_exact(256) {
        let mut work = [0i32; 256];
        for (dst, &src) in work.iter_mut().zip(chunk.iter()) {
            *dst = mlkem_modq_i64(src);
        }
        mlkem_ntt_one_scalar(&mut work, inverse);
        for &coeff in work.iter() {
            out.push(coeff as i64);
        }
        // Coefficients can carry secret material; prevent dead-store elimination.
        for slot in work.iter_mut() {
            unsafe {
                core::ptr::write_volatile(slot, 0);
            }
        }
    }
    out
}

/// Active ML-KEM NTT SIMD backend code (`0=scalar, 1=AVX2, 2=NEON, 3=RVV`).
/// The Rust seed uses the portable scalar path and honestly reports `0`.
#[no_mangle]
pub extern "C" fn rt_mlkem_ntt_simd_backend() -> i64 {
    0
}

/// Observed SIMD butterfly chunk count for the last batch on this thread.
#[no_mangle]
pub extern "C" fn rt_mlkem_ntt_simd_hits() -> i64 {
    MLKEM_NTT_SIMD_HITS.with(|hits| hits.get().min(i64::MAX as u64) as i64)
}

/// Observed RVV VLEN in bits for the last batch on this thread.
#[no_mangle]
pub extern "C" fn rt_mlkem_ntt_simd_observed_rvv_vlen_bits() -> i64 {
    MLKEM_NTT_SIMD_OBSERVED_RVV_VLEN_BITS.with(|vlen| vlen.get().min(i64::MAX as u64) as i64)
}

/// Reset the per-thread ML-KEM NTT SIMD receipt counters and return `0`.
#[no_mangle]
pub extern "C" fn rt_mlkem_ntt_simd_reset() -> i64 {
    MLKEM_NTT_SIMD_HITS.with(|hits| hits.set(0));
    MLKEM_NTT_SIMD_OBSERVED_RVV_VLEN_BITS.with(|vlen| vlen.set(0));
    0
}

fn wipe_i64_slice(buf: &mut [i64]) {
    // Coefficients can carry secret material; prevent dead-store elimination.
    for slot in buf.iter_mut() {
        unsafe {
            core::ptr::write_volatile(slot, 0);
        }
    }
}

/// Execute the portable scalar ML-KEM q=3329 NTT/INTT batch transform over a
/// flat `[i64]` array containing one or more 256-coefficient polynomials.
#[no_mangle]
pub extern "C" fn rt_mlkem_ntt_simd_batch(coefficients: RuntimeValue, inverse: bool) -> RuntimeValue {
    let count = rt_array_len_safe(coefficients);
    if count <= 0 || count % 256 != 0 {
        return rt_array_new(0);
    }
    let mut input = Vec::with_capacity(count as usize);
    for i in 0..count {
        let elem = rt_array_get(coefficients, i);
        let coeff = elem
            .as_heap_i64()
            .or_else(|| elem.as_heap_u64().map(|v| v as i64))
            .unwrap_or_else(|| elem.as_int());
        input.push(coeff);
    }
    let mut output = mlkem_ntt_simd_batch_slice(&input, inverse);
    wipe_i64_slice(&mut input);
    let result = rt_array_new(output.len() as u64);
    let mut ok = true;
    for &coeff in output.iter() {
        if !rt_array_push(result, RuntimeValue::from_int(coeff)) {
            ok = false;
            break;
        }
    }
    wipe_i64_slice(&mut output);
    if ok {
        result
    } else {
        rt_array_new(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_backend_reports_honest_zeroes_and_resets() {
        assert_eq!(rt_mlkem_ntt_simd_reset(), 0);
        assert_eq!(rt_mlkem_ntt_simd_backend(), 0);
        assert_eq!(rt_mlkem_ntt_simd_hits(), 0);
        assert_eq!(rt_mlkem_ntt_simd_observed_rvv_vlen_bits(), 0);
    }

    #[test]
    fn batch_rejects_empty_and_non_multiple_of_256() {
        assert!(mlkem_ntt_simd_batch_slice(&[], false).is_empty());
        assert!(mlkem_ntt_simd_batch_slice(&[1, 2, 3], false).is_empty());
        assert!(mlkem_ntt_simd_batch_slice(&vec![0; 255], true).is_empty());
    }

    #[test]
    fn forward_and_inverse_ntt_round_trip_mod_q() {
        let input: Vec<i64> = (0..256).map(|i| (i * 17 + 5) % MLKEM_Q).collect();
        let fwd = mlkem_ntt_simd_batch_slice(&input, false);
        assert_eq!(fwd.len(), 256);
        let inv = mlkem_ntt_simd_batch_slice(&fwd, true);
        assert_eq!(inv, input);
    }
}
