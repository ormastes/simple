//! Engine2D CPU SIMD pixel-row kernels.
//!
//! Genuine SIMD fast paths for the hot 2D raster rows used by the CPU
//! ("software") engine2d backend: solid-color span fill and pixel-span copy.
//! These back the `rt_simd_fill_row_u32` / `rt_simd_copy_row_u32` interpreter
//! externs declared in `src/lib/nogc_sync_mut/gpu/engine2d/simd_kernels.spl`.
//!
//! Architecture-specific intrinsics:
//! - AArch64 NEON: `vdupq_n_u32` + `vst1q_u32` (fill), `vld1q_u32` +
//!   `vst1q_u32` (copy).
//! - x86_64 SSE2: `_mm_set1_epi32` + `_mm_storeu_si128` (fill),
//!   `_mm_loadu_si128` + `_mm_storeu_si128` (copy).
//! - Scalar fallback: per-pixel store, bit-identical to the SIMD path
//!   (fill writes the same constant, copy moves the same bytes).
//!
//! Output is byte-for-byte identical to the scalar reference, so the SIMD and
//! scalar paths can be cross-checked for parity.
//!
//! Interpreter note: under the tree-walking interpreter a `[u32]` array is a
//! boxed `Vec<Value>`, so callers gather inputs into a packed `&[u32]` and
//! scatter the returned `Vec<u32>` back. The NEON/SSE2 instructions genuinely
//! execute over the packed buffer (provable by disassembly); the boxed-array
//! gather/scatter is an interpreter artifact that disappears under AOT
//! compilation where the framebuffer is already a packed buffer.

use core::sync::atomic::{AtomicU64, Ordering};

use super::{collections, RuntimeValue};

/// Count of span kernels that took a real SIMD (NEON/SSE2) chunked path.
/// Lets the evidence layer prove the SIMD path actually ran instead of the
/// scalar fallback (guards against a scalar false-green on a NEON host).
static SIMD_ROW_HITS: AtomicU64 = AtomicU64::new(0);

#[inline]
fn record_simd_row_hit() {
    SIMD_ROW_HITS.fetch_add(1, Ordering::Relaxed);
}

/// Read the accumulated SIMD-row hit count.
#[inline]
pub fn engine2d_simd_row_hits() -> u64 {
    SIMD_ROW_HITS.load(Ordering::Relaxed)
}

/// Reset the SIMD-row hit count (call at frame/measurement boundary).
#[inline]
pub fn engine2d_simd_row_reset() {
    SIMD_ROW_HITS.store(0, Ordering::Relaxed);
}

#[no_mangle]
pub extern "C" fn rt_simd_engine2d_neon_hits() -> i64 {
    engine2d_simd_row_hits() as i64
}

#[no_mangle]
pub extern "C" fn rt_simd_engine2d_neon_reset() -> i64 {
    engine2d_simd_row_reset();
    0
}

fn pixel_array(values: &[u32]) -> RuntimeValue {
    let array = collections::rt_array_new_with_cap(values.len() as i64);
    for &value in values {
        if !collections::rt_typed_words_u32_push(array, i64::from(value)) {
            return RuntimeValue::NIL;
        }
    }
    array
}

fn pixel_vec(array: RuntimeValue) -> Vec<u32> {
    let len = collections::rt_array_len_safe(array).max(0) as usize;
    (0..len)
        .map(|index| collections::rt_typed_words_u32_at(array, index as i64) as u32)
        .collect()
}

/// Rust-hosted ABI for native `[u32]` row construction.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_engine2d_simd_fill_row_u32(count: i64, color: i64) -> RuntimeValue {
    pixel_array(&fill_row_u32(count.max(0) as usize, color as u32))
}

/// Hosted ABI alias for `rt_engine2d_simd_fill_row_u32`.
#[no_mangle]
pub extern "C" fn rt_simd_fill_row_u32(count: i64, color: i64) -> RuntimeValue {
    rt_engine2d_simd_fill_row_u32(count, color)
}

/// Rust-hosted ABI for rectangular pixel-buffer construction.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_fill_rows_u32(
    width: i64,
    height: i64,
    color: i64,
    _worker_limit: i64,
) -> RuntimeValue {
    let Some(count) = width.max(0).checked_mul(height.max(0)) else {
        return RuntimeValue::NIL;
    };
    rt_engine2d_simd_fill_row_u32(count, color)
}

/// Rust-hosted ABI for native `[u32]` row copies.
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_engine2d_simd_copy_row_u32(src: RuntimeValue) -> RuntimeValue {
    pixel_array(&copy_row_u32(&pixel_vec(src)))
}

/// Hosted ABI alias for `rt_engine2d_simd_copy_row_u32`.
#[no_mangle]
pub extern "C" fn rt_simd_copy_row_u32(src: RuntimeValue) -> RuntimeValue {
    rt_engine2d_simd_copy_row_u32(src)
}

/// Rust-hosted ABI for an in-place-style `[u32]` span fill.
///
/// Runtime arrays are persistent values in the hosted ABI, so this returns a
/// fresh array containing the updated destination, matching the Simple
/// function's `dst = rt_engine2d_simd_fill_span_u32(dst, ...)` contract.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_fill_span_u32(
    dst: RuntimeValue,
    offset: i64,
    count: i64,
    color: i64,
) -> RuntimeValue {
    let mut values = pixel_vec(dst);
    let start = offset.max(0) as usize;
    if start >= values.len() || count <= 0 {
        return pixel_array(&values);
    }
    let end = start.saturating_add(count as usize).min(values.len());
    fill_row_into(&mut values[start..end], color as u32);
    pixel_array(&values)
}

/// Rust-hosted ABI for an in-place-style `[u32]` span copy.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_copy_span_u32(
    dst: RuntimeValue,
    dst_offset: i64,
    src: RuntimeValue,
    src_offset: i64,
    count: i64,
) -> RuntimeValue {
    let mut dst_values = pixel_vec(dst);
    let src_values = pixel_vec(src);
    let dst_start = dst_offset.max(0) as usize;
    let src_start = src_offset.max(0) as usize;
    if dst_start >= dst_values.len() || src_start >= src_values.len() || count <= 0 {
        return pixel_array(&dst_values);
    }
    let available = count as usize;
    let copied = available
        .min(dst_values.len() - dst_start)
        .min(src_values.len() - src_start);
    copy_row_into(
        &src_values[src_start..src_start + copied],
        &mut dst_values[dst_start..dst_start + copied],
    );
    pixel_array(&dst_values)
}

/// Chrome 159 (Skia) source-over of one straight-alpha 0xAARRGGBB pixel.
/// Opaque destination (fitted exactly against Chrome screenshots):
/// solid fill `round(s*a/255) + ((d*(256-a)) >> 8)` (SkPMSrcOver), image /
/// shader `round(s*a/255) + div255r(d*(255-a))`. Translucent destination
/// (an opacity-group layer): Skia's premultiplied 8-bit value stored
/// straight; transparent destination returns src. Twin of
/// `engine2d_blend_u32` in `src/runtime/runtime_simd_dispatch.c` and
/// `interpreter_extern/simd.rs`, and of `blend` / `blend_solid` in color.spl.
#[inline]
fn blend_pixel(src: u32, dst: u32, solid: bool) -> u32 {
    let sa = src >> 24;
    if sa == 255 {
        return src;
    }
    if sa == 0 {
        return dst;
    }
    let da = dst >> 24;
    let inv = 255 - sa;
    if da == 0 {
        return src;
    }
    if da != 255 {
        // Skia's premultiplied 8-bit layer value, stored straight; it
        // round-trips exactly, so a group composite sees Chrome's value.
        let dw = (da * inv + 127) / 255;
        let oa = sa + dw;
        let channel = |shift: u32| {
            let p = (((src >> shift) & 0xff_u32) * sa + 127) / 255
                + (((((dst >> shift) & 0xff_u32) * da + 127) / 255) * inv + 127) / 255;
            ((p * 255 + oa / 2) / oa).min(255)
        };
        return (oa << 24) | (channel(16) << 16) | (channel(8) << 8) | channel(0);
    }
    let channel = |shift: u32| {
        let sc = (src >> shift) & 0xff_u32;
        let dc = (dst >> shift) & 0xff_u32;
        let dterm = if solid {
            (dc * (inv + 1)) >> 8
        } else {
            let v = dc * inv + 128;
            (v + (v >> 8)) >> 8
        };
        (sc * sa + 127) / 255 + dterm
    };
    0xff00_0000 | (channel(16) << 16) | (channel(8) << 8) | channel(0)
}

/// Rust-hosted ABI for source-over native `[u32]` row blending.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_blend_row_u32(dst: RuntimeValue, src: RuntimeValue) -> RuntimeValue {
    let dst = pixel_vec(dst);
    let src = pixel_vec(src);
    let values: Vec<u32> = dst
        .iter()
        .zip(src.iter())
        .map(|(&dst, &src)| blend_pixel(src, dst, false))
        .collect();
    pixel_array(&values)
}

/// Rust-hosted ABI for an in-place-style source-over `[u32]` span blend.
///
/// Span-bounded like `fill_span_u32`/`copy_span_u32`, not whole-array like
/// `blend_row_u32`. Semantics are pinned to the already-proven-bit-exact
/// interpreter bridge (`rt_engine2d_simd_blend_span_u32` in
/// `interpreter_extern/simd.rs`), which itself matches the C kernel in
/// `src/runtime/runtime_simd_dispatch.c` (`engine2d_blend_pixel`,
/// Chrome image-rule src-over): a negative offset is
/// **rejected** (destination returned unchanged), not clamped to 0 — unlike
/// `fill_span_u32`/`copy_span_u32`'s `.max(0)` convention.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_blend_span_u32(
    dst: RuntimeValue,
    dst_offset: i64,
    src: RuntimeValue,
    src_offset: i64,
    count: i64,
) -> RuntimeValue {
    let mut dst_values = pixel_vec(dst);
    let src_values = pixel_vec(src);
    if dst_offset < 0 || src_offset < 0 || count <= 0 {
        return pixel_array(&dst_values);
    }
    let dst_start = dst_offset as usize;
    let src_start = src_offset as usize;
    if dst_start >= dst_values.len() || src_start >= src_values.len() {
        return pixel_array(&dst_values);
    }
    let available = count as usize;
    let blended = available
        .min(dst_values.len() - dst_start)
        .min(src_values.len() - src_start);
    for i in 0..blended {
        let s = src_values[src_start + i];
        let d = dst_values[dst_start + i];
        dst_values[dst_start + i] = blend_pixel(s, d, false);
    }
    pixel_array(&dst_values)
}

/// Rust-hosted ABI for an in-place-style constant-color `[u32]` span blend.
///
/// Blends a single constant colour over `dst[offset..offset+count)` in
/// place, Chrome solid-fill-rule src-over — no source array. Semantics pinned to the
/// proven-bit-exact interpreter bridge
/// (`rt_engine2d_simd_blend_const_span_u32` in
/// `interpreter_extern/simd.rs`), including its `sa == 0` short circuit (a
/// fully-transparent constant leaves the destination untouched) and its
/// **reject** (not clamp) of a negative offset.
#[no_mangle]
pub extern "C" fn rt_engine2d_simd_blend_const_span_u32(
    dst: RuntimeValue,
    offset: i64,
    count: i64,
    const_color: i64,
) -> RuntimeValue {
    let mut dst_values = pixel_vec(dst);
    let color = const_color as u32;
    if offset < 0 || count <= 0 || (color >> 24) == 0 {
        return pixel_array(&dst_values);
    }
    let start = offset as usize;
    if start >= dst_values.len() {
        return pixel_array(&dst_values);
    }
    let end = start.saturating_add(count as usize).min(dst_values.len());
    for d in &mut dst_values[start..end] {
        *d = blend_pixel(color, *d, true);
    }
    pixel_array(&dst_values)
}

// ---------------------------------------------------------------------------
// fill_row — write a solid color across `count` contiguous pixels.
// ---------------------------------------------------------------------------

/// Build a freshly-filled row of `count` pixels all equal to `color`.
#[inline]
pub fn fill_row_u32(count: usize, color: u32) -> Vec<u32> {
    let mut out = vec![0_u32; count];
    fill_row_into(&mut out, color);
    out
}

#[inline]
fn fill_row_into(out: &mut [u32], color: u32) {
    if out.len() >= 4 {
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("neon") {
                unsafe {
                    fill_row_neon(out, color);
                }
                return;
            }
        }
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("sse2") {
                unsafe {
                    fill_row_sse2(out, color);
                }
                return;
            }
        }
    }
    fill_row_scalar(out, color);
}

#[inline]
fn fill_row_scalar(out: &mut [u32], color: u32) {
    for p in out.iter_mut() {
        *p = color;
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn fill_row_neon(out: &mut [u32], color: u32) {
    use core::arch::aarch64::*;
    record_simd_row_hit();
    let v = vdupq_n_u32(color);
    let mut idx = 0;
    while idx + 4 <= out.len() {
        unsafe { vst1q_u32(out.as_mut_ptr().add(idx), v) };
        idx += 4;
    }
    fill_row_scalar(&mut out[idx..], color);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn fill_row_sse2(out: &mut [u32], color: u32) {
    use core::arch::x86_64::*;
    record_simd_row_hit();
    let v = _mm_set1_epi32(color as i32);
    let mut idx = 0;
    while idx + 4 <= out.len() {
        unsafe { _mm_storeu_si128(out.as_mut_ptr().add(idx) as *mut __m128i, v) };
        idx += 4;
    }
    fill_row_scalar(&mut out[idx..], color);
}

// ---------------------------------------------------------------------------
// copy_row — copy a span of pixels (blit / scroll memmove building block).
// ---------------------------------------------------------------------------

/// Build a copy of `src` (pixel-span blit).
#[inline]
pub fn copy_row_u32(src: &[u32]) -> Vec<u32> {
    let mut out = vec![0_u32; src.len()];
    copy_row_into(src, &mut out);
    out
}

#[inline]
fn copy_row_into(src: &[u32], out: &mut [u32]) {
    debug_assert_eq!(src.len(), out.len());
    if out.len() >= 4 {
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("neon") {
                unsafe {
                    copy_row_neon(src, out);
                }
                return;
            }
        }
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("sse2") {
                unsafe {
                    copy_row_sse2(src, out);
                }
                return;
            }
        }
    }
    out.copy_from_slice(src);
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn copy_row_neon(src: &[u32], out: &mut [u32]) {
    use core::arch::aarch64::*;
    record_simd_row_hit();
    let mut idx = 0;
    while idx + 4 <= out.len() {
        let v = unsafe { vld1q_u32(src.as_ptr().add(idx)) };
        unsafe { vst1q_u32(out.as_mut_ptr().add(idx), v) };
        idx += 4;
    }
    out[idx..].copy_from_slice(&src[idx..]);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn copy_row_sse2(src: &[u32], out: &mut [u32]) {
    use core::arch::x86_64::*;
    record_simd_row_hit();
    let mut idx = 0;
    while idx + 4 <= out.len() {
        let v = unsafe { _mm_loadu_si128(src.as_ptr().add(idx) as *const __m128i) };
        unsafe { _mm_storeu_si128(out.as_mut_ptr().add(idx) as *mut __m128i, v) };
        idx += 4;
    }
    out[idx..].copy_from_slice(&src[idx..]);
}

// ---------------------------------------------------------------------------
// Separable box blur of one rect: Rust runtime lane of
// rt_engine2d_box_blur_rect_u32 (src/runtime/runtime_simd_dispatch.c) and of
// oracle_box_blur_rect (src/lib/common/gpu/engine2d/scalar_oracle.spl). The
// window is clipped to the source, the divisor is the number of samples
// inside it, and every channel (alpha included) is a truncating integer mean;
// the vertical pass averages the truncated horizontal pixels.
// ---------------------------------------------------------------------------

const BOX_BLUR_MAX_RADIUS: i64 = 4;

fn box_blur_mean(sum: [u32; 4], n: u32) -> u32 {
    if n == 0 {
        return 0;
    }
    ((sum[3] / n) << 24) | ((sum[2] / n) << 16) | ((sum[1] / n) << 8) | (sum[0] / n)
}

fn box_blur_add(sum: &mut [u32; 4], p: u32) {
    for (ch, s) in sum.iter_mut().enumerate() {
        *s += (p >> (ch * 8)) & 255;
    }
}

/// The caller has checked that the rect is non-empty and inside the source
/// and that `r` is in 1..=BOX_BLUR_MAX_RADIUS.
fn box_blur_rect(src: &[u32], src_w: i64, src_h: i64, x: i64, y: i64, w: i64, h: i64, r: i64) -> Vec<u32> {
    let rows = h + 2 * r;
    let mut horizontal = vec![0u32; (w * rows) as usize];
    for j in 0..rows {
        let fy = y - r + j;
        if fy < 0 || fy >= src_h {
            continue;
        }
        for px in 0..w {
            let mut sum = [0u32; 4];
            let mut n = 0u32;
            for fx in (x + px - r).max(0)..=(x + px + r).min(src_w - 1) {
                box_blur_add(&mut sum, src[(fy * src_w + fx) as usize]);
                n += 1;
            }
            horizontal[(j * w + px) as usize] = box_blur_mean(sum, n);
        }
    }
    let mut out = Vec::with_capacity((w * h) as usize);
    for py in 0..h {
        for px in 0..w {
            let mut sum = [0u32; 4];
            let mut n = 0u32;
            for j in py..py + 2 * r + 1 {
                let fy = y - r + j;
                if fy >= 0 && fy < src_h {
                    box_blur_add(&mut sum, horizontal[(j * w + px) as usize]);
                    n += 1;
                }
            }
            out.push(box_blur_mean(sum, n));
        }
    }
    out
}

/// Rust-hosted ABI for the box blur of one rect. `rect_xy` is `x << 32 | y`,
/// `rect_wh` is `w << 32 | h`. Returns the w * h blurred pixels, or nil when
/// the rect is empty, not inside the source, or the radius is outside 1..=4.
#[no_mangle]
pub extern "C" fn rt_engine2d_box_blur_rect_u32(
    src: RuntimeValue,
    src_w: i64,
    rect_xy: i64,
    rect_wh: i64,
    radius: i64,
) -> RuntimeValue {
    if src_w <= 0 || rect_xy < 0 || rect_wh < 0 || !(1..=BOX_BLUR_MAX_RADIUS).contains(&radius) {
        return RuntimeValue::NIL;
    }
    let pixels = pixel_vec(src);
    let len = pixels.len() as i64;
    let src_h = len / src_w;
    let (x, y) = (rect_xy >> 32, rect_xy & 0xFFFF_FFFF);
    let (w, h) = (rect_wh >> 32, rect_wh & 0xFFFF_FFFF);
    if src_h <= 0 || src_h * src_w != len || w <= 0 || h <= 0 || x + w > src_w || y + h > src_h {
        return RuntimeValue::NIL;
    }
    pixel_array(&box_blur_rect(&pixels, src_w, src_h, x, y, w, h, radius))
}

// ---------------------------------------------------------------------------
// Image scale rows and the gradient ramp: Rust runtime lanes of the C kernels
// rt_engine2d_scale_nearest_row_u32, rt_engine2d_scale_bilinear_row_u32 and
// rt_engine2d_gradient_ramp_span_u32 (src/runtime/runtime_simd_dispatch.c),
// by the rules of oracle_scale_nearest_row, oracle_scale_bilinear_row and
// oracle_gradient_ramp_span (scalar_oracle.spl). Integer only; `/` truncates.
// ---------------------------------------------------------------------------

const ENGINE2D_ROW_MAX_DIM: i64 = 1 << 20;

fn scale_source_rows(src: &[u32], src_w: i64, dst_w: i64) -> Option<i64> {
    if src_w <= 0 || src_w > ENGINE2D_ROW_MAX_DIM || dst_w <= 0 || dst_w > ENGINE2D_ROW_MAX_DIM {
        return None;
    }
    let len = src.len() as i64;
    let src_h = len / src_w;
    (src_h > 0 && src_h * src_w == len).then_some(src_h)
}

pub fn scale_nearest_row(src: &[u32], src_w: i64, sy: i64, dst_w: i64) -> Option<Vec<u32>> {
    let src_h = scale_source_rows(src, src_w, dst_w)?;
    if sy < 0 || sy >= src_h {
        return None;
    }
    let base = sy * src_w;
    Some((0..dst_w).map(|dx| src[(base + dx * src_w / dst_w) as usize]).collect())
}

pub fn scale_bilinear_row(src: &[u32], src_w: i64, y0: i64, y1: i64, wy: i64, dst_w: i64) -> Option<Vec<u32>> {
    let src_h = scale_source_rows(src, src_w, dst_w)?;
    if y0 < 0 || y1 < 0 || y0 >= src_h || y1 >= src_h || !(0..=255).contains(&wy) {
        return None;
    }
    let den = (dst_w - 1).max(1);
    let wy = wy as u32;
    Some(
        (0..dst_w)
            .map(|dx| {
                let fx = dx * (src_w - 1) * 256 / den;
                let x0 = fx >> 8;
                let x1 = (x0 + 1).min(src_w - 1);
                let wx = (fx & 255) as u32;
                let at = |y: i64, x: i64| src[(y * src_w + x) as usize];
                let (p00, p01, p10, p11) = (at(y0, x0), at(y0, x1), at(y1, x0), at(y1, x1));
                (0..4).fold(0u32, |acc, ch| {
                    let c = |p: u32| (p >> (ch * 8)) & 255;
                    let top = c(p00) * (256 - wx) + c(p01) * wx;
                    let bot = c(p10) * (256 - wx) + c(p11) * wx;
                    acc | (((top * (256 - wy) + bot * wy + 32768) >> 16) << (ch * 8))
                })
            })
            .collect(),
    )
}

pub fn gradient_ramp_span(left: u32, right: u32, count: i64) -> Option<Vec<u32>> {
    if count <= 0 || count > ENGINE2D_ROW_MAX_DIM {
        return None;
    }
    let div = (count - 1).max(1);
    Some(
        (0..count)
            .map(|col| {
                (0..4).fold(0u32, |acc, ch| {
                    let l = ((left >> (ch * 8)) & 255) as i64;
                    let r = ((right >> (ch * 8)) & 255) as i64;
                    acc | (((l + (r - l) * col / div) as u32) << (ch * 8))
                })
            })
            .collect(),
    )
}

/// Rust-hosted ABI: destination row of a nearest-neighbour scale from source
/// row `sy`, or nil when the geometry is out of range.
#[no_mangle]
pub extern "C" fn rt_engine2d_scale_nearest_row_u32(src: RuntimeValue, src_w: i64, sy: i64, dst_w: i64) -> RuntimeValue {
    match scale_nearest_row(&pixel_vec(src), src_w, sy, dst_w) {
        Some(row) => pixel_array(&row),
        None => RuntimeValue::NIL,
    }
}

/// Rust-hosted ABI: destination row of a bilinear scale between rows y0 and
/// y1 (`rows_y01 = y0 << 32 | y1`) at weight `wy`, or nil when out of range.
#[no_mangle]
pub extern "C" fn rt_engine2d_scale_bilinear_row_u32(
    src: RuntimeValue,
    src_w: i64,
    rows_y01: i64,
    wy: i64,
    dst_w: i64,
) -> RuntimeValue {
    if rows_y01 < 0 {
        return RuntimeValue::NIL;
    }
    match scale_bilinear_row(&pixel_vec(src), src_w, rows_y01 >> 32, rows_y01 & 0xFFFF_FFFF, wy, dst_w) {
        Some(row) => pixel_array(&row),
        None => RuntimeValue::NIL,
    }
}

/// Rust-hosted ABI: `count` pixels of the horizontal ramp, or nil when count
/// is out of range.
#[no_mangle]
pub extern "C" fn rt_engine2d_gradient_ramp_span_u32(left: i64, right: i64, count: i64) -> RuntimeValue {
    match gradient_ramp_span(left as u32, right as u32, count) {
        Some(row) => pixel_array(&row),
        None => RuntimeValue::NIL,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scale_rows_and_ramp_follow_the_oracle_rules() {
        // 4x2 source scaled to 8: nearest repeats each column twice.
        let src = [1u32, 2, 3, 4, 5, 6, 7, 8];
        assert_eq!(scale_nearest_row(&src, 4, 1, 8).unwrap(), vec![5, 5, 6, 6, 7, 7, 8, 8]);
        assert!(scale_nearest_row(&src, 3, 0, 8).is_none());
        // Bilinear at wy = 0 and an endpoint column reads the corner pixel.
        let px = [0xFF00_0000u32, 0xFFFF_FFFF, 0x0000_0000, 0x8080_8080];
        let row = scale_bilinear_row(&px, 2, 0, 1, 0, 3).unwrap();
        assert_eq!(row[0], 0xFF00_0000);
        assert_eq!(row[2], 0xFFFF_FFFF);
        assert_eq!(row[1], 0xFF80_8080);
        // A falling channel truncates toward zero: 10 + (0 - 10) * 1 / 3 = 7.
        let ramp = gradient_ramp_span(0x0000_000A, 0, 4).unwrap();
        assert_eq!(ramp, vec![10, 7, 4, 0]);
    }

    #[test]
    fn box_blur_clips_the_window_and_truncates() {
        // 3x1 source, rect = middle pixel, radius 1: mean of all three.
        let src = [0xFF00_0000u32, 0xFF03_0609, 0xFF00_0000];
        let out = box_blur_rect(&src, 3, 1, 1, 0, 1, 1, 1);
        assert_eq!(out, vec![0xFF01_0203]);
        // Edge pixel: window clipped to 2 samples, then vertical n == 1.
        let edge = box_blur_rect(&src, 3, 1, 0, 0, 1, 1, 1);
        assert_eq!(edge, vec![0xFF01_0304]);
    }

    #[test]
    fn fill_matches_scalar() {
        for count in [0_usize, 1, 3, 4, 7, 16, 33, 257] {
            let simd = fill_row_u32(count, 0xFF8040C0);
            let mut scalar = vec![0_u32; count];
            fill_row_scalar(&mut scalar, 0xFF8040C0);
            assert_eq!(simd, scalar, "fill count={count}");
        }
    }

    #[test]
    fn copy_matches_scalar() {
        for count in [0_usize, 1, 3, 4, 7, 16, 33, 257] {
            let src: Vec<u32> = (0..count as u32).map(|i| i.wrapping_mul(2654435761)).collect();
            let simd = copy_row_u32(&src);
            assert_eq!(simd, src, "copy count={count}");
        }
    }

    #[test]
    fn hosted_row_abi_preserves_pixels_and_blends_source_over() {
        let filled = rt_engine2d_simd_fill_row_u32(3, 0x8010_2030);
        assert_eq!(pixel_vec(filled), vec![0x8010_2030; 3]);

        let copied = rt_engine2d_simd_copy_row_u32(filled);
        assert_eq!(pixel_vec(copied), vec![0x8010_2030; 3]);

        let dst = pixel_array(&[0xff10_2030, 0xff01_0203]);
        let src = pixel_array(&[0x0000_0000, 0xffff_0000]);
        let blended = rt_engine2d_simd_blend_row_u32(dst, src);
        assert_eq!(pixel_vec(blended), vec![0xff10_2030, 0xffff_0000]);
    }

    #[test]
    fn hosted_span_abis_clamp_and_preserve_untouched_pixels() {
        let dst = pixel_array(&[1, 2, 3, 4, 5]);
        let filled = rt_engine2d_simd_fill_span_u32(dst, 1, 2, 9);
        assert_eq!(pixel_vec(filled), vec![1, 9, 9, 4, 5]);

        let src = pixel_array(&[7, 8, 6]);
        let copied = rt_engine2d_simd_copy_span_u32(filled, 3, src, 1, 9);
        assert_eq!(pixel_vec(copied), vec![1, 9, 9, 8, 6]);
    }

    #[test]
    fn hosted_blend_matches_straight_alpha_boundaries() {
        let cases = [
            (0x80ff_ffff, 0x0000_0000, 0x80ff_ffff),
            (0x80ff_0000, 0x8000_00ff, 0xc0aa_0055),
            // Chrome 159 solid-fill cells (translucent_blend_chrome159_spec).
            (0x6600_0000, 0xff80_8080, 0xff4d_4d4d),
            (0x0000_0000, 0x0011_2233, 0x0011_2233),
            (0xffff_ffff, 0x7fff_ffff, 0xffff_ffff),
        ];
        for (src, dst, expected) in cases {
            assert_eq!(blend_pixel(src, dst, true), expected, "src={src:#010x} dst={dst:#010x}");
        }
    }

    #[test]
    fn hosted_blend_row_preserves_length_and_packed_pixels() {
        for count in [0_usize, 1, 2, 3, 4] {
            let dst_values = vec![0x0000_0000; count];
            let src_values = vec![0x80ff_ffff; count];
            let blended = rt_engine2d_simd_blend_row_u32(pixel_array(&dst_values), pixel_array(&src_values));
            assert_eq!(pixel_vec(blended), src_values, "count={count}");
        }
    }

    #[test]
    fn hosted_blend_span_clamps_and_preserves_untouched_pixels() {
        let dst = pixel_array(&[0x0000_0000, 0x0000_0000, 0x0000_0000, 0xffAA_BBCC]);
        let src = pixel_array(&[0x80ff_ffff, 0x80ff_ffff]);
        let blended = rt_engine2d_simd_blend_span_u32(dst, 1, src, 0, 9);
        let out = pixel_vec(blended);
        assert_eq!(out[0], 0x0000_0000, "untouched before offset");
        assert_eq!(out[1], blend_pixel(0x80ff_ffff, 0x0000_0000, false));
        assert_eq!(out[2], blend_pixel(0x80ff_ffff, 0x0000_0000, false));
        assert_eq!(out[3], 0xffAA_BBCC, "untouched past clamped span");
    }

    #[test]
    fn hosted_blend_const_span_matches_blend_pixel_and_skips_zero_alpha() {
        let dst = pixel_array(&[0x0011_2233, 0x0011_2233, 0x0011_2233]);
        let blended = rt_engine2d_simd_blend_const_span_u32(dst, 1, 1, 0x80ff_ffff_u32 as i64);
        let out = pixel_vec(blended);
        assert_eq!(out[0], 0x0011_2233);
        assert_eq!(out[1], blend_pixel(0x80ff_ffff, 0x0011_2233, true));
        assert_eq!(out[2], 0x0011_2233);

        let unchanged = pixel_array(&[0x0011_2233]);
        let still = rt_engine2d_simd_blend_const_span_u32(unchanged, 0, 1, 0x0000_0000);
        assert_eq!(pixel_vec(still), vec![0x0011_2233], "sa==0 is a no-op");
    }

    /// Negative offsets are REJECTED (dst returned unchanged), not clamped
    /// to 0 — pinned to the interpreter bridge's `>= 0` guard in
    /// `interpreter_extern/simd.rs::rt_engine2d_simd_blend_span_u32` /
    /// `_blend_const_span_u32`, which diverges from `fill_span_u32`'s
    /// `.max(0)` clamp convention.
    #[test]
    fn hosted_blend_span_rejects_negative_offsets_instead_of_clamping() {
        let dst = pixel_array(&[0x0011_2233, 0x0011_2233]);
        let src = pixel_array(&[0x80ff_ffff, 0x80ff_ffff]);
        let unchanged = rt_engine2d_simd_blend_span_u32(dst, -1, src, 0, 2);
        assert_eq!(pixel_vec(unchanged), vec![0x0011_2233, 0x0011_2233]);

        let dst2 = pixel_array(&[0x0011_2233, 0x0011_2233]);
        let src2 = pixel_array(&[0x80ff_ffff, 0x80ff_ffff]);
        let unchanged2 = rt_engine2d_simd_blend_span_u32(dst2, 0, src2, -1, 2);
        assert_eq!(pixel_vec(unchanged2), vec![0x0011_2233, 0x0011_2233]);

        let dst3 = pixel_array(&[0x0011_2233, 0x0011_2233]);
        let unchanged3 = rt_engine2d_simd_blend_const_span_u32(dst3, -1, 2, 0x80ff_ffff_u32 as i64);
        assert_eq!(pixel_vec(unchanged3), vec![0x0011_2233, 0x0011_2233]);
    }

    #[test]
    fn native_hit_counter_abi_uses_shared_state() {
        assert_eq!(rt_simd_engine2d_neon_reset(), 0);
        assert_eq!(rt_simd_engine2d_neon_hits(), 0);
        record_simd_row_hit();
        assert_eq!(rt_simd_engine2d_neon_hits(), 1);
    }

    #[test]
    fn simd_row_u32_aliases_match_engine2d_row_kernels() {
        let filled = rt_simd_fill_row_u32(7, 0x8010_2030);
        let expected = rt_engine2d_simd_fill_row_u32(7, 0x8010_2030);
        let copied = rt_simd_copy_row_u32(filled);
        assert_eq!(pixel_vec(filled), pixel_vec(expected));
        assert_eq!(pixel_vec(copied), pixel_vec(expected));
        assert!(pixel_vec(rt_simd_fill_row_u32(-3, 0xff)).is_empty());
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn neon_path_is_taken_on_aarch64() {
        engine2d_simd_row_reset();
        let _ = fill_row_u32(256, 0x11223344);
        let _ = copy_row_u32(&vec![7_u32; 256]);
        assert!(
            engine2d_simd_row_hits() >= 2,
            "NEON path not taken on aarch64 (hits={})",
            engine2d_simd_row_hits()
        );
    }
}
