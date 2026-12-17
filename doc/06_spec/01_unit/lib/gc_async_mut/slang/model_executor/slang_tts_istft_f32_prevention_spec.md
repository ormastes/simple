# Slang TTS ISTFT and f32 Vocoder Decode Prevention Specification

> Prevents regression of the interpreter slowdown and index-store / math-extern failures in slang TTS vocoder f32 decoding and Stockham ISTFT reconstruction.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Slang TTS ISTFT and f32 Vocoder Decode Prevention Specification

Prevents regression of the interpreter slowdown and index-store / math-extern failures in slang TTS vocoder f32 decoding and Stockham ISTFT reconstruction.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/gc_async_mut/slang/model_executor/slang_tts_istft_f32_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Prevents regression of the interpreter slowdown and index-store / math-extern
failures in slang TTS vocoder f32 decoding and Stockham ISTFT reconstruction.

## Scenarios

### Slang TTS ISTFT and f32 decode prevention

#### keeps Stockham ISTFT, pure-Simple math fallback, and backend delegation wired

- Inspect istft.spl for iterative Stockham FFT and pure-Simple math fallback
- Inspect backend.spl and binary_io.spl for O(1)-exp f32_le_bytes_to_f64 delegation


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect istft.spl for iterative Stockham FFT and pure-Simple math fallback")
val istft_src = file_read("src/lib/gc_async_mut/slang/model_executor/runners/istft.spl")
expect(istft_src).to_contain("_inverse_dft_stockham")
expect(istft_src).to_contain("_pure_sin")
expect(istft_src).to_contain("_pure_cos")
expect(istft_src).to_contain("_pure_exp")

step("Inspect backend.spl and binary_io.spl for O(1)-exp f32_le_bytes_to_f64 delegation")
val backend_src = file_read("src/lib/gc_async_mut/slang/model_executor/backend.spl")
val binio_src = file_read("src/lib/common/binary_io.spl")
expect(backend_src).to_contain("f32_le_bytes_to_f64(bytes)")
expect(binio_src).to_contain("fn f32_le_bytes_to_f64(")
```

</details>

#### decodes 2000 little-endian f32 values inside std.spec accurately and quickly

- Build 2000-float little-endian payload covering mixed values
- Decode 2000 floats with f32_le_bytes_to_f64 and verify values and elapsed time
   - Expected: got.len() equals `2000`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build 2000-float little-endian payload covering mixed values")
val sample_bits: [u32] = [0x3F800000u32, 0xC0200000u32, 0x3A83126Fu32, 0x00000001u32]
var bytes: [u8] = []
var i: i64 = 0
while i < 500:
    for b in sample_bits:
        bytes = _append_u32_le(bytes, b)
    i = i + 1

step("Decode 2000 floats with f32_le_bytes_to_f64 and verify values and elapsed time")
val t0 = time_now_monotonic_ms()
val got = f32_le_bytes_to_f64(bytes)
val dt_ms = time_now_monotonic_ms() - t0
expect(got.len()).to_equal(2000)
expect(dt_ms).to_be_less_than(10000)

var k: i64 = 0
while k < 4:
    val want = f32_from_bits(sample_bits[k]) as f64
    val tol = _abs_val(want) * 1e-6 + 1e-45
    expect(_abs_val(got[k] - want)).to_be_less_than(tol)
    expect(_abs_val(got[1996 + k] - want)).to_be_less_than(tol)
    k = k + 1
```

</details>

#### runs 2-frame 1280-wide WavTokenizer ISTFT inside std.spec cleanly and quickly

- Construct 2 frames of 1282-wide spectrogram inputs
- Run embd_to_audio and verify length, finiteness, energy, and bounded latency
   - Expected: err equals ``
   - Expected: audio.len() equals `640`
   - Expected: finite_count equals `640`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct 2 frames of 1282-wide spectrogram inputs")
val p = wavtokenizer_istft_params()
val bins = p.n_fft / 2 + 1
val n_embd = 2 * bins
val n_codes: i64 = 2
var rows: [f64] = []
var idx: i64 = 0
val total = n_codes * n_embd
while idx < total:
    val m = (idx % 97) as f64
    rows.push(0.0003 * m - 0.02)
    idx = idx + 1

step("Run embd_to_audio and verify length, finiteness, energy, and bounded latency")
val t0 = time_now_monotonic_ms()
val res = embd_to_audio(rows, n_codes, n_embd, p)
val dt_ms = time_now_monotonic_ms() - t0
expect(dt_ms).to_be_less_than(30000)
match res:
    Err(err):
        expect(err).to_equal("")
    Ok(audio):
        expect(audio.len()).to_equal(640)
        var finite_count: i64 = 0
        var energy: f64 = 0.0
        for s in audio:
            if s == s:
                finite_count = finite_count + 1
            energy = energy + (s * s)
        expect(finite_count).to_equal(640)
        expect(energy).to_be_greater_than(0.0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
