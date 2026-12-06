# Compression Media Stack Specification

> Tests covering Pure-Simple Compression & Media Stack System Acceptance.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Compression Media Stack Specification

## Scenarios

### Pure-Simple Compression & Media Stack System Acceptance

#### LIC-001 release licensing gate

#### allows approved pure-Simple stable formats in ReleaseChannel.Stable

- Verify all approved pure-Simple stable codecs pass ReleaseChannel.Stable
   - Expected: all_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-013
step("Verify all approved pure-Simple stable codecs pass ReleaseChannel.Stable")
val stable_ids = ["lz4", "lz4_hc", "deflate", "gzip", "zstd", "fastlanes", "bitshuffle", "rans_interleaved", "qoi", "bmp", "pnm", "png", "apng", "jpeg", "jpegls", "pcm_wav", "rf64", "aiff", "flac", "y4m"]
var all_ok = true
var i: i64 = 0
while i < stable_ids.len():
    if check_release_policy(stable_ids[i], ReleaseChannel.Stable).is_err():
        all_ok = false
    i = i + 1
expect(all_ok).to_equal(true)
```

</details>

#### blocks provider-only and experimental formats from ReleaseChannel.Stable

- Verify restricted provider-only and experimental codecs are blocked in ReleaseChannel.Stable
   - Expected: all_blocked is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-013
step("Verify restricted provider-only and experimental codecs are blocked in ReleaseChannel.Stable")
val blocked_ids = ["h264", "hevc", "vvc", "heic", "aac_lc", "eac3", "ac4", "gdeflate", "ndzip", "zfp", "av1", "av2", "vp9", "jxl", "avif", "opus", "iamf"]
var all_blocked = true
var i: i64 = 0
while i < blocked_ids.len():
    if check_release_policy(blocked_ids[i], ReleaseChannel.Stable).is_ok():
        all_blocked = false
    i = i + 1
expect(all_blocked).to_equal(true)
```

</details>

#### GPU-001 cost-model dispatch and safe fallback

#### selects CPU for small host buffers and real-time audio even when GPU is present

- Evaluate dispatch for small host payload, real-time audio, and large device-resident payload
   - Expected: ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-011
step("Evaluate dispatch for small host payload, real-time audio, and large device-resident payload")
val gpu_caps = BackendCapabilities(
    simd_available: true,
    simd_profile_name: "neon",
    cpu_cores: 8,
    gpu_available: true,
    gpu_device_reset: false,
    gpu_subgroup_width: 32,
    native_provider_available: false
)
val params = DispatchCostParams.default_params()
var ok = false
if val Ok(d_small) = select_execution_profile(4096, 4096, false, true, Residency.Host, Residency.Host, gpu_caps, ExecutionProfile.Auto, true, false, params):
    if val Ok(d_audio) = select_execution_profile(4194304, 4194304, true, true, Residency.Host, Residency.Host, gpu_caps, ExecutionProfile.Auto, true, false, params):
        if val Ok(d_large) = select_execution_profile(16777216, 16777216, false, true, Residency.Device(0), Residency.Device(0), gpu_caps, ExecutionProfile.Auto, true, false, params):
            ok = d_small.profile == ExecutionProfile.Simd and
                d_audio.profile == ExecutionProfile.Simd and
                d_large.profile == ExecutionProfile.GpuCompute
expect(ok).to_equal(true)
```

</details>

#### falls back safely when GPU is reset before commit, and refuses fallback after commit

- Verify uncommitted GPU reset falls back to CPU while committed stream errors cleanly
   - Expected: ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-011
step("Verify uncommitted GPU reset falls back to CPU while committed stream errors cleanly")
val reset_caps = BackendCapabilities(
    simd_available: true,
    simd_profile_name: "neon",
    cpu_cores: 4,
    gpu_available: true,
    gpu_device_reset: true,
    gpu_subgroup_width: 32,
    native_provider_available: false
)
val params = DispatchCostParams.default_params()
val uncommitted = select_execution_profile(1048576, 1048576, false, true, Residency.Host, Residency.Host, reset_caps, ExecutionProfile.GpuCompute, true, false, params)
val committed = select_execution_profile(1048576, 1048576, false, true, Residency.Host, Residency.Host, reset_caps, ExecutionProfile.GpuCompute, true, true, params)
var ok = false
if val Ok(fb) = uncommitted:
    ok = fb.fallback_from_gpu and fb.profile == ExecutionProfile.Simd and committed.is_err()
expect(ok).to_equal(true)
```

</details>

#### COMP-001/003 and SIMD-001 unified compression facade

#### round-trips lz4, lz4_hc, deflate, gzip, rans_interleaved, and bitshuffle through canonical and sync facades

- Round-trip approved compression codecs through canonical nogc_async_mut and sync adapter facades
   - Expected: all_ok and blocked_stable and exp_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-001, REQ-MEDIA-002, REQ-MEDIA-003, REQ-MEDIA-004
step("Round-trip approved compression codecs through canonical nogc_async_mut and sync adapter facades")
var data: [u8] = []
var i: i64 = 0
while i < 128:
    data.push(((i % 8) + 65) as u8)
    i = i + 1
val ctx = MediaContext.default_context()
val codecs = ["lz4", "lz4_hc", "deflate", "gzip", "rans_interleaved", "bitshuffle"]
var all_ok = true
var c: i64 = 0
while c < codecs.len():
    val cid = codecs[c]
    if val Ok(enc) = media_compress(cid, data, ctx):
        if val Ok(dec) = sync_media_decompress(cid, enc.bytes, ctx):
            if dec.bytes != data:
                all_ok = false
        else:
            all_ok = false
    else:
        all_ok = false
    c = c + 1
val blocked_stable = media_compress("gdeflate", data, ctx).is_err()
val exp_ctx = MediaContext.experimental_context()
var exp_ok = false
if val Ok(genc) = sync_media_compress("gdeflate", data, exp_ctx):
    if val Ok(gdec) = media_decompress("gdeflate", genc.bytes, exp_ctx):
        exp_ok = gdec.bytes == data
expect(all_ok and blocked_stable and exp_ok).to_equal(true)
```

</details>

#### verifies SIMD-001 differential bit-exactness across scalar, sse2, avx2, and neon tiers

- Run SIMD-001 differential bit-exact verification across all compression kernel tiers
   - Expected: verify_simd_differential(sample) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-012
step("Run SIMD-001 differential bit-exact verification across all compression kernel tiers")
val sample = "Pure-Simple SIMD differential verification payload 0123456789 ABCDEF!".bytes()
expect(verify_simd_differential(sample)).to_equal(true)
```

</details>

#### IMG-001/002, SND-001, VID-002, and PERF-001 end-to-end media pipelines

#### round-trips baseline JPEG, lossless JPEG-LS, and adaptive PNG scanline filtering through unified image APIs

- Encode and decode baseline JPEG, lossless JPEG-LS, and adaptive PNG scanline filters
   - Expected: jpeg_ok and jls_ok and png_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-005, REQ-MEDIA-006
step("Encode and decode baseline JPEG, lossless JPEG-LS, and adaptive PNG scanline filters")
var img: [u32] = []
var y: i64 = 0
while y < 8:
    var x: i64 = 0
    while x < 8:
        val r = (x * 32) & 0xFF
        val g = (y * 32) & 0xFF
        val b = ((x + y) * 16) & 0xFF
        img.push((0xFF000000 | (r << 16) | (g << 8) | b) as u32)
        x = x + 1
    y = y + 1
var jpeg_ok = false
if val Ok(jb) = encode_jpeg_from_argb(img, 8i32, 8i32, 90):
    if val Ok(jd) = decode_image_to_argb_bounded("jpeg", jb, 256):
        jpeg_ok = jd.width == 8i32 and jd.height == 8i32 and jd.pixels.len() == 64
var jls_ok = false
if val Ok(lb) = encode_jpegls_from_argb(img, 8i32, 8i32, false):
    if val Ok(ld) = decode_image_to_argb_bounded("jpegls", lb, 256):
        jls_ok = ld.pixels == img
val row: [u8] = [10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8, 90u8]
val prev: [u8] = [5u8, 15u8, 25u8, 35u8, 45u8, 55u8, 65u8, 75u8, 85u8]
val (ft, flt) = png_choose_best_filter(row, prev, 3)
var png_ok = false
if val Ok(unflt) = png_unfilter_scanline(ft, flt, prev, 3):
    png_ok = unflt == row
expect(jpeg_ok and jls_ok and png_ok).to_equal(true)
```

</details>

#### round-trips FLAC LPC, RF64, packet-preserving Ogg->BMFF remux, and VID-002 PTS frame reorder

- Verify FLAC LPC lossless audio, RF64 PCM, Ogg->BMFF remux, and VID-002 reorder queue
   - Expected: flac_lpc_ok and rf64_ok and remux_ok and reorder_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-007, REQ-MEDIA-008, REQ-MEDIA-009, REQ-MEDIA-010
step("Verify FLAC LPC lossless audio, RF64 PCM, Ogg->BMFF remux, and VID-002 reorder queue")
var pcm: [i32] = []
var i: i64 = 0
while i < 64:
    val v = ((i * 211) % 3000) - 1500
    pcm.push(v as i32)
    pcm.push((v - 17) as i32)
    i = i + 1
var flac_lpc_ok = false
if val Ok(fb) = encode_flac_with_lpc(pcm, 48000, 2, 16, 4):
    if val Ok(fa) = decode_flac_bounded(fb, 1024):
        flac_lpc_ok = fa.samples == pcm
var rf64_ok = false
if val Ok(rb) = encode_rf64_pcm(pcm, 48000, 2, 16):
    if val Ok(ra) = decode_rf64_pcm_bounded(rb, 1024):
        rf64_ok = ra.samples == pcm
val pkt: [u8] = [0xDEu8, 0xADu8, 0xBEu8, 0xEFu8, 0x42u8]
val page = OggPage(header_type: 6u8, granule_pos: 1024, serial_number: 1u32, page_sequence: 0u32, packets: [pkt])
var remux_ok = false
if val Ok(ogg_bytes) = ogg_encode_page(page):
    if val Ok(rmx) = remux_ogg_to_bmff_mdat(ogg_bytes, "isom", 16, 4096):
        if val Ok(boxes) = bmff_walk_boxes_bounded(rmx.bmff_bytes, 16, 4096):
            remux_ok = boxes.len() == 3 and boxes[2].box_type == "mdat" and boxes[2].payload == pkt and rmx.packet_count == 1
val q = FrameReorderQueue.new(ResourceBudget.default_budget())
val _p2 = q.push_frame(FrameReorderSlot(pts: 20, dts: 1, is_keyframe: false, payload: [1u8, 2u8]))
val _p0 = q.push_frame(FrameReorderSlot(pts: 10, dts: 2, is_keyframe: true, payload: [3u8, 4u8]))
var reorder_ok = false
if val Ok(opt0) = q.pop_ready():
    if val Some(f0) = opt0:
        if val Ok(opt1) = q.pop_ready():
            if val Some(f1) = opt1:
                reorder_ok = f0.pts == 10 and f1.pts == 20
expect(flac_lpc_ok and rf64_ok and remux_ok and reorder_ok).to_equal(true)
```

</details>

#### evaluates PERF-001 parity verdicts, Pareto frontier, and SDN report formatting

- Verify PERF-001 parity gate, Pareto frontier selection, and SDN report output
   - Expected: verdict == ParityVerdict.StretchMet and frontier.len() == 1 and sdn contains `simple.media-bench-report/v1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-014
step("Verify PERF-001 parity gate, Pareto frontier selection, and SDN report output")
val base = BenchSample(codec_id: "liblz4", dataset_id: "silesia", profile: ExecutionProfile.Simd, input_bytes: 1000000, compressed_bytes: 476000, encode_us: 1500, decode_us: 300, peak_rss_bytes: 4194304, quality_psnr_db: 0.0, exact_match: true)
val ours = BenchSample(codec_id: "simple_lz4", dataset_id: "silesia", profile: ExecutionProfile.Simd, input_bytes: 1000000, compressed_bytes: 475000, encode_us: 1200, decode_us: 240, peak_rss_bytes: 3145728, quality_psnr_db: 0.0, exact_match: true)
val verdict = evaluate_parity(ours, base, true)
val frontier = compute_pareto_frontier([base, ours])
val sdn = format_bench_report_sdn([base, ours])
expect(verdict == ParityVerdict.StretchMet and frontier.len() == 1 and sdn.contains("simple.media-bench-report/v1")).to_equal(true)
```

</details>

#### exposes thin gc_sync_mut and gc_async_mut adapters over pure-Simple codecs

- Verify thin gc_sync_mut and gc_async_mut family adapters round-trip QOI and FLAC
   - Expected: qoi_ok and flac_ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MEDIA-001
step("Verify thin gc_sync_mut and gc_async_mut family adapters round-trip QOI and FLAC")
val px: [u32] = [0xFFFF0000u32, 0xFF00FF00u32]
var qoi_ok = false
if val Ok(qb) = gc_sync_encode_qoi(px, 2i32, 1i32, 4u8, 0u8):
    if val Ok(qimg) = gc_sync_decode_qoi(qb, 16):
        qoi_ok = qimg.pixels == px
val pcm: [i32] = [100i32, -100i32, 200i32, -200i32]
var flac_ok = false
if val Ok(fb) = gc_async_encode_flac(pcm, 48000, 2, 16):
    if val Ok(fa) = gc_async_decode_flac(fb, 64):
        flac_ok = fa.samples == pcm
expect(qoi_ok and flac_ok).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/03_system/lib/media/compression_media_stack_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Pure-Simple Compression & Media Stack System Acceptance.
- Pure-Simple Compression & Media Stack System Acceptance

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
