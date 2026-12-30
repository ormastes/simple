# Asset Decoding, Rotated Canvas Blit & 48 kHz Audio Playback

> This specification verifies real image pixel decoding (`Image.load`), rotated

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Asset Decoding, Rotated Canvas Blit & 48 kHz Audio Playback

This specification verifies real image pixel decoding (`Image.load`), rotated

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-ASSET-004 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/asset_canvas_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification verifies real image pixel decoding (`Image.load`), rotated
sprite rasterization (`Canvas.draw_transformed` with `Transform2D`), and real 48 kHz PCM
audio playback (`Sound.new` + `play`) for 2D authors and engine maintainers.

## Scope, Assumptions and Preconditions
- **Scope:** `Image.load`, `RenderError`, `Canvas.draw_transformed(..., Transform2D)`, `Sound.new`, `play`, and package root `std.game2d.{vec2, image, sound}`.
- **Preconditions:** Writable temporary `/tmp` directory, `std.common.image.png_encode`, and `std.common.audio.wav_encode`.

## Overview
1. Encode a 2x3 PNG with distinct RGBA corners, decode with `Image.load`, draw
   rotated +90 degrees into `HeadlessBackend`, and verify exact rotated corner pixels.
2. Confirm corrupt image bytes fail with `RenderError` naming the offending file path.
3. Encode a non-silent WAV file, load with `Sound.new`, invoke `play`, and verify
   non-zero 48 kHz samples in the mixer capture buffer.
4. Exercise package-root convenience exports `vec2`, `image`, and `sound`.

## Syntax
```simple
use std.game2d.{Image, Canvas, Transform2D, Angle, Vec2, Sound, play, vec2, image, sound}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/asset_canvas_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Corrupt or non-image files return `Err(RenderError)` with code `GAME-RENDER-004` and the file path.
- Missing or corrupt audio files return `Err(AudioError)` naming the clip path.
- Retained evidence: decoded image pixel assertions, rotated corner RGBA checks, and non-zero 48 kHz PCM sample counts.

## Compatibility and limitations
Uses pure-Simple codecs and software rasterization via `HeadlessBackend` without external GPU or hardware audio dependencies.

## Scenarios

### Asset Decoding, Rotated Canvas Blit and 48 kHz Audio

#### decodes a 2x3 PNG and rasterizes rotated +90 degree corner pixels accurately

- Create temporary 2x3 PNG with distinct corner colors
- Load PNG with Image.load and verify decoded dimensions
   - Expected: img_res.is_ok() is true
   - Expected: img.width equals `2`
   - Expected: img.height equals `3`
- Draw rotated +90 degrees onto HeadlessBackend and sample corner pixels
   - Expected: px_top_right equals `argb_u32_to_packed_rgba(0xFFFF0000u32)`
   - Expected: px_bot_right equals `argb_u32_to_packed_rgba(0xFF00FF00u32)`
   - Expected: px_top_left equals `argb_u32_to_packed_rgba(0xFFFF00FFu32)`
   - Expected: px_bot_left equals `argb_u32_to_packed_rgba(0xFF00FFFFu32)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-004
step("Create temporary 2x3 PNG with distinct corner colors")
val tmp = _make_temp_asset_dir("png_rot")
val png_path = "{tmp}/sprite_2x3.png"
val pixels: [u32] = [
    0xFFFF0000u32, 0xFF00FF00u32,
    0xFF0000FFu32, 0xFFFFFF00u32,
    0xFFFF00FFu32, 0xFF00FFFFu32
]
val png_bytes = encode_argb_to_png(pixels, 2, 3)
file_write_bytes(png_path, png_bytes)

step("Load PNG with Image.load and verify decoded dimensions")
val img_res = Image.load(png_path)
# oracle: PNG decoder returns Ok(Image) with width 2 and height 3
expect(img_res.is_ok()).to_equal(true)
val img = img_res.unwrap()
# oracle: decoded width equals 2
expect(img.width).to_equal(2)
# oracle: decoded height equals 3
expect(img.height).to_equal(3)

step("Draw rotated +90 degrees onto HeadlessBackend and sample corner pixels")
var hb = HeadlessBackend.create(32, 32)
var canvas = hb.gb_begin_frame()
canvas.clear(EngineColor.black())
val tr = Transform2D(
    position: Vec2(x: 10.0, y: 10.0),
    rotation: Angle(radians: 1.5707963267948966),
    scale: Vec2(x: 1.0, y: 1.0)
)
canvas.draw_transformed(img, tr)
hb.gb_execute_commands(canvas.commands)
hb.gb_end_frame()

val px_top_right = hb.fb[10 * 32 + 12]
val px_bot_right = hb.fb[11 * 32 + 12]
val px_top_left = hb.fb[10 * 32 + 10]
val px_bot_left = hb.fb[11 * 32 + 10]
# oracle: rotated (0,0) Red maps to (12, 10)
expect(px_top_right).to_equal(argb_u32_to_packed_rgba(0xFFFF0000u32))
# oracle: rotated (1,0) Green maps to (12, 11)
expect(px_bot_right).to_equal(argb_u32_to_packed_rgba(0xFF00FF00u32))
# oracle: rotated (0,2) Magenta maps to (10, 10)
expect(px_top_left).to_equal(argb_u32_to_packed_rgba(0xFFFF00FFu32))
# oracle: rotated (1,2) Cyan maps to (10, 11)
expect(px_bot_left).to_equal(argb_u32_to_packed_rgba(0xFF00FFFFu32))
val _ = dir_remove_all(tmp)
```

</details>

#### rejects corrupt PNG data with a RenderError naming the file path

- Write corrupt text into a .png path
- Attempt Image.load and inspect returned error
   - Expected: bad_res.is_err() is true
   - Expected: err.code equals `GAME-RENDER-004`
   - Expected: err.msg contains `broken_tile.png`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-004
step("Write corrupt text into a .png path")
val tmp = _make_temp_asset_dir("corrupt_png")
val bad_path = "{tmp}/broken_tile.png"
val _ = file_atomic_write(bad_path, "not valid png bytes")

step("Attempt Image.load and inspect returned error")
val bad_res = Image.load(bad_path)
# oracle: corrupt file produces Err(RenderError)
expect(bad_res.is_err()).to_equal(true)
val err = bad_res.unwrap_err()
# oracle: error code identifies corrupt image format/payload
expect(err.code).to_equal("GAME-RENDER-004")
# oracle: error message includes the corrupt file path
expect(err.msg.contains("broken_tile.png")).to_equal(true)
val _ = dir_remove_all(tmp)
```

</details>

#### decodes WAV audio with Sound.new and captures non-zero 48 kHz PCM samples

- Encode a 1-channel non-silent WAV file at 48 kHz
- Load WAV via Sound.new and play into 48 kHz PCM capture
   - Expected: snd_res.is_ok() is true
   - Expected: play_res.is_ok() is true
   - Expected: play_res.unwrap() > 0 is true
   - Expected: captured.len() equals `240`
   - Expected: peak > 0.2 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-004
step("Encode a 1-channel non-silent WAV file at 48 kHz")
val tmp = _make_temp_asset_dir("wav_play")
val wav_path = "{tmp}/coin_chime.wav"
var samples: [f32] = []
var i: i64 = 0
while i < 240:
    val amp: f32 = if (i % 2) == 0: 0.4 else: -0.4
    samples.push(amp)
    i = i + 1
val wav_bytes = encode_wav_pcm16(samples, 1, 48000)
file_write_bytes(wav_path, wav_bytes)

step("Load WAV via Sound.new and play into 48 kHz PCM capture")
clear_captured_pcm()
val snd_res = Sound.new(wav_path)
# oracle: valid WAV file loads cleanly
expect(snd_res.is_ok()).to_equal(true)
val play_res = play(snd_res.unwrap())
# oracle: playback returns positive voice ID
expect(play_res.is_ok()).to_equal(true)
expect(play_res.unwrap() > 0).to_equal(true)
val captured = captured_pcm_samples()
# oracle: 48 kHz capture buffer has 240 non-zero frames
expect(captured.len()).to_equal(240)
var peak: f64 = 0.0
var j: i64 = 0
while j < captured.len():
    val v = if captured[j] < 0.0: -captured[j] else: captured[j]
    if v > peak:
        peak = v
    j = j + 1
# oracle: decoded PCM peak amplitude is > 0.2
expect(peak > 0.2).to_equal(true)
val _ = dir_remove_all(tmp)
```

</details>

#### exports package-root vec2, image, and sound convenience helpers

- Call std.game2d.{vec2, image, sound} directly
   - Expected: v.x as i64 equals `3`
   - Expected: img.is_null() is false
   - Expected: img.width equals `1`
   - Expected: snd.is_null() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-004
step("Call std.game2d.{vec2, image, sound} directly")
val tmp = _make_temp_asset_dir("root_helpers")
val png_path = "{tmp}/tiny.png"
val png_bytes = encode_argb_to_png([0xFF112233u32], 1, 1)
file_write_bytes(png_path, png_bytes)
val wav_path = "{tmp}/beep.wav"
val wav_bytes = encode_wav_pcm16([0.25f32, -0.25f32, 0.25f32, -0.25f32], 1, 48000)
file_write_bytes(wav_path, wav_bytes)

val v = vec2(3.0f32, 4.0f32)
val img = image(png_path)
val snd = sound(wav_path)
# oracle: vec2 sets x and y
expect(v.x as i64).to_equal(3)
# oracle: image loads non-null 1x1 asset
expect(img.is_null()).to_equal(false)
expect(img.width).to_equal(1)
# oracle: sound loads non-null clip
expect(snd.is_null()).to_equal(false)
val _ = dir_remove_all(tmp)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
