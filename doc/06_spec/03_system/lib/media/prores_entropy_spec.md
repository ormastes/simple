# Prores Entropy Specification

> Tests covering ProRes slice entropy.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 15 | 15 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Prores Entropy Specification

## Scenarios

### ProRes slice entropy

#### consumes a Rice prefix and suffix at a non-byte boundary

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val symbol = prores_decode_symbol([0x18u8], 2, 5, 0x21u8).unwrap()
expect(symbol.value).to_equal(3)
expect(symbol.next_bit).to_equal(5)
```

</details>

#### takes the exponential branch after the Rice switch

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val symbol = prores_decode_symbol([0x28u8], 0, 5, 0x25u8).unwrap()
expect(symbol.value).to_equal(4)
expect(symbol.next_bit).to_equal(4)
```

</details>

#### refuses to read a suffix from the following slice

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(prores_decode_symbol([0x28u8], 0, 3, 0x25u8).is_err()).to_equal(true)
```

</details>

#### reads the first luma DC of an independently encoded ProRes 422 slice

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# FFmpeg prores_ks standard, 128x96, Y=384 U=V=512, slice QScale=4.
val dc = prores_first_dc([0x08u8, 0x7eu8, 0x3fu8, 0xffu8, 0xffu8, 0xffu8], 0, 48).unwrap()
expect(dc.value).to_equal(-256)
expect(dc.next_bit).to_equal(14)
```

</details>

#### recovers all 32 luma DC coefficients from the independent constant plane

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plane = prores_decode_dc_plane([0x08u8, 0x7eu8, 0x3fu8, 0xffu8, 0xffu8, 0xffu8], 0, 48, 32).unwrap()
expect(plane.coefficients.len()).to_equal(32)
for coefficient in plane.coefficients:
    expect(coefficient).to_equal(-256)
expect(plane.next_bit).to_equal(48)
```

</details>

#### tracks nonzero delta signs across adaptive codebooks and resets on zero

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Absolute DC 0, followed by unsigned delta symbols 1, 2, 0, 2.
val plane = prores_decode_dc_plane([0x82u8, 0x52u8, 0x60u8], 0, 19, 5).unwrap()
expect(plane.coefficients).to_equal([0, -1, -2, -2, -1])
expect(plane.next_bit).to_equal(19)
```

</details>

#### rejects an incomplete final delta despite padding in the backing byte

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(prores_decode_dc_plane([0x82u8, 0x52u8, 0x60u8], 0, 18, 5).is_err()).to_equal(true)
```

</details>

#### interleaves signed AC levels across blocks in scan order

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Run 0, level 1, positive (110), then run 0, level 1, negative (111).
val ac = prores_decode_ac_plane([0xdcu8], 0, 8, 2).unwrap()
expect(ac.len()).to_equal(128)
expect(ac[1]).to_equal(1)
expect(ac[65]).to_equal(-1)
expect(ac[2]).to_equal(0)
```

</details>

#### accepts the empty AC section of an independently encoded flat slice

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# FFmpeg prores_ks standard slice used by the DC test, all 48 bits used by DC.
val plane = [0x08u8, 0x7eu8, 0x3fu8, 0xffu8, 0xffu8, 0xffu8]
val dc = prores_decode_dc_plane(plane, 0, 48, 32).unwrap()
val ac = prores_decode_ac_plane(plane, dc.next_bit, 48, 32).unwrap()
expect(ac.len()).to_equal(2048)
for value in ac:
    expect(value).to_equal(0)
```

</details>

#### rejects a level whose sign belongs to the next plane

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(prores_decode_ac_plane([0xc0u8], 0, 2, 1).is_err()).to_equal(true)
```

</details>

#### admits the last scan position and rejects a run one coefficient longer

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ac = prores_decode_ac_plane([0x07u8, 0xf0u8], 0, 13, 1).unwrap()
expect(ac[63]).to_equal(1)
expect(prores_decode_ac_plane([0x02u8, 0x04u8], 0, 15, 1).is_err()).to_equal(true)
```

</details>

#### rejects a nonzero unfinished tail and empty ranges past the plane

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(prores_decode_ac_plane([0xc1u8], 0, 8, 1).is_err()).to_equal(true)
expect(prores_decode_ac_plane([0u8], 9, 9, 1).is_err()).to_equal(true)
```

</details>

#### reconstructs the single horizontal frequency of four FFmpeg ProRes blocks

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# FFmpeg prores_ks standard, 16x16 yuv422p10le, U=V=512. In each row,
# repeat Y=[592,432,432,592,592,432,432,592]. FFmpeg selected QScale=6.
val plane: [u8] = [0x82u8, 0x30u8, 0x7au8, 0x02u8, 0x32u8, 0x04u8, 0xa4u8, 0x25u8, 0x21u8, 0x28u8]
val dc = prores_decode_dc_plane(plane, 0, 80, 4).unwrap()
expect(dc.next_bit).to_equal(12)
val ac = prores_decode_ac_plane(plane, dc.next_bit, 80, 4).unwrap()
for slot in 0..256:
    if slot % 64 == 16:
        expect(ac[slot]).to_equal(71)
    else:
        expect(ac[slot]).to_equal(0)
```

</details>

#### assembles every quantized coefficient of a non-flat FFmpeg slice plane

<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# FFmpeg prores_ks standard, 16x16 10-bit 422, QScale=2. In raster block
# order offset Y=512 by [-32,16,48,-16], then add [+80,-80,-80,+80]
# periodically along x. Chroma is constant at 512.
val plane: [u8] = [0x11u8, 0xf0u8, 0x62u8, 0x01u8, 0x08u8, 0x02u8, 0x07u8, 0x07u8, 0xa0u8, 0x1au8, 0x88u8, 0x0du8, 0x84u8, 0x1bu8, 0x08u8, 0x36u8, 0x00u8]
val dc: [i64] = [-128, 64, 192, -64]
val decoded = prores_decode_quantized_plane(plane, 0, 136, 4).unwrap()
expect(decoded.len()).to_equal(256)
for block in 0..4:
    for index in 0..64:
        var expected: i64 = 0
        if index == 0:
            expected = dc[block]
        if index == 16:
            expected = 213
        expect(decoded[64 * block + index]).to_equal(expected)
# The final symbol needs bit 130 even though its physical byte is present.
expect(prores_decode_quantized_plane(plane, 0, 130, 4).is_err()).to_equal(true)
```

</details>

#### returns DC-only blocks from a bounded later byte range

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val plane: [u8] = [0xffu8, 0x08u8, 0x7eu8, 0x3fu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8]
val decoded = prores_decode_quantized_plane(plane, 8, 56, 32).unwrap()
expect(decoded.len()).to_equal(2048)
for block in 0..32:
    expect(decoded[block * 64]).to_equal(-256)
    expect(decoded[block * 64 + 63]).to_equal(0)
expect(prores_decode_quantized_plane(plane, 8, 56, 3).is_err()).to_equal(true)
expect(prores_decode_quantized_plane(plane, 8, 65, 32).is_err()).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/03_system/lib/media/prores_entropy_spec.spl` |
| Updated | 2026-12-22 |
| Generator | `simple spipe-docgen` (new scenarios extracted from executable source) |

## Overview

Tests covering ProRes slice entropy.
- ProRes slice entropy

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 15 |
| Active scenarios | 15 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
