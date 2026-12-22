# Prores Entropy Specification

> Tests covering ProRes slice entropy.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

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
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
