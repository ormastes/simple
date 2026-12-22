# DNxHR SQ coding-unit specification

The media row index accepts progressive SQ packets with a 640-byte header. The last row window ends before the four-byte trailer and can include padding. The fixtures are single packets produced by FFmpeg’s DNxHD encoder using the DNxHR SQ profile.

## indexes eight macroblock rows of an FFmpeg encoded progressive frame

```simple
val windows = dnxhr_sq_row_windows(sq_fixture()).unwrap()
expect(windows.len()).to_equal(8)
for i in 0..8:
    expect(windows[i].first_byte).to_equal(640 + 124 * i)
    if i < 7:
        expect(windows[i].end_byte).to_equal(764 + 124 * i)
expect(windows[7].end_byte).to_equal(8188)
```

## rejects overlapping row starts

```simple
var packet = sq_fixture()
packet[375] = 0u8
expect(dnxhr_sq_row_windows(packet).is_err()).to_equal(true)
```

## rejects a missing coding-unit end marker

```simple
var packet = sq_fixture()
packet[8191] = 0u8
expect(dnxhr_sq_row_windows(packet).is_err()).to_equal(true)
```

## rounds both dimensions of an independently encoded 258x130 frame

```simple
val packet = file_read_bytes("test/03_system/lib/media/fixtures/dnxhr_sq_258x130.vc3")
val windows = dnxhr_sq_row_windows(packet).unwrap()
expect(windows.len()).to_equal(9)
expect(windows[8].end_byte).to_equal(12284)
```

## reconstructs first luma DC from independent constant Y=96 rows

```simple
val packet = sq_fixture()
for row in 0..8:
    val dc = dnxhr_sq_first_luma_dc(packet, row).unwrap()
    expect(dc.quantizer).to_equal(1)
    expect(dc.coefficient).to_equal(768)
    expect(dc.next_bit).to_equal((640 + 124 * row) * 8 + 26)
```

## rejects a DC amplitude that would cross into the next row

```simple
var packet = sq_fixture()
packet[375] = 3u8
expect(dnxhr_sq_first_luma_dc(packet, 0).is_err()).to_equal(true)
```

## reconstructs positive and zero DC differences

```simple
var packet = file_read_bytes("test/03_system/lib/media/fixtures/dnxhr_sq_y160.vc3")
expect(dnxhr_sq_first_luma_dc(packet, 1).unwrap().coefficient).to_equal(1280)
packet[641] = packet[641] & 240u8
expect(dnxhr_sq_first_luma_dc(packet, 0).unwrap().coefficient).to_equal(1024)
```

## rejects row indices outside the coded picture

```simple
expect(dnxhr_sq_first_luma_dc(sq_fixture(), 8).is_err()).to_equal(true)
```

## decodes all natural-order coefficients and EOB of an independent patterned block

```simple
val packet = file_read_bytes("test/03_system/lib/media/fixtures/dnxhr_sq_pattern.vc3")
val block = dnxhr_sq_first_luma_block(packet, 0).unwrap()
expect(block.coefficients).to_equal([985, -34, 8, 0, 14, -8, -18, 28, 7, -25, -46, 14, -40, 25, -21, 19, -34, -19, -58, -18, -18, -35, -13, 0, 7, -10, -33, 10, 31, 68, 34, -8, -14, -23, -14, 70, 15, 7, -69, 0, -3, -16, 3, 48, -116, -5, 23, -24, 29, -27, 72, -19, -8, 42, 0, -15, -34, 0, -10, -21, -5, -28, 49, 36])
expect(block.next_bit).to_equal(5689)
```

## rejects a patterned block truncated before its end of block

```simple
var packet = file_read_bytes("test/03_system/lib/media/fixtures/dnxhr_sq_pattern.vc3")
packet[372] = 0u8
packet[373] = 0u8
packet[374] = 0u8
packet[375] = 5u8
expect(dnxhr_sq_first_luma_block(packet, 0).is_err()).to_equal(true)
```
