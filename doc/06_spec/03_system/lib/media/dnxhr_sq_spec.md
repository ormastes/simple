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
