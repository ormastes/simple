# ProRes 4:2:2 slice specification

The executable scenarios check bounded progressive 4:2:2 slice input and quantized coefficients in scan order.

## reconstructs independently encoded Y U and V planes inside a byte window

```simple
val decoded = prores_decode_422_slice(_fixture(), 1, 42, 1).unwrap()
expect(decoded.quantizer_scale).to_equal(1)
expect(decoded.luma.len()).to_equal(256)
expect(decoded.chroma_u.len()).to_equal(128)
expect(decoded.chroma_v.len()).to_equal(128)
val dc: [i64] = [-256, 128, 384, -128]
for index in 0..256:
    var y: i64 = 0
    if index % 64 == 0:
        y = dc[index / 64]
    if index % 64 == 16:
        y = 426
    expect(decoded.luma[index]).to_equal(y)
for index in 0..128:
    var u: i64 = 0
    var v: i64 = 0
    if index % 64 == 0:
        u = 384
        v = -512
    if index % 64 == 16:
        u = 213
        v = 213
    expect(decoded.chroma_u[index]).to_equal(u)
    expect(decoded.chroma_v[index]).to_equal(v)
```

## requires a complete coded V plane even with the next byte in storage

```simple
expect(prores_decode_422_slice(_fixture(), 1, 41, 1).is_err()).to_equal(true)
expect(prores_decode_422_slice(_fixture(), 1, 42, 3).is_err()).to_equal(true)
```

## checks explicit V lengths and expands the high quantizer indices

```simple
val plane: [u8] = [64u8, 129u8, 0u8, 2u8, 0u8, 2u8, 0u8, 2u8, 0x82u8, 0x30u8, 0x82u8, 0u8, 0x82u8, 0u8]
expect(prores_decode_422_slice(plane, 0, 14, 1).unwrap().quantizer_scale).to_equal(132)
expect(prores_decode_422_slice(plane, 0, 13, 1).is_err()).to_equal(true)
expect(prores_decode_422_slice(plane, 0, 7, 1).is_err()).to_equal(true)
```

## rejects zero quantization and impossible plane sizes before reconstruction

```simple
var plane = _fixture()
plane[2] = 0u8
expect(prores_decode_422_slice(plane, 1, 42, 1).is_err()).to_equal(true)
plane[2] = 225u8
expect(prores_decode_422_slice(plane, 1, 42, 1).is_err()).to_equal(true)
plane[2] = 1u8
plane[4] = 0u8
expect(prores_decode_422_slice(plane, 1, 42, 1).is_err()).to_equal(true)
plane[4] = 255u8
expect(prores_decode_422_slice(plane, 1, 42, 1).is_err()).to_equal(true)
```
