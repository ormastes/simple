# ProRes DC-only 10-bit luma reconstruction

The scalar routine returns the one repeated luma sample of a complete DC-only block. Six independently decoded 8×8 blocks exercise the matrix weight, quantizer mapping, two-stage rounding and both clipping limits. The reference fixture and decoder script are under `test/fixtures/media/prores/`.

## Matches independently decoded prores_ks luma blocks

```simple
expect(prores_dc_only_luma_10bit(plane_block(-256), 4u8, 4u8).unwrap()).to_equal(384)
expect(prores_dc_only_luma_10bit(plane_block(1), 1u8, 15u8).unwrap()).to_equal(513)
expect(prores_dc_only_luma_10bit(plane_block(-15), 1u8, 31u8).unwrap()).to_equal(498)
expect(prores_dc_only_luma_10bit(plane_block(1), 129u8, 4u8).unwrap()).to_equal(529)
expect(prores_dc_only_luma_10bit(plane_block(-256), 10u8, 10u8).unwrap()).to_equal(4)
expect(prores_dc_only_luma_10bit(plane_block(255), 10u8, 10u8).unwrap()).to_equal(1019)
```

## Rejects nonzero AC, invalid quantization and out-of-range coefficients

```simple
var block = plane_block(0)
block[63] = 1
expect(prores_dc_only_luma_10bit(block, 4u8, 4u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit([], 1u8, 4u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit(plane_block(1), 225u8, 4u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit(plane_block(1), 0u8, 4u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit(plane_block(1), 1u8, 0u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit(plane_block(32768), 1u8, 1u8).is_err()).to_equal(true)
expect(prores_dc_only_luma_10bit(plane_block(50), 20u8, 40u8).is_err()).to_equal(true)
```
