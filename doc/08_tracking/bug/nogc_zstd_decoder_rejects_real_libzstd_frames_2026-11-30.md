# nogc_zstd_decoder_rejects_real_libzstd_frames_2026-11-30

**Status:** Open (P3) · **Filed:** 2026-11-30 by lane p3-x5 · **Component:**
`src/lib/nogc_sync_mut/compression/zstd/` (`decoder.spl::zstd_decode`, `huffman.spl`, `fse.spl`, `blocks.spl`)

## Symptom

The second pure-Simple zstd decoder, `std.nogc_sync_mut.compression.zstd.decoder.zstd_decode`,
rejected **every** libzstd-produced frame probed. There were 20 frames, from
python-zstandard 0.25.0 at levels 1 and 9, ranging from 1 KiB to 128 KiB. The
errors were:

- `CorruptData(zstd huffman: weight_sum exceeds target)`, on Huffman literals;
- `TruncatedInput(zstd: sequence normalized counts truncated or invalid)`, on
  FSE_Compressed sequence tables;
- `CorruptStream(zstd: match offset beyond output)`.

The `std.common.compress.zstd_decompress_frame` decoder decodes the same 20
frames byte-identically.

## Impact

Before 2026-11-30, `std.common.compress.zstd.zstd_decompress_or_empty` routed
through this decoder, so it silently returned `[]` for real frames. It now uses
`zstd_decompress_frame`; see
`zstd_fse_compressed_block_deferred_2026-06-15.md`. The only remaining direct
users are the nogc decoder's own specs
(`test/01_unit/lib/nogc_sync_mut/compression/zstd/`).

## Reproduce

Decode `test/fixtures/compress/zstd/lit_mb_l1.zst` with `zstd_decode`. Compare
the result with `lit.raw`, or with `zstd_decompress_frame`, which returns
identical bytes.

## Fix direction

Either delete the duplicate decoder and point its callers at
`std.common.compress.zstd`, or fix its Huffman weight and FSE-count parsing
against the libzstd fixtures. This needs an owner decision on which decoder
survives.
