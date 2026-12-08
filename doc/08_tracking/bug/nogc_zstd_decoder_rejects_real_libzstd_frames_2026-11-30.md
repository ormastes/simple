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

## Caller census 2026-11-30 (lane p3-y2) — left OPEN for the owner

Command (worktree `work/p3-y2-20261130`, base `91a52e1217a`):

```
git grep -n -e "compression\.zstd" -e "compression\.{" -e "compression\.\*" \
  -e "zstd_decode\b" -e "std\.compression\.zstd" -e "zstd\.decoder" \
  -- src test tools examples scripts doc/07_guide
```

Result, excluding the decoder's own directory and the check baselines:

- **`src/` (production): zero callers.** No module outside
  `src/lib/nogc_sync_mut/compression/zstd/` imports `zstd_decode` or any
  `compression.zstd.*` member. `src/lib/common/compress/zstd.spl` no longer
  imports it (its line 10 is now `zstd_dict`); the
  `scripts/check/use_target_resolves_baseline.txt:20007` row that still names
  `common/compress/zstd.spl:10 -> ...zstd.decoder.zstd_decode` is stale.
- **Specs only:**
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/{zstd_basic,zstd,fse}_spec.spl`
    (the decoder's own specs, on hand-built raw/RLE frames);
  - `test/01_unit/lib/common/crypto/xxhash_kat_spec.spl:23` — two examples
    (`:141`, `:148`) use `zstd_decode` to check XXH64 content-checksum accept and
    reject. The earlier record missed this one. Deleting the decoder means moving
    these two examples to `std.common.compress.zstd_decompress_frame`.
- `tools/`, `examples/`, `scripts/`, `doc/07_guide`: zero.

So the decoder is dead in production. Per the lead's instruction it is **not**
deleted: deleting it or fixing it is still the owner's decision. Status stays open.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified via `bin/local/simple --mode=interpreter`:
  - `test/01_unit/lib/common/compress/zstd_libzstd_fixture_decode_spec.spl`: `9 total, 9 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_basic_spec.spl`: `16 total, 16 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_spec.spl`: `30 total, 30 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/fse_spec.spl`: `14 total, 14 passed, 0 failed`
  - `test/01_unit/lib/common/crypto/xxhash_kat_spec.spl`: `17 total, 17 passed, 0 failed`
- `src/lib/nogc_sync_mut/compression/zstd/decoder.spl` still leaves Huffman literals and FSE sequences unsupported with zero production callers. Status remains `open`.

## Resolution 2026-12-08 (pure-Simple `nogc` zstd decoder fixed)

- Fixed `std.nogc_sync_mut.compression.zstd` decoder implementation against RFC 8878 / real `libzstd` fixtures:
  - `src/lib/nogc_sync_mut/compression/zstd/bit_reader.spl`: added `ZstdRevPaddedBitsResult` and `zstd_rbr_read_padded` for reverse FSE/Huffman bitstreams.
  - `src/lib/nogc_sync_mut/compression/zstd/fse.spl`: imported `zstd_br_align`; fixed `fse_read_ncount` threshold tracking (`while remaining < threshold`), multi-word zero-run decoding (`zero_run != 3` termination), oversubscription guard, and trailing `zstd_br_align(cur)`.
  - `src/lib/nogc_sync_mut/compression/zstd/huffman.spl`: fixed `zstd_parse_weights` (`header >= 128` direct MSB-nibble weights vs `< 128` FSE-compressed weights with 2-state interleaved `zstd_rbr_read_padded`), fixed `huff_build_table` (`next power of 2 > weight_sum` target and RFC 8878 §4.2.2 canonical codes), fixed `huff_decode_stream` padded end-of-stream check (`reader.bits_left == 0`), fixed `huff_decode_4streams` quarter clamping, and fixed `zstd_decode_huffman_literals` offset (`zstd_br_byte_pos(wr.reader)`).
  - `src/lib/nogc_sync_mut/compression/zstd/blocks.spl`: fixed `0x7F00` raw/RLE literal size mask addition and updated header comment.
  - `src/lib/nogc_sync_mut/compression/zstd/decoder.spl`: updated header comment.
- Added regression spec `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_libzstd_fixture_spec.spl`:
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_libzstd_fixture_spec.spl`: `8 total, 8 passed, 0 failed` (covers `lit_mb_l1.zst`, `lit_mb_l19.zst`, `lit_mb_tiny_l3.zst`, `text_mb_l3.zst`, `text_mb_nosize_l5.zst`, corrupted XXH64 checksum rejection, direct Huffman weights `header=0x83 >= 128`, and `dict_msg.zst` returning `Unsupported`).
- Re-verified existing specs after final edits (`bin/local/simple test --mode=interpreter`):
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_basic_spec.spl`: `16 total, 16 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/zstd_spec.spl`: `30 total, 30 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/compression/zstd/fse_spec.spl`: `14 total, 14 passed, 0 failed`
  - `test/01_unit/lib/common/crypto/xxhash_kat_spec.spl`: `17 total, 17 passed, 0 failed`
- Status: `fixed`.
