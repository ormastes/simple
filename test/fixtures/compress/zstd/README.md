# Zstd libzstd-produced decode oracles

Frames made by the reference libzstd encoder (python-zstandard 0.25.0, which
bundles libzstd 1.5.x). Each `.zst` is checked against its `.raw` payload byte
for byte by `test/01_unit/lib/common/compress/zstd_libzstd_fixture_decode_spec.spl`.
These files are the oracle for the decoder, so never edit them. They are marked
`-text -eol -diff` in `.gitattributes`. The bug record that pins them is
`doc/08_tracking/bug/zstd_fse_compressed_block_deferred_2026-06-15.md`.

## Payloads

The payloads came from Python `random.seed(2026)` (the `lit` and `text` sets)
and `random.seed(99)` (the dictionary set).

- `lit.raw`: 8000 bytes over a skewed alphabet with short back-references, so it
  is Huffman-friendly.
- `text.raw`: 6000 bytes of words drawn from a 10-word vocabulary.
- `dict_msg.raw`: 2259 bytes of 20 JSON-like lines. `dict.raw` is a 2048-byte
  `zstandard.train_dictionary` over 400 similar samples, with Dictionary_ID
  1986645960.

## Frames

"flushed blocks" below means that a streaming compressor, made with
`compressobj(size=len)`, emits `COMPRESSOBJ_FLUSH_BLOCK` after every chunk.

| frame | payload | encoder | features exercised |
|---|---|---|---|
| `lit_mb_l1.zst` | lit.raw | level 1, checksum, 1600-byte flushed blocks | fresh Huffman block, then 4 Treeless 4-stream blocks |
| `lit_mb_l19.zst` | lit.raw | level 19, same chunks | Treeless literals plus ML Repeat_Mode (modes 0xAC) |
| `lit_mb_tiny_l3.zst` | lit.raw[0..2400) | level 3, 400-byte flushed blocks | 1-stream fresh and Treeless literals, OF-only FSE table |
| `text_mb_l3.zst` | text.raw | level 3, 1500-byte flushed blocks | LL RLE_Mode, raw literals, empty last raw block |
| `text_mb_nosize_l5.zst` | text.raw | level 5, `write_content_size=False`, 2000-byte blocks | Window_Descriptor, no Frame_Content_Size |
| `dict_msg.zst` | dict_msg.raw | level 3 with `dict.raw`, checksum | dictionary Huffman table (Treeless) plus Repeat_Mode LL/OF/ML |

## sha256

- dict.raw  6089a00ea564e0ab37170f0e315b8ad8453f82aaf07b992fa9dc5956e1835325
- dict_msg.raw  ad12c1f5dfa73d876ac4832c7380709f049600f054f3fb0316982de143be97a4
- dict_msg.zst  305f8b376f98ddbd8a6006f6ed416a0b02f060e3a0257f3c107e9af62d4309c0
- lit.raw  53e53a20bc9e4ede85b05f7d8398ccd498a257b964d548af45f54092bdae764f
- lit_mb_l1.zst  f89a3b47abfcd29229ede3209a705f1798308d9fd51c4fca3391a1ef77ab3157
- lit_mb_l19.zst  e6503f0dfef43817e73eb2823ef64702ffdb108d6b316f2988a9128b5be9ae7e
- lit_mb_tiny_l3.zst  d8b76dcdd82bebb05c82587a373bcdb8b6e5d3c898d331a9f78372f846e9a6f9
- text.raw  e2de335f99a8aa990b5d18f2924ac02f6caf7671cfb6e1a9f4c37625e91cc85b
- text_mb_l3.zst  112bed5897591262c193b9c55f68455897266a56fdffdc28038cce853f62b41e
- text_mb_nosize_l5.zst  c31b653f4c287ecd01cc3dfd13b2e83df1d4553f352dd68de91ac0674f2011f4
