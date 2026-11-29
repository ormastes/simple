# zstd_fse_compressed_block_deferred_2026-06-15
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Triage 2026-09-13 — STILL OPEN: the deferral is still live
- **measured** — `src/lib/common/compress/typed/zstd_typed.spl:302` still returns
  `ZstdDecodeResult(ok: false, ..., error: "compressed blocks not supported (FSE deferred)")`
  — the exact behaviour this entry defers.
- **inferred** — an intentional scope boundary, not a defect; it closes when FSE decode
  lands. Left OPEN.

**Status:** Deferred (not a bug — intentional scope boundary)
**Filed:** 2026-06-15
**Component:** `src/lib/common/compress/typed/zstd_typed.spl`

## What is deferred

Full FSE (Finite State Entropy) compressed-block decode for Zstd frames.
`zstd_decompress` currently returns `ok=false` with message
`"compressed blocks not supported (FSE deferred)"` when it encounters
a Block_Type=2 (Compressed) block.

## What IS implemented (C3 deliverable)

- Zstd frame magic + Frame_Header_Descriptor + FCS encoding/parsing
- Raw blocks (Block_Type=0): encode + decode, split at 128 KB
- RLE blocks (Block_Type=1): decode (expand 1 stored byte × block_size)
- `FseTable.from_normalized_counts`: symbol-spread algorithm per zstd spec §3.1.1
- `FseTable.slots_for_symbol`: verified spread invariant (each symbol gets exactly
  `counts[s]` slots; total == `1<<table_log`)
- `FseTable.decode_symbol_stub`: symbol lookup by state (scaffold only)

## What remains to implement

1. **Reverse-bitstream reader**: zstd reads FSE bitstreams from back to front.
   Needs a `BitReader` variant that starts at the last byte and reads MSB-first
   within bytes, advancing backwards.

2. **FSE decode_symbol**: given current state `s`, read `entries[s].nb_bits` bits
   from the reverse bitstream, compute `next_state = entries[s].baseline + bits`,
   return `entries[s].symbol`. The per-slot `nb_bits` and `baseline` values must
   be computed precisely from the normalized counts (the current scaffold uses an
   approximate `table_log - floor_log2(c)` which is valid for power-of-two counts
   only).

3. **Literals section decode**: Huffman-compressed literals block parsing
   (Literals_Section_Header → Raw/RLE/Huffman/Treeless literals).

4. **Sequences section decode**: decode sequence count + FSE-coded (ll, ml, of)
   tables + sequence execution (LZ77 copy).

5. **Content checksum**: XXH64 over regenerated content (NOT CRC32).
   Current implementation sets Content_Checksum_flag=0 and emits none.

## Why deferred

Full FSE + Huffman + sequences + reverse-bitstream is research-grade work
(~1500 lines of spec-correct Simple). The C3 deliverable is framing +
raw/RLE round-trip + typed FSE scaffold with proved spread invariant,
which is the minimal foundation for codec teams to build on.

## Interop note

Frames produced by `zstd_compress_raw` are valid Zstd frames (raw blocks only)
and can be decompressed by the reference `zstd` CLI:
```
zstd -d < raw_frame.zst
```
Frames with compressed blocks from external tools will be rejected by
`zstd_decompress` until this deferral is resolved.


---

## 2026-11-30 — CLOSED (lane p3-x5, work/p3-x5-20261129, base 60ad9721034)

**Verdict: fixed.** The typed `zstd_decompress` now decodes Compressed_Blocks from
libzstd frames, and the output matches byte for byte. No new FSE decoder was
needed. A full pure-Simple RFC 8878 decoder already existed in
`src/lib/common/compress/zstd_{bits,fse,huf,literals,seq,dict,frame}.spl`
(reverse MSB bitstream reader, exact FSE tables, Huffman literals, sequence
execution, XXH64 checksum). This entry only pointed at the C3 scaffold. Probing
that decoder with real libzstd frames turned up two real defects, and both are
fixed here.

1. **Treeless literals (Literals_Block_Type 3) were decoded with the wrong reader
   and the wrong stream count.** `_zstd_parse_literals_section` sent type 3 to
   the LSB-first `_zstd_decode_huffman_stream` with a table that had been built
   for the MSB reader. It also treated `Size_Format 2` as a single stream; RFC
   8878 §3.1.1.3.1.1 says 1/2/3 means 4 streams. Every multi-block libzstd frame
   with Huffman literals failed. Measured on 128 KiB blocks: `zstd -1` gave
   `TruncatedInput(zstd bitstream bits)` and `zstd -9` gave
   `CorruptStream(... trailing bits)`. Each block alone decoded. Fix
   (`zstd_literals.spl`): type 3 uses `_zstd_decode_huffman_stream_msb` /
   `_zstd_decode_huffman_4streams_msb`, with 1 stream only when Size_Format is 0.
2. **Dictionary Huffman tables were built for the LSB reader.** As a result,
   Treeless blocks seeded by a trained dictionary could not decode. Fix
   (`zstd_dict.spl`): use `_zstd_huf_build_table_from_weights_msb`. The
   hand-encoded `FRAME_TREELESS_WITH_DICT` in `zstd_dictionary_spec.spl` was
   written in the LSB layout. Its bitstream byte was re-derived by hand for the
   standard MSB layout, 0x47 -> 0x78, against the same MSB table that the
   trained-dictionary libzstd fixture validates. The walk is documented in the
   spec. libzstd itself rejects this hand-made frame with either byte
   ("Src size is incorrect"), so it did not adjudicate the byte directly.

Typed module (`typed/zstd_typed.spl`):
- `zstd_decompress` delegates to `zstd_decompress_frame`, so there is one decode
  implementation. Every block type, checksums, window descriptors and
  concatenated frames now work.
- `FseTable` now computes exact per-state `nb_bits`/`baseline`. Before, it used
  an approximation that was valid only for power-of-two counts. A spec pins it
  state-for-state against `zstd_fse_build_decode_table` over the predefined LL
  distribution.
- Module constants became `val` declarations. The bare `NAME = value` form was
  resolved as an assignment to a same-named const that leaked from
  `nogc_sync_mut/compression/zstd/frame.spl`. That is filed separately as
  `interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30`.

`zstd_decompress_or_empty` (`zstd.spl`) used to route through the separate
`nogc_sync_mut/compression/zstd` decoder. That decoder fails on every real
libzstd frame probed, which made the function silently return `[]`. It now uses
the verified decoder. The nogc decoder defect is filed as
`nogc_zstd_decoder_rejects_real_libzstd_frames_2026-11-30`.

### Evidence (binary `C:/dev/keep/seeds/simple-local-20261127l.exe`, Windows host)

- New spec `test/01_unit/lib/common/compress/zstd_libzstd_fixture_decode_spec.spl`
  passes 9/9. It compares the full output byte for byte against the fixtures in
  `test/fixtures/compress/zstd/`. The README there gives the recipe, made with
  python-zstandard 0.25.0 / libzstd, plus a sha256 for each file. The cases
  cover multi-block Treeless 4-stream, Treeless + ML Repeat_Mode, 1-stream
  Treeless, LL RLE_Mode, window descriptor without FCS, a trained dictionary,
  checksum-corruption fail-closed, the typed path, and `zstd_decompress_or_empty`.
- Red before: with HEAD `zstd_literals.spl` + `zstd_dict.spl`, 6/8 examples fail.
  With only the dict fix reverted, exactly the dictionary example fails.
- `typed/zstd_typed_spec.spl` passes 35/35. It includes a new inline 32-byte
  libzstd frame and the FseTable cross-check.
- `test/01_unit/lib/common/compress/` passes 302/302 on the committed tip (rerun after the last source edit).
- `test/01_unit/lib/common/zstd_*_spec.spl` matches HEAD exactly.
  `zstd_dictionary` passes 10/10 and `zstd_compressed_block` passes 14/14.
  Three failures were already there at HEAD, with the same counts measured on
  HEAD sources:
  - `zstd_sequence_fse_execution` (9/15), the LSB-fixture issue in
    `zstd_fse_sequence_lsb_reader_blocks_host_frames_2026-06-30`;
  - `zstd_frame_variants` (20/21) and `zstd_single_sequence_compress` (9/10). Both
    shell out to a host `zstd` binary that this host lacks.
- Scratch probe: 20 extra libzstd frames all decode identically. They cover
  levels -5..22, 128 KiB 3-block frames, LDM with a window_log of 20, a 150 KB
  far match, empty, and 1 byte.
- Scratch probe for Size_Format 3 (5-byte literals header, more than 16383
  literals): a 130000-byte single-block frame (`lit_type=2 sf=3`, regen 100981)
  and a 260000-byte two-block frame (`lit_type=2 sf=3`, then `lit_type=3 sf=3`)
  both decode identically. They are too large to commit as fixtures.
- After the last source edit, `test/01_unit/lib/common/compress/` was rerun on
  the committed tip. For both pre-existing reds, the failing example sets equal
  the HEAD sets exactly (diffed by name).

Still open, and not part of this entry: the typed *encoder* (`zstd_compress_raw`)
still emits raw blocks with no checksum. That is a compression-ratio choice, not
a decode defect.
