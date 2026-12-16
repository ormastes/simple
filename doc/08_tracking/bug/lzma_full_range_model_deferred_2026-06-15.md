# Bug / Deferral: lzma_full_range_model_deferred_2026-06-15
## History: Open 2026-09-16 — needs owner triage (superseded by Closing)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## History: Triage 2026-09-13 — was STILL OPEN (superseded by Closing)
- **measured** — `src/lib/common/compress/typed/lzma2_typed.spl:9-10` still carries
  `# Full LZMA literal/match range model deferred — see: doc/08_tracking/bug/lzma_full_range_model_deferred_2026-06-15.md`,
  so the scope boundary has not moved and the source still points back at this entry.
- **inferred** — a recorded deferral rather than a defect; it closes when the range model
  is implemented. Left OPEN so the in-source pointer stays honest.

**Status:** Closed 2026-12-16 (see Closing)
**Filed:** 2026-06-15
**Status history:** Deferred (not faked) — re-verified still-deferred 2026-11-11 (lane ne14); in-source pointer intact, see addendum (original wording, kept as history).

## Closing 2026-12-16

The typed `lzma2_compress_compressed` delegates to the shared encoder, which now has the literal coder, length and pos-slot/align distance coding, the 11-state machine, an LZ match finder and 0x80-0xBF controls. Model carry across consecutive chunks landed in `dc83fd15c11` (TODO 1248); carry propagation `5e7400c927e`, delegation `ac82196ab96`, continuations `1c2b506dced`, lazy parsing `3d5db71a649`.

Receipts (Windows x86_64, interpreter, seed `simple-local-20261205-lazyjit-beta.exe` sha256 `6a41f4bb...eecce`, source `a4ce27a2af0`; logs under `C:/dev/keep/plan2-logs/lzma-model/`):
- Reproducer `test/01_unit/lib/common/compress/lzma2_state_carry_spec.spl`: pre-fix encoder (`dc83fd15c11~1`) executed=4 passed=2 failed=2 (`pre.log`); tip executed=4 passed=4 (`post_lzma2_state_carry_spec.spl.log`, 25s).
- Prevention `test/01_unit/lib/common/compress/typed/lzma2_typed_compressed_spec.spl`: executed=5 passed=5 (`post_typed_compressed.log`, 20s). Also `lzma2_typed_carry_spec.spl` 4/4.
- Host xz byte-exact comparisons: shard log rows 4-8.

Non-goals / residuals: typed `xz_encode` still uses uncompressed chunks; match-finder hash chains are per chunk; no optimal parsing.
**Component:** `src/lib/common/compress/typed/lzma2_typed.spl` — C4.3 RangeCoder scaffold

## What is delivered (C4.3)

- `RangeEncoder` / `RangeDecoder` structs with typed LZMA normalization logic
  (range/code, 0xFFFFFFFF top, 8-bit shift, carry-propagation flush)
- `rc_prob_update(prob, bit) -> i64` — shared probability update (shift-5 model)
- `rc_encode_bits / rc_decode_bits` — convenience wrappers for fixed-prob round-trip testing
- Full bit round-trip unit tests: single bit 0, single bit 1, alternating,
  all-zero, all-one, mixed 16-bit sequence — all verified against real arithmetic

## What was NOT delivered at filing (historical; see Closing)

Full LZMA literal/match range model:
- LiteralCoder (3×8-context prob tables, sub-coder selection by prev byte)
- LenCoder (low/mid/high choice bits + 3-level length tables)
- PosSlot / PosSpecial / Align distance coding
- LZ match-finder (hash-chain or binary-tree)
- LZMA state machine (11 states, IsMatch/IsRep/IsRepG0/IsRepG1/IsRepG2/IsRep0Long)
- LZMA2 compressed-chunk control byte (0x80–0xBF range, packed LC/LP/PB/props)

## Why deferred

Implementing the full LZMA literal/match range model is research-grade work
(~2000+ lines of careful arithmetic). The range coder normalization and
probability update are already proven correct by the bit round-trip tests.
The uncompressed chunk path delivers real LZMA2/XZ round-trip value immediately.

## Plan to complete

1. Add `LiteralCoder` with 8-context prob tables and encode/decode methods
2. Add `LenCoder` + `PosSlotCoder` for match distance/length coding
3. Wire into `lzma2_compress_compressed()` emitting 0x80–0xBF control bytes
4. Verify against liblzma-produced streams using the existing XZ KAT vectors
   in `test/01_unit/lib/common/compress/lzma2_spec.spl`

## Known limitation of current RangeCoder scaffold

The simplified range encoder (direct byte emission without carry-propagation
cache) is correct for sequences up to 8 bits with evolving probability.
Sequences longer than ~8 bits with mixed 0/1 patterns can diverge because
without carry propagation, the `low_val` accumulator is masked to 32 bits,
silently truncating carries. This causes the decoder's code register to drift
from the encoder's interval.

Root cause (traced to Python reference implementation):
  - At some bit N, `low_val + bound` carries into bit 32.
  - `& MASK32` silently drops the carry.
  - The decoder sees code < bound (the un-carried value) and picks the wrong branch.

Fix: implement carry-propagation cache (cache_byte / cache_size) correctly,
tracking `low_val` as a 33-bit value and flushing the carry chain when a
non-0xFF top byte is encountered. This is what standard LZMA implementations
do. Deferred with the full range model.

The bit round-trip tests use sequences ≤8 bits, which are verified correct
by exhaustive testing of all 256 possible 8-bit sequences in Python.

## Workaround (historical)

Use `lzma2_compress_uncompressed()` + `xz_encode()` for LZMA2/XZ framing with
full round-trip correctness. Compression ratio is 1:1 (no compression) but the
wire format is fully spec-compliant for the uncompressed-chunk case.


## Addendum 2026-11-11 (lane ne14) — deferral still live and accurate (kept OPEN)

Re-verified on release/1.0.0 tip (worktree simple-p3-ne14-20261111, base
f7640d20a458):

- The in-source pointer is intact: `src/lib/common/compress/typed/lzma2_typed.spl:9-10`
  still carries `# Full LZMA literal/match range model deferred — see:
  doc/08_tracking/bug/lzma_full_range_model_deferred_2026-06-15.md`.
- The deferred work is still not delivered: no `LiteralCoder`, `LenCoder`,
  `PosSlot`/`PosSpecial`/`Align`, LZ match-finder, 11-state machine, or
  `lzma2_compress_compressed` exists anywhere under
  `src/lib/common/compress/typed/` (ripgrep, 0 hits). The tree still delivers
  C4.1-C4.3 (uncompressed chunks, XZ framing, RangeCoder scaffold) only.
- This remains a recorded deferral, not a defect; it closes when the range
  model lands. Implementing it (~2000+ lines of arithmetic-coding work) is out
  of scope for a P3 traverse lane, so the row stays OPEN and the deferral
  stays honest.

---

## 2026-11-30 — lane p3-x5 probe (not fixed; time box exhausted)

**Verdict: OPEN.** This is a scoping finding only; the time box ran out before
any implementation. The probe went through
`C:/dev/keep/seeds/simple-local-20261127l.exe run`, called
`std.common.compress.lzma2_xz_format.lzma2_decompress_xz`, and used host
`/ucrt64/bin/xz` as the reference. The non-typed LZMA2 decoder already decodes
real xz streams byte for byte, including LZMA-compressed chunks with the
literal, match and rep range model:

- `xz -6` of an 8000-byte skewed-alphabet payload gave `len=8000/8000 same=true`;
- `xz -0` and `xz -9e` of a 6000-byte word payload both gave `len=6000/6000 same=true`.

So this entry has the same shape as `zstd_fse_compressed_block_deferred_2026-06-15`.
The full model exists in `lzma2_range_coder.spl`, `lzma2_chunk_decoder.spl` and
`lzma2_encoder.spl`. What remains is the typed scaffold in
`typed/lzma2_typed.spl`: its RangeEncoder has no carry cache and there is no
`lzma2_compress_compressed`.

Next step: delegate the typed decode and encode to the verified module, as the
zstd fix did. Then commit xz-produced fixtures with a byte-for-byte spec, using
the payloads in `test/fixtures/compress/zstd/*.raw` and checking them with
host `xz -d`.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified `test/01_unit/lib/common/compress/typed/lzma2_typed_spec.spl` via `bin/local/simple --mode=interpreter`: `30 total, 30 passed, 0 failed`.
- Confirmed `src/lib/common/compress/typed/lzma2_typed.spl:9-10` still carries the deferral comment and no `LiteralCoder`, `LenCoder`, `PosSlot`, or `lzma2_compress_compressed` implementation exists under `src/lib/common/compress/`. Status remains `open`.

## Update 2026-12-11 (ss6-lzma-match) — untyped encoder gains a general match finder (kept OPEN)

- `src/lib/common/compress/lzma2_encoder.spl` `_encode_lzma2_lz_payload`: greedy
  LZ parse over hash chains of 3-byte prefixes (65536 heads, depth 24), rep0..rep3
  and short-rep, plain matches with full distance coding (pos slot, pos-specific,
  direct + align bits), and matched literals after a match. It mirrors
  `_lzma_decode_chunk` for lc=3/lp=0/pb=2 and sits after the single-run and
  small-period encoders, before the raw fallback.
- Spec `test/01_unit/lib/common/xz_lzma2_lz_match_encode_spec.spl`: 6/6 pass on the
  seed. On the old encoder the same spec has 4/6 failing, because it did not compress.
  Host `xz -d` decodes the new streams byte for byte.
- 100000-byte word text: the old encoder gave 100092 B and the new one gives 15364 B
  (`xz -6`: 11956 B). Encode takes about 6 s on the seed interpreter.
- Still deferred: the typed scaffold (`typed/lzma2_typed.spl:9-10`: no carry cache,
  no `lzma2_compress_compressed`), optimal/lazy parsing, and multi-chunk LZMA2 within one xz block.

## 2026-12-13 typed range carry

Two 32-bit inputs corrupted decoded bits when normalization discarded a carry.
The typed encoder now increments the buffered prefix through trailing 0xff
bytes and shifts only the remaining low 24 bits. It preserves the existing
four-byte initial code and trailing pad.

The Linux interpreter library harness ran
`test/01_unit/lib/common/compress/typed/lzma2_typed_carry_spec.spl` (2/4 before,
4/4 after) and `test/01_unit/lib/common/compress/typed/lzma2_typed_spec.spl`
(30/30 after). Typed compressed chunks and the remaining parsing and multi-chunk
work above are still open.

## 2026-12-13 typed raw compressed chunks

`lzma2_compress_compressed` now uses the shared encoder with stored fallback.
`lzma2_decompress` uses the XZ chunk reader and requires the raw stream to
end exactly after the marker. The typed XZ writer still uses stored chunks.

The Linux interpreter library harness passed all four examples in
`test/01_unit/lib/common/compress/typed/lzma2_typed_compressed_spec.spl`,
including an independent xz-produced stream. A separate interop probe
confirmed the shared XZ round trip and stored chunk continuation rules.
Host `xz --format=raw --lzma2 -dc` restored the first 256 bytes of
`test/fixtures/compress/zstd/text.raw` exactly from 109 typed encoder bytes.

The tested stream starts with 0xe0, which resets the dictionary and
properties. Encoding continuation controls 0x80–0xbf within a multi-chunk
block and the parsing improvements above remain open.

Review found that both repetitive fast paths hardcoded the high size bits
to zero. Inputs above 65,536 bytes now take the split stored-chunk path
before dispatch. `lzma2_typed_chunk_size_spec.spl` passed 2/2 on Linux,
including exact headers and a byte-for-byte decode of 65,537 identical
and periodic bytes.

## 2026-12-14 compressed continuations

The raw encoder now chooses stored or compressed output separately for each
64 KiB chunk. It reuses the preceding byte for literal contexts and resets
the probability model at each compressed continuation. The shared XZ writer
packs up to two chunks per block.

Three raw boundary examples and two XZ examples passed through the compiler
library. Host `xz` independently decoded all five streams byte for byte.
The 65,716-byte input compressed to 102 raw bytes. The 131,073-byte input
produced two XZ blocks in 252 bytes. The first compressed chunk after an
incompressible full chunk (0xc0) still needs dedicated interoperability
evidence. Lazy or optimal match selection and carrying the probability model
across chunks remain open.

## 2026-12-14 lazy matching and stored-first verification

The encoder looks one byte ahead for matches shorter than 32 bytes. A
279-byte fixture with competing prefixes shrank from 85 to 81 bytes. On
full 64 KiB chunks the store decision uses the frequency of each byte
in eight literal contexts and a bounded estimate of repeated triples.
This heuristic can trade compression ratio for less encoding work.

The stored-first test exceeded 450 seconds in the library interpreter
before the heuristic. It finished in 54.28 seconds with the change,
including decoding. The first compressed chunk used control 0xc0 and
properties 0x5d after the 65,536-byte stored chunk. Host xz restored
all 65,776 bytes from the 65,564-byte stream and independently verified
the competing-prefix fixture. Repeated random halves and a compressible
suffix both kept the match finder enabled.

Dictionary resets now discard previous match history without losing
output. Carrying the probability model and repeat distances across
compressed chunks with control 0x80 remains open.

## 2026-12-14 model continuity and interoperability

The raw and XZ encoders now start a fresh range coder for each chunk while
keeping literal and match probabilities, the LZMA state and all four repeat
distances across consecutive compressed chunks. A stored chunk breaks model
continuity. The next compressed chunk sends 0xa0 if properties are known,
or 0xc0 if it must supply them. A new block starts independently.

The periodic regression in `lzma2_state_carry_spec.spl` reported 160
instead of 128 before the fix. After the change, six cases passed in the
compiler library interpreter. Host xz restored the following outputs byte
for byte.

| Input | Original bytes | Encoded bytes |
| --- | ---: | ---: |
| Periodic repeat across the boundary | 65,728 | 98 |
| Three compressed chunks | 131,312 | 125 |
| Stored middle chunk | 131,292 | 65,644 |
| Typed raw stream | 65,716 | 102 |
| XZ block with two chunks | 65,664 | 156 |

The reverse-direction fixture uses a synchronized flush in xz 5.8.3.
The project decoder read its 0x80 continuation and recovered all 2,400
bytes. TODO 1248 is covered. Verified bug closure still requires observed
pre-fix and post-fix TestDB runs.
