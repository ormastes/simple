# Lane 4 JSON, UTF-8 & Crypto Performance Qualification Spec

> Qualification and correctness-parity specification for Lane 4 (`PERF-Q3C-JSON-CRYPTO`): stdlib CRC-32/CRC-32C lazy table caching, SHA-256 constant caching, UTF-8 / text-byte fast paths, nested `JsonBuilder` chunk flattening, A09 Adler-32 `NMAX = 5552` deferred modulo, and A10 fixed-schema JSON generator/parser optimizations on `release/1.0.0`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Lane 4 JSON, UTF-8 & Crypto Performance Qualification Spec

Qualification and correctness-parity specification for Lane 4 (`PERF-Q3C-JSON-CRYPTO`): stdlib CRC-32/CRC-32C lazy table caching, SHA-256 constant caching, UTF-8 / text-byte fast paths, nested `JsonBuilder` chunk flattening, A09 Adler-32 `NMAX = 5552` deferred modulo, and A10 fixed-schema JSON generator/parser optimizations on `release/1.0.0`.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PERF-Q3C-JSON-CRYPTO |
| Category | Performance / Stdlib Qualification |
| Difficulty | 3/5 |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/05_perf/qualification/json_utf8_crypto_perf_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Qualification and correctness-parity specification for Lane 4 (`PERF-Q3C-JSON-CRYPTO`):
stdlib CRC-32/CRC-32C lazy table caching, SHA-256 constant caching, UTF-8 / text-byte
fast paths, nested `JsonBuilder` chunk flattening, A09 Adler-32 `NMAX = 5552` deferred
modulo, and A10 fixed-schema JSON generator/parser optimizations on `release/1.0.0`.

Audience: performance maintainers and release-qualification reviewers verifying that
every body-only optimization preserves exact bit-for-bit output and checksums while
eliminating redundant allocations and per-byte modulo/string-copy bottlenecks.

### Preserved Wave 1–3 Baseline Fixes
- `src/lib/common/json/tokenizer.spl`: `_JSON_TOK_TABLE` lazy module cache.
- `src/lib/common/json/serializer.spl`: single-pass `json_escape_string` and flat output fast paths.
- `src/lib/common/crypto/sha256.spl`: hoisted 64-word `w` schedule and streaming tail buffer.
- `src/lib/common/encoding/utf8.spl`: SIMD cached intrinsics (`rt_text_count_codepoints_cached`,
  `rt_text_is_ascii`, `rt_text_validate_utf8`) and O(1) `text_without_last_codepoint`.

### Lane 4 Optimizations Covered
1. `src/lib/common/crypto/crc32.spl`:
   Lazy module `var` caches (`_CRC32_IEEE_TABLE`, `_CRC32C_TABLE`) guarded by literal-false
   boolean flags (`_CRC32_IEEE_READY`, `_CRC32C_READY`), eliminating per-call 1024-byte table
   allocation in `crc32`, `crc32c`, `crc32_update_portable`, and scalar update helpers.
2. `src/lib/common/crypto/sha256.spl`:
   Lazy module `var` cache (`_SHA256_K_CACHE` / `_SHA256_K_READY`) for the 64-word `_sha256_k`
   round-constant array across `sha256_bytes`, `_sha256_u8_hex_owned`, `_sha256_u8_hex_push`,
   `sha256_stream_v1_new`, and `sha256_hasher_new`.
3. `src/app/compiler_perf/matched_adler32_bytes.spl`:
   Standard zlib `NMAX = 5552` deferred-modulo chunking so `% 65521` executes once per 5552-byte
   chunk instead of twice per byte, verified across edge lengths `0, 1, 5551, 5552, 5553, 16384`
   with `0xFF`-filled buffers and `65536` seeded bytes.
4. `src/app/compiler_perf/matched_json_records.spl`:
   Exact-length pre-sized `[u8]` byte-buffer formatting in `matched_json_records_input`
   (replacing nested string interpolation) and fast inline fixed-token matching + pre-sized
   `rows` output slice in `matched_json_records_parse`.
5. `src/lib/common/text_bytes.spl` and `src/lib/common/encoding/utf8.spl`:
   Length-verified `rt_text_to_bytes` delegation in `text_to_bytes` and `text_to_utf8_bytes`,
   zero-tuple-allocation `utf8_decode_all`, and zero-copy single-pass `utf8_is_valid` with
   strict `< 0` / `> 255` and RFC 3629 rejection.
6. `src/lib/common/json/builder.spl`:
   Chunk-flattened `JsonBuilder` and `JsonArrayBuilder` nesting (`field_object`, `field_array`,
   `field_int_array`, `field_array_raw`, `item_object`) without eager `.build()` copies.

## Operator workflow

Run this spec in interpreter mode:
`SIMPLE_LIB=src bin/simple test test/05_perf/qualification/json_utf8_crypto_perf_spec.spl --mode=interpreter`

Generate the mirrored SPipe manual:
`SIMPLE_LIB=src bin/simple spipe-docgen test/05_perf/qualification/json_utf8_crypto_perf_spec.spl --output doc/06_spec --no-index`

## Examples

### CRC-32 & SHA-256 Cached Tables
```simple
val kat = text_to_bytes("123456789")
expect(crc32(kat)).to_equal(0xCBF43926u32)
expect(crc32c(kat)).to_equal(0xE3069283u32)
expect(sha256_text("abc")).to_equal("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
```

### A09 Adler-32 NMAX=5552 Boundary Checksums
```simple
expect(matched_adler32_bytes(matched_adler32_bytes_input(123, 65536))).to_equal(2201323378)
```

### A10 Fixed-Schema JSON Round-Trip
```simple
val payload = matched_json_records_input(200)
val rows = matched_json_records_parse(payload)
expect(matched_json_records_digest(rows)).to_equal(685713216)
```

### UTF-8 Validation & Nested JsonBuilder
```simple
expect(utf8_is_valid([0xED, 0xA0, 0x80])).to_equal(false)
expect(utf8_is_valid([256])).to_equal(false)
val obj = JsonBuilder.object().field_object("inner", JsonBuilder.object().field_int("x", 1)).build()
expect(obj).to_equal("{{\"inner\": {{\"x\": 1}}}}")
```

## Verification Guidance

- Any change to CRC-32 tables or SHA-256 constants must match Rocksoft and NIST FIPS 180-4 vectors.
- Any change to `matched_adler32_bytes` must match scalar per-byte `% 65521` at `5551, 5552, 5553`.
- Any change to `matched_json_records` must keep exact byte hash (`501801585` at `count=200`) and
  parse digest (`685713216` at `count=200`).
- Any change to `utf8_is_valid` must reject overlongs, surrogates, `> U+10FFFF`, and `< 0` / `> 255`.
- Any change to `JsonBuilder` / `JsonArrayBuilder` must preserve exact byte-for-byte JSON output.
- Any change to `text_to_bytes` / `text_to_utf8_bytes` must preserve embedded NUL and UTF-8 bytes.

## Scenarios

### Lane 4 JSON/UTF-8/Crypto Qualification

#### CRC-32 and SHA-256 lazy table/constant caches

#### preserves CRC-32 IEEE and Castagnoli KAT digests across repeated cached calls

- Verify Rocksoft KAT vectors and repeat-call stability for crc32, crc32c, and portable path
   - Expected: crc32(kat_bytes) equals `0xCBF43926u32`
   - Expected: crc32c(kat_bytes) equals `0xE3069283u32`
   - Expected: crc32_finalize(crc32_update_portable(crc32_init(), kat_bytes)) equals `0xCBF43926u32`
   - Expected: crc32(kat_bytes) equals `0xCBF43926u32`
   - Expected: crc32c(kat_bytes) equals `0xE3069283u32`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-CRC32
step("Verify Rocksoft KAT vectors and repeat-call stability for crc32, crc32c, and portable path")
val kat_bytes = text_to_bytes("123456789")
expect(crc32(kat_bytes)).to_equal(0xCBF43926u32)
expect(crc32c(kat_bytes)).to_equal(0xE3069283u32)
expect(crc32_finalize(crc32_update_portable(crc32_init(), kat_bytes))).to_equal(0xCBF43926u32)

val t0 = rt_time_now_micros()
var i: i64 = 0
while i < 50:
    expect(crc32(kat_bytes)).to_equal(0xCBF43926u32)
    expect(crc32c(kat_bytes)).to_equal(0xE3069283u32)
    i = i + 1
val elapsed_us = rt_time_now_micros() - t0
expect(elapsed_us).to_be_greater_than(0)
```

</details>

#### preserves FIPS 180-4 SHA-256 digests with cached _sha256_k across one-shot and streaming APIs

- Verify empty, abc, and 200-byte multi-block digests on sha256_bytes, sha256_text, and stream hashers
   - Expected: empty_dig.len() equals `32`
   - Expected: empty_dig[0] as i64 equals `0xE3`
   - Expected: empty_dig[31] as i64 equals `0x55`
   - Expected: abc_dig[0] as i64 equals `0xBA`
   - Expected: abc_dig[1] as i64 equals `0x78`
   - Expected: abc_dig[31] as i64 equals `0xAD`
   - Expected: sha256_text("abc") equals `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`
   - Expected: sha256_u8_hex(abc_u8) equals `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`
   - Expected: hasher.finalize() equals `abc_dig`
   - Expected: stream.update(abc_u8) is true
   - Expected: stream.finish_hex() equals `Some("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")`
   - Expected: second_200 equals `first_200`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-SHA256
step("Verify empty, abc, and 200-byte multi-block digests on sha256_bytes, sha256_text, and stream hashers")
val empty_u8: [u8] = []
val empty_dig = sha256_bytes(empty_u8)
expect(empty_dig.len()).to_equal(32)
expect(empty_dig[0] as i64).to_equal(0xE3)
expect(empty_dig[31] as i64).to_equal(0x55)

val abc_u8 = text_to_utf8_bytes("abc")
val abc_dig = sha256_bytes(abc_u8)
expect(abc_dig[0] as i64).to_equal(0xBA)
expect(abc_dig[1] as i64).to_equal(0x78)
expect(abc_dig[31] as i64).to_equal(0xAD)
expect(sha256_text("abc")).to_equal("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
expect(sha256_u8_hex(abc_u8)).to_equal("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")

var hasher = sha256_hasher_new()
hasher.update(abc_u8)
expect(hasher.finalize()).to_equal(abc_dig)

var stream = sha256_stream_v1_new()
expect(stream.update(abc_u8)).to_equal(true)
expect(stream.finish_hex()).to_equal(Some("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))

var block_200: [u8] = [0u8; 200]
var i: i64 = 0
while i < 200:
    block_200[i] = ((i * 31 + 7) % 256) as u8
    i = i + 1
val first_200 = sha256_bytes(block_200)
val second_200 = sha256_bytes(block_200)
expect(second_200).to_equal(first_200)
```

</details>

#### A09 Adler-32 NMAX=5552 deferred-modulo chunking

#### matches exact Adler-32 checksums across all NMAX boundary lengths with 0xFF bytes

- Verify edge lengths 0, 1, 5551, 5552, 5553, and 16384 filled with 0xFF
   - Expected: matched_adler32_bytes(empty_u8) equals `1`
   - Expected: matched_adler32_bytes(make_filled_u8(1, 0xFFu8)) equals `16777472`
   - Expected: matched_adler32_bytes(make_filled_u8(5551, 0xFFu8)) equals `1443076749`
   - Expected: matched_adler32_bytes(make_filled_u8(5552, 0xFFu8)) equals `4052720524`
   - Expected: matched_adler32_bytes(make_filled_u8(5553, 0xFFu8)) equals `2385091723`
   - Expected: matched_adler32_bytes(make_filled_u8(16384, 0xFFu8)) equals `2967061426`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-ADLER32
step("Verify edge lengths 0, 1, 5551, 5552, 5553, and 16384 filled with 0xFF")
val empty_u8: [u8] = []
expect(matched_adler32_bytes(empty_u8)).to_equal(1)
expect(matched_adler32_bytes(make_filled_u8(1, 0xFFu8))).to_equal(16777472)
expect(matched_adler32_bytes(make_filled_u8(5551, 0xFFu8))).to_equal(1443076749)
expect(matched_adler32_bytes(make_filled_u8(5552, 0xFFu8))).to_equal(4052720524)
expect(matched_adler32_bytes(make_filled_u8(5553, 0xFFu8))).to_equal(2385091723)
expect(matched_adler32_bytes(make_filled_u8(16384, 0xFFu8))).to_equal(2967061426)
```

</details>

#### matches 64 KiB seeded Adler-32 checksum

- Checksum 65536 seeded bytes with deferred modulo
   - Expected: csum equals `2201323378`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-ADLER32
step("Checksum 65536 seeded bytes with deferred modulo")
val buf_64k = matched_adler32_bytes_input(123, 65536)
val t0 = rt_time_now_micros()
val csum = matched_adler32_bytes(buf_64k)
val elapsed_us = rt_time_now_micros() - t0
expect(csum).to_equal(2201323378)
expect(elapsed_us).to_be_greater_than(0)
```

</details>

#### A10 fixed-schema JSON generator and parser

#### generates exact bytes across digit and 1000-row block boundaries

- Verify generated output for count 0, 1, 200, 1000, and 1001
   - Expected: matched_json_records_input(0) equals `[91u8, 93u8]`
   - Expected: matched_json_records_input(1) equals `"[{{"id":0,"name":"item_0","val":13,"ok":true}}]".bytes()`
   - Expected: b200.len() equals `9653`
   - Expected: rows200[0] equals `200`
   - Expected: rows200.len() equals `2291`
   - Expected: matched_json_records_digest(rows200) equals `685713216`
   - Expected: rows1000[0] equals `1000`
   - Expected: rows1000[1] equals `0`
   - Expected: rows1001[0] equals `1001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-JSON-RECORDS
step("Verify generated output for count 0, 1, 200, 1000, and 1001")
expect(matched_json_records_input(0)).to_equal([91u8, 93u8])
expect(matched_json_records_input(1)).to_equal("[{{\"id\":0,\"name\":\"item_0\",\"val\":13,\"ok\":true}}]".bytes())

val b200 = matched_json_records_input(200)
expect(b200.len()).to_equal(9653)
val rows200 = matched_json_records_parse(b200)
expect(rows200[0]).to_equal(200)
expect(rows200.len()).to_equal(2291)
expect(matched_json_records_digest(rows200)).to_equal(685713216)

val b1000 = matched_json_records_input(1000)
val rows1000 = matched_json_records_parse(b1000)
expect(rows1000[0]).to_equal(1000)
expect(rows1000[1]).to_equal(0)

val b1001 = matched_json_records_input(1001)
val rows1001 = matched_json_records_parse(b1001)
expect(rows1001[0]).to_equal(1001)
expect(b1001.len()).to_be_greater_than(b1000.len())
```

</details>

#### preserves strict schema rejection and integer bounds

- Verify empty, trailing junk, leading zero, i32 overflow, and key order rejection
   - Expected: matched_json_records_parse(" [ ] ".bytes()) equals `[0]`
   - Expected: matched_json_records_parse("".bytes()) equals `[]`
   - Expected: matched_json_records_parse("[]x".bytes()) equals `[]`
   - Expected: matched_json_records_parse("[{{\"id\":01,\"name\":\"a\",\"val\":0,\"ok\":true}}]".bytes()) equals `[]`
   - Expected: matched_json_records_parse("[{{\"id\":2147483648,\"name\":\"a\",\"val\":0,\"ok\":true}}]".bytes()) equals `[]`
   - Expected: matched_json_records_parse("[{{\"name\":\"a\",\"id\":1,\"val\":0,\"ok\":true}}]".bytes()) equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-JSON-RECORDS
step("Verify empty, trailing junk, leading zero, i32 overflow, and key order rejection")
expect(matched_json_records_parse(" [ ] ".bytes())).to_equal([0])
expect(matched_json_records_parse("".bytes())).to_equal([])
expect(matched_json_records_parse("[]x".bytes())).to_equal([])
expect(matched_json_records_parse("[{{\"id\":01,\"name\":\"a\",\"val\":0,\"ok\":true}}]".bytes())).to_equal([])
expect(matched_json_records_parse("[{{\"id\":2147483648,\"name\":\"a\",\"val\":0,\"ok\":true}}]".bytes())).to_equal([])
expect(matched_json_records_parse("[{{\"name\":\"a\",\"id\":1,\"val\":0,\"ok\":true}}]".bytes())).to_equal([])
```

</details>

#### text_bytes and UTF-8 fast paths

#### preserves exact UTF-8 and NUL bytes in text_to_bytes and text_to_utf8_bytes

- Verify empty, multi-byte UTF-8, and embedded NUL conversions
   - Expected: text_to_bytes("") equals `[]`
   - Expected: text_to_utf8_bytes("") equals `[]`
   - Expected: text_to_bytes(mixed) equals `expected`
   - Expected: text_to_utf8_bytes(mixed) equals `expected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-UTF8
step("Verify empty, multi-byte UTF-8, and embedded NUL conversions")
expect(text_to_bytes("")).to_equal([])
expect(text_to_utf8_bytes("")).to_equal([])
val mixed = "A\0é한😀"
val expected: [u8] = [65u8, 0u8, 0xC3u8, 0xA9u8, 0xEDu8, 0x95u8, 0x9Cu8, 0xF0u8, 0x9Fu8, 0x98u8, 0x80u8]
expect(text_to_bytes(mixed)).to_equal(expected)
expect(text_to_utf8_bytes(mixed)).to_equal(expected)
```

</details>

#### decodes mixed valid and malformed sequences identically to utf8_decode_one

- Compare utf8_decode_all against per-scalar utf8_decode_one on valid and invalid inputs
   - Expected: cps.len() equals `16`
   - Expected: cps[0] equals `0x41`
   - Expected: cps[1] equals `0xE9`
   - Expected: cps[2] equals `0xD55C`
   - Expected: cps[3] equals `0x1F600`
   - Expected: utf8_decode_all(malformed) equals `expected_cps`
   - Expected: text_codepoints("Aé한😀") equals `[0x41, 0xE9, 0xD55C, 0x1F600]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-UTF8
step("Compare utf8_decode_all against per-scalar utf8_decode_one on valid and invalid inputs")
val valid = make_mixed_i64_utf8(40)
val cps = utf8_decode_all(valid)
expect(cps.len()).to_equal(16)
expect(cps[0]).to_equal(0x41)
expect(cps[1]).to_equal(0xE9)
expect(cps[2]).to_equal(0xD55C)
expect(cps[3]).to_equal(0x1F600)

val malformed: [i64] = [-1, 0x80, 0xC0, 0x80, 0xED, 0xA0, 0x80, 0xF4, 0x90, 0x80, 0x80, 0xE2, 0x82, 0x41]
var expected_cps: [i64] = []
var pos: i64 = 0
while pos < malformed.len():
    val one = utf8_decode_one(malformed, pos)
    expected_cps.push(one[0])
    pos = pos + one[1]
expect(utf8_decode_all(malformed)).to_equal(expected_cps)
expect(text_codepoints("Aé한😀")).to_equal([0x41, 0xE9, 0xD55C, 0x1F600])
```

</details>

<details>
<summary>Advanced: validates UTF-8 and rejects overlongs, surrogates, and out-of-range i64 bytes without copy loops</summary>

#### validates UTF-8 and rejects overlongs, surrogates, and out-of-range i64 bytes without copy loops

- Check valid, overlong, surrogate, truncated, and out-of-range i64 inputs in utf8_is_valid
   - Expected: utf8_is_valid([]) is true
   - Expected: valid_2k is true
   - Expected: utf8_is_valid([0xC0, 0x80]) is false
   - Expected: utf8_is_valid([0xE0, 0x80, 0x80]) is false
   - Expected: utf8_is_valid([0xED, 0xA0, 0x80]) is false
   - Expected: utf8_is_valid([0xED, 0xBF, 0xBF]) is false
   - Expected: utf8_is_valid([0xF0, 0x80, 0x80, 0x80]) is false
   - Expected: utf8_is_valid([0xF4, 0x90, 0x80, 0x80]) is false
   - Expected: utf8_is_valid([0xE2, 0x82]) is false
   - Expected: utf8_is_valid([-1]) is false
   - Expected: utf8_is_valid([256]) is false
   - Expected: utf8_is_valid([0xC3, 256]) is false
   - Expected: utf8_is_valid([0xE2, 0x82, -1]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-UTF8
step("Check valid, overlong, surrogate, truncated, and out-of-range i64 inputs in utf8_is_valid")
expect(utf8_is_valid([])).to_equal(true)
val buf_2k = make_mixed_i64_utf8(2000)
val t0 = rt_time_now_micros()
val valid_2k = utf8_is_valid(buf_2k)
val elapsed_us = rt_time_now_micros() - t0
expect(valid_2k).to_equal(true)
expect(elapsed_us).to_be_greater_than(0)

expect(utf8_is_valid([0xC0, 0x80])).to_equal(false)
expect(utf8_is_valid([0xE0, 0x80, 0x80])).to_equal(false)
expect(utf8_is_valid([0xED, 0xA0, 0x80])).to_equal(false)
expect(utf8_is_valid([0xED, 0xBF, 0xBF])).to_equal(false)
expect(utf8_is_valid([0xF0, 0x80, 0x80, 0x80])).to_equal(false)
expect(utf8_is_valid([0xF4, 0x90, 0x80, 0x80])).to_equal(false)
expect(utf8_is_valid([0xE2, 0x82])).to_equal(false)
expect(utf8_is_valid([-1])).to_equal(false)
expect(utf8_is_valid([256])).to_equal(false)
expect(utf8_is_valid([0xC3, 256])).to_equal(false)
expect(utf8_is_valid([0xE2, 0x82, -1])).to_equal(false)
```

</details>


</details>

#### JsonBuilder and JsonArrayBuilder flattened nesting

#### produces identical JSON for empty, flat, array, and deeply nested objects

- Build nested objects and arrays and verify exact serialized JSON output
   - Expected: JsonBuilder.object().build() equals `{{}}`
   - Expected: JsonBuilder.object().build_raw() equals ``
   - Expected: JsonArrayBuilder.new().build() equals `[]`
   - Expected: leaf_standalone equals `{{"idx": 7,"name": "a\\"b","ok": true}}`
   - Expected: root_json equals `expected`
   - Expected: leaf.build() equals `leaf_standalone`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req PERF-Q3C-JSON-BUILDER
step("Build nested objects and arrays and verify exact serialized JSON output")
expect(JsonBuilder.object().build()).to_equal("{{}}")
expect(JsonBuilder.object().build_raw()).to_equal("")
expect(JsonArrayBuilder.new().build()).to_equal("[]")

var leaf = JsonBuilder.object()
    .field_int("idx", 7)
    .field("name", "a\"b")
    .field_bool("ok", true)
val leaf_standalone = leaf.build()
expect(leaf_standalone).to_equal("{{\"idx\": 7,\"name\": \"a\\\"b\",\"ok\": true}}")

var mid = JsonBuilder.object()
    .field_object("leaf", leaf)
    .field_object("empty_obj", JsonBuilder.object())
    .field_array("tags", ["x", "y"])
    .field_int_array("nums", [1, 2, 3])
    .field_array_raw("empty_arr", JsonArrayBuilder.new())
var arr = JsonArrayBuilder.new()
    .item_object(JsonBuilder.object())
    .item_object(leaf)
val root_json = JsonBuilder.object()
    .field_object("mid", mid)
    .field_array_raw("items", arr)
    .build()
val expected = "{{\"mid\": {{\"leaf\": {{\"idx\": 7,\"name\": \"a\\\"b\",\"ok\": true}},\"empty_obj\": {{}},\"tags\": [\"x\",\"y\"],\"nums\": [1,2,3],\"empty_arr\": []}},\"items\": [{{}},{{\"idx\": 7,\"name\": \"a\\\"b\",\"ok\": true}}]}}"
expect(root_json).to_equal(expected)
expect(leaf.build()).to_equal(leaf_standalone)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
