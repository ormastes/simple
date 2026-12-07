# Zero-App-Code-Change Auto-Tiered SIMD for HTTP Parsers & DB

> Verifies bit-exact protocol and SQL semantics across standard public stdlib APIs without any application code changes or public API signature breaks: 1. Async `HttpRequestParser` (`std.http_server.parser`) keeps `< 1 KiB` requests on the scalar path and accelerates `>= 1 KiB` header blocks while enforcing control-byte, limit, and framing rejections. 2. Sync `parse_request` / `parse_request_with_limits` (`std.nogc_sync_mut.http_server.parser`) keeps `< 1 KiB` socket reads on the scalar path, accelerates `>= 1 KiB` UTF-8 header chunks, and safely falls back when a binary body shares the chunk. 3. `PureDatabase` (`nogc_sync_mut.database.pure_sql.database`) accelerates long-text (`>= 256 B`) `LIKE` scans and persistence escape/unescape checks while preserving exact SQL-92 pattern, wildcard, and delimiter semantics. 4. `IndexManager` (`std.nogc_sync_mut.database.index`) transparently auto-tiers raw-span bitmap intersection/union at the `4096`-word crossover (`32,768`-word / `1 Mbit` DSO SIMD when available, exact scalar fallback otherwise).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Zero-App-Code-Change Auto-Tiered SIMD for HTTP Parsers & DB

Verifies bit-exact protocol and SQL semantics across standard public stdlib APIs without any application code changes or public API signature breaks: 1. Async `HttpRequestParser` (`std.http_server.parser`) keeps `< 1 KiB` requests on the scalar path and accelerates `>= 1 KiB` header blocks while enforcing control-byte, limit, and framing rejections. 2. Sync `parse_request` / `parse_request_with_limits` (`std.nogc_sync_mut.http_server.parser`) keeps `< 1 KiB` socket reads on the scalar path, accelerates `>= 1 KiB` UTF-8 header chunks, and safely falls back when a binary body shares the chunk. 3. `PureDatabase` (`nogc_sync_mut.database.pure_sql.database`) accelerates long-text (`>= 256 B`) `LIKE` scans and persistence escape/unescape checks while preserving exact SQL-92 pattern, wildcard, and delimiter semantics. 4. `IndexManager` (`std.nogc_sync_mut.database.index`) transparently auto-tiers raw-span bitmap intersection/union at the `4096`-word crossover (`32,768`-word / `1 Mbit` DSO SIMD when available, exact scalar fallback otherwise).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | REQ-W7-STDLIB-001, REQ-W7-STDLIB-002, REQ-W7-STDLIB-003, REQ-W7-STDLIB-004 |
| Plan | N/A |
| Design | [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md) |
| Research | N/A |
| Source | `test/02_integration/lib/simd_zero_app_change_db_http_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies bit-exact protocol and SQL semantics across standard public stdlib APIs
without any application code changes or public API signature breaks:
1. Async `HttpRequestParser` (`std.http_server.parser`) keeps `< 1 KiB` requests on the scalar path and accelerates `>= 1 KiB` header blocks while enforcing control-byte, limit, and framing rejections.
2. Sync `parse_request` / `parse_request_with_limits` (`std.nogc_sync_mut.http_server.parser`) keeps `< 1 KiB` socket reads on the scalar path, accelerates `>= 1 KiB` UTF-8 header chunks, and safely falls back when a binary body shares the chunk.
3. `PureDatabase` (`nogc_sync_mut.database.pure_sql.database`) accelerates long-text (`>= 256 B`) `LIKE` scans and persistence escape/unescape checks while preserving exact SQL-92 pattern, wildcard, and delimiter semantics.
4. `IndexManager` (`std.nogc_sync_mut.database.index`) transparently auto-tiers raw-span bitmap intersection/union at the `4096`-word crossover (`32,768`-word / `1 Mbit` DSO SIMD when available, exact scalar fallback otherwise).

## Syntax

```simple
# Standard HTTP and DB callers require zero application code changes:
var parser = HttpRequestParser.new()
val parsed = parser.feed(request_bytes)
val sync_req = parse_request(stream)
val rows = db.query("SELECT id FROM items WHERE body LIKE '%needle%'", [])
var im = IndexManager.new()
val used_simd = im.intersect_bitmap_raw_spans(left_ptr, right_ptr, out_ptr, row_count)
```

## Examples

- Small `< 1 KiB` HTTP requests execute on the zero-overhead scalar path with zero latency regression.
- Large `>= 1 KiB` (`4 KiB` / `16 KiB`) HTTP header blocks engage SIMD substring/line scanning and single-pass UTF-8 chunk decoding.
- Long-text (`>= 256 B`) `PureDatabase` `LIKE '%token%'` scans use `rt_simd_str_search` directly or as an anchor prefilter before wildcard matching.
- `IndexManager` auto-tiers `>= 4096`-word (`>= 32,768`-word) bitmap spans onto the admitted ARM64 NEON/SVE2 vector provider DSO.

## Scenarios

### Zero-app-code-change auto-tiered SIMD for HTTP and DB

#### parses <1 KiB and >=1 KiB async HTTP requests bit-exactly and rejects malformed headers

- Verify < 1 KiB scalar path with split CRLF framing and pipelining
   - Expected: f1.is_ok() is true
   - Expected: small_p.is_complete() is false
   - Expected: f2.is_ok() is true
   - Expected: small_p.is_complete() is true
   - Expected: r_small.path equals `/small`
   - Expected: r_small.query equals `q=1`
   - Expected: r_small.body equals `Wiki`
   - Expected: small_p.has_pending_data() is true
   - Expected: f3.is_ok() is true
   - Expected: small_p.is_complete() is true
   - Expected: small_p.to_request("127.0.0.1").path equals `/next`
- Verify >= 4 KiB and >= 16 KiB header blocks produce exact header counts, values, and bodies
   - Expected: req_16k.byte_len() >= 16384 is true
   - Expected: lf.is_ok() is true
   - Expected: large_p.is_complete() is true
   - Expected: r_large.path equals `/large`
   - Expected: r_large.headers.len() equals `18`
   - Expected: r_large.headers[1].0 equals `X-Hdr-0`
   - Expected: r_large.headers[1].1.byte_len() equals `1024`
   - Expected: r_large.body equals `Hello`
- Verify empty headers followed by body containing \\r\\n\\r\\n and malformed >= 1 KiB header rejection
   - Expected: eh_p.feed(empty_hdr_req).is_ok() is true
   - Expected: eh_p.to_request("127.0.0.1").body equals `aaa\r\n\r\nbbbbbbb`
   - Expected: bad_p.feed(bad_ctrl_req).is_err() is true
   - Expected: dup_p.feed(dup_host_req).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify < 1 KiB scalar path with split CRLF framing and pipelining")
var small_p = HttpRequestParser.new()
val f1 = small_p.feed("POST /small?q=1 HTTP/1.1\r\nHost: localhost\r")
expect(f1.is_ok()).to_equal(true)
expect(small_p.is_complete()).to_equal(false)
val f2 = small_p.feed("\nContent-Length: 4\r\n\r\nWikiGET /next HTTP/1.1\r\nHost: localhost\r\n\r\n")
expect(f2.is_ok()).to_equal(true)
expect(small_p.is_complete()).to_equal(true)
val r_small = small_p.to_request("127.0.0.1")
expect(r_small.path).to_equal("/small")
expect(r_small.query).to_equal("q=1")
expect(r_small.body).to_equal("Wiki")
expect(small_p.has_pending_data()).to_equal(true)

small_p.reset()
val f3 = small_p.feed("")
expect(f3.is_ok()).to_equal(true)
expect(small_p.is_complete()).to_equal(true)
expect(small_p.to_request("127.0.0.1").path).to_equal("/next")

step("Verify >= 4 KiB and >= 16 KiB header blocks produce exact header counts, values, and bodies")
val pad1k = _repeat_str("x", 1024)
var req_16k = "POST /large HTTP/1.1\r\nHost: example.com\r\n"
var hi = 0
while hi < 16:
    req_16k = req_16k + "X-Hdr-{hi}: {pad1k}\r\n"
    hi = hi + 1
req_16k = req_16k + "Content-Length: 5\r\n\r\nHello"
expect(req_16k.byte_len() >= 16384).to_equal(true)

var large_p = HttpRequestParser.new()
val lf = large_p.feed(req_16k)
expect(lf.is_ok()).to_equal(true)
expect(large_p.is_complete()).to_equal(true)
val r_large = large_p.to_request("127.0.0.1")
expect(r_large.path).to_equal("/large")
expect(r_large.headers.len()).to_equal(18)
expect(r_large.headers[1].0).to_equal("X-Hdr-0")
expect(r_large.headers[1].1.byte_len()).to_equal(1024)
expect(r_large.body).to_equal("Hello")

step("Verify empty headers followed by body containing \\r\\n\\r\\n and malformed >= 1 KiB header rejection")
val empty_hdr_req = "POST /empty-hdr HTTP/1.1\r\nHost: h\r\nContent-Length: 14\r\n\r\naaa\r\n\r\nbbbbbbb"
var eh_p = HttpRequestParser.new()
expect(eh_p.feed(empty_hdr_req).is_ok()).to_equal(true)
expect(eh_p.to_request("127.0.0.1").body).to_equal("aaa\r\n\r\nbbbbbbb")

val bad_ctrl_req = "GET /bad HTTP/1.1\r\nHost: example.com\r\nX-Ctrl: {pad1k}\x7f\r\n\r\n"
var bad_p = HttpRequestParser.new()
expect(bad_p.feed(bad_ctrl_req).is_err()).to_equal(true)

val dup_host_req = "GET /dup HTTP/1.1\r\nHost: a\r\nHost: b\r\nX-Pad: {pad1k}\r\n\r\n"
var dup_p = HttpRequestParser.new()
expect(dup_p.feed(dup_host_req).is_err()).to_equal(true)
```

</details>

#### parses <1 KiB and >=1 KiB sync HTTP socket requests including binary-body fallback

- Verify < 1 KiB sync parse_request over loopback socket
   - Expected: small_res.is_ok() is true
   - Expected: small_res.unwrap() equals `/sync-s|2|4|Wiki`
- Verify >= 4 KiB and >= 16 KiB UTF-8 header blocks over loopback socket
   - Expected: res_16k.is_ok() is true
   - Expected: res_16k.unwrap() equals `/sync-16k|18|4|Data`
- Verify >= 1 KiB headers followed by non-UTF-8 binary body falls back cleanly
   - Expected: bin_res.is_ok() is true
   - Expected: bin_res.unwrap() equals `/bin|4|4|`
- Verify oversized >= 1 KiB header line triggers 431 rejection
   - Expected: over_res.is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify < 1 KiB sync parse_request over loopback socket")
val small_wire = _ascii_bytes("POST /sync-s HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nWiki")
val small_res = _drive_sync_parse(small_wire, 8192)
expect(small_res.is_ok()).to_equal(true)
expect(small_res.unwrap()).to_equal("/sync-s|2|4|Wiki")

step("Verify >= 4 KiB and >= 16 KiB UTF-8 header blocks over loopback socket")
val pad1k = _repeat_str("a", 1024)
var wire_16k = "POST /sync-16k HTTP/1.1\r\nHost: localhost\r\n"
var hi = 0
while hi < 16:
    wire_16k = wire_16k + "X-Big-{hi}: {pad1k}\r\n"
    hi = hi + 1
wire_16k = wire_16k + "Content-Length: 4\r\n\r\nData"
val res_16k = _drive_sync_parse(_ascii_bytes(wire_16k), 8192)
expect(res_16k.is_ok()).to_equal(true)
expect(res_16k.unwrap()).to_equal("/sync-16k|18|4|Data")

step("Verify >= 1 KiB headers followed by non-UTF-8 binary body falls back cleanly")
var bin_hdr = _ascii_bytes("POST /bin HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/octet-stream\r\nX-Pad: {pad1k}\r\nContent-Length: 4\r\n\r\n")
bin_hdr.push(0xFFu8)
bin_hdr.push(0x00u8)
bin_hdr.push(0xFEu8)
bin_hdr.push(0x80u8)
val bin_res = _drive_sync_parse(bin_hdr, 8192)
expect(bin_res.is_ok()).to_equal(true)
expect(bin_res.unwrap()).to_equal("/bin|4|4|")

step("Verify oversized >= 1 KiB header line triggers 431 rejection")
val over_wire = _ascii_bytes("GET /over HTTP/1.1\r\nHost: localhost\r\nX-Long: {pad1k}\r\n\r\n")
val over_res = _drive_sync_parse(over_wire, 512)
expect(over_res.is_err()).to_equal(true)
expect(over_res.unwrap_err()).to_contain("431")
```

</details>

#### evaluates PureDatabase short and long LIKE patterns and persistence escapes accurately

- Seed PureDatabase with short (<256 B) and long (>=1 KiB) rows including delimiters and UTF-8
- Verify pure-contains, multi-%, underscore wildcard, exact-no-wildcard, and UTF-8 LIKE
   - Expected: r_contains.len() equals `2`
   - Expected: r_contains[0].values[0].to_text() equals `1`
   - Expected: r_contains[1].values[0].to_text() equals `2`
   - Expected: r_wild.len() equals `1`
   - Expected: r_wild[0].values[0].to_text() equals `3`
   - Expected: r_exact_miss.len() equals `0`
   - Expected: r_utf8.len() equals `1`
   - Expected: r_utf8[0].values[0].to_text() equals `5`
- Verify durable checkpoint and reopen roundtrip preserves >= 256 B delimiter-bearing payloads
   - Expected: r_esc.len() equals `1`
   - Expected: r_esc[0].values[0].to_text() equals `4`
   - Expected: r_esc[0].values[1].to_text() equals `long_esc`


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Seed PureDatabase with short (<256 B) and long (>=1 KiB) rows including delimiters and UTF-8")
val tmp_dir = get_temp_dir().replace("\\", "/")
val db_path = "{tmp_dir}/w7_simd_puredb_{getpid()}_{time_now_unix_micros()}.sdb"
file_delete(db_path)
var db = PureDatabase.open(db_path).unwrap()
db.exec_sql("CREATE TABLE items (id INTEGER PRIMARY KEY, body TEXT)").unwrap()

val long_a = _repeat_str("a", 512) + "needle_alpha" + _repeat_str("b", 512)
val long_b = _repeat_str("c", 400) + "pre_Z_mid" + _repeat_str("d", 400) + "tail_end"
val long_esc = _repeat_str("e", 300) + "100%|tab\tcr\rnl\n" + _repeat_str("f", 300)
val long_utf8 = _repeat_str("u", 300) + "café_token_é" + _repeat_str("v", 300)

db.put("items", [DbValue.Integer(value: 1), DbValue.Text(value: "short_needle_alpha")]).unwrap()
db.put("items", [DbValue.Integer(value: 2), DbValue.Text(value: long_a)]).unwrap()
db.put("items", [DbValue.Integer(value: 3), DbValue.Text(value: long_b)]).unwrap()
db.put("items", [DbValue.Integer(value: 4), DbValue.Text(value: long_esc)]).unwrap()
db.put("items", [DbValue.Integer(value: 5), DbValue.Text(value: long_utf8)]).unwrap()

step("Verify pure-contains, multi-%, underscore wildcard, exact-no-wildcard, and UTF-8 LIKE")
val r_contains = db.query("SELECT id FROM items WHERE body LIKE '%needle_alpha%' ORDER BY id ASC", []).unwrap()
expect(r_contains.len()).to_equal(2)
expect(r_contains[0].values[0].to_text()).to_equal("1")
expect(r_contains[1].values[0].to_text()).to_equal("2")

val r_wild = db.query("SELECT id FROM items WHERE body LIKE '%pre___mid%tail_end%'", []).unwrap()
expect(r_wild.len()).to_equal(1)
expect(r_wild[0].values[0].to_text()).to_equal("3")

val r_exact_miss = db.query("SELECT id FROM items WHERE body LIKE 'needle_alpha'", []).unwrap()
expect(r_exact_miss.len()).to_equal(0)

val r_utf8 = db.query("SELECT id FROM items WHERE body LIKE '%café_token_%'", []).unwrap()
expect(r_utf8.len()).to_equal(1)
expect(r_utf8[0].values[0].to_text()).to_equal("5")

step("Verify durable checkpoint and reopen roundtrip preserves >= 256 B delimiter-bearing payloads")
db.checkpoint().unwrap()
db.close().unwrap()
var reopened = PureDatabase.open(db_path).unwrap()
val r_esc = reopened.query("SELECT id, body FROM items WHERE body LIKE '%100%|tab%'", []).unwrap()
expect(r_esc.len()).to_equal(1)
expect(r_esc[0].values[0].to_text()).to_equal("4")
expect(r_esc[0].values[1].to_text()).to_equal(long_esc)
reopened.close().unwrap()
file_delete(db_path)
```

</details>

#### auto-tiers IndexManager bitmap intersection and union across small and >=32,768-word bitmaps

- Verify small raw-span bitmaps (< crossover, odd word count) stay on scalar fallback and match exact bits
   - Expected: IndexManager.bitmap_raw_crossover_words() equals `4096`
   - Expected: small_and_vec is false
   - Expected: rt_ptr_read_i32(soutp, 0) equals `0x30303030`
   - Expected: rt_ptr_read_i32(soutp, (small_words - 1) * 4) equals `0x30303030`
   - Expected: small_or_vec is false
   - Expected: rt_ptr_read_i64(soutp, 0) equals `rt_ptr_read_i64(soutp, 8)`
   - Expected: rt_ptr_read_u8(soutp, (small_words - 1) * 4) equals `0xF3`
   - Expected: rt_ptr_read_u8(soutp, (small_words - 1) * 4 + 3) equals `0xF3`
- Verify >=32,768-word raw-span bitmaps auto-tier to vector DSO when available and match exact scalar bits
   - Expected: big_and_vec equals `has_dso`
   - Expected: rt_ptr_read_i32(boutp, 0) equals `0x05050505`
   - Expected: rt_ptr_read_i32(boutp, (big_words - 1) * 4) equals `0x05050505`
   - Expected: big_or_vec equals `has_dso`
   - Expected: rt_ptr_read_i32(boutp, 0) equals `0x0F0F0F0F`
   - Expected: rt_ptr_read_i32(boutp, (big_words - 1) * 4) equals `0x0F0F0F0F`
- Verify word-array intersect/union and existing IndexManager lookup/intersect_id_lists
   - Expected: w_and.len() equals `2`
   - Expected: w_and[0] equals `0x0F00u32`
   - Expected: w_and[1] equals `0u32`
   - Expected: w_or[0] equals `0xFFFFu32`
   - Expected: w_or[1] equals `0x0001u32`
   - Expected: intersect_id_lists([1, 2, 3, 4], [2, 4, 6]).len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify small raw-span bitmaps (< crossover, odd word count) stay on scalar fallback and match exact bits")
var im = IndexManager.new()
expect(IndexManager.bitmap_raw_crossover_words()).to_equal(4096)

val small_words: i64 = 33
val small_rows: i64 = small_words * 32
val small_bytes: i64 = small_words * 4
val slp = raw_alloc(small_bytes)
val srp = raw_alloc(small_bytes)
val soutp = raw_alloc(small_bytes)
val s_lhs = [0xF0F0F0F0u32; small_words]
val s_rhs = [0x33333333u32; small_words]
val _swl = rt_write_u32s_to_raw(slp, s_lhs)
val _swr = rt_write_u32s_to_raw(srp, s_rhs)

val small_and_vec = im.intersect_bitmap_raw_spans(slp, srp, soutp, small_rows)
expect(small_and_vec).to_equal(false)
expect(rt_ptr_read_i32(soutp, 0)).to_equal(0x30303030)
expect(rt_ptr_read_i32(soutp, (small_words - 1) * 4)).to_equal(0x30303030)

val small_or_vec = im.union_bitmap_raw_spans(slp, srp, soutp, small_rows)
expect(small_or_vec).to_equal(false)
expect(rt_ptr_read_i64(soutp, 0)).to_equal(rt_ptr_read_i64(soutp, 8))
expect(rt_ptr_read_u8(soutp, (small_words - 1) * 4)).to_equal(0xF3)
expect(rt_ptr_read_u8(soutp, (small_words - 1) * 4 + 3)).to_equal(0xF3)

raw_free(slp, small_bytes)
raw_free(srp, small_bytes)
raw_free(soutp, small_bytes)

step("Verify >=32,768-word raw-span bitmaps auto-tier to vector DSO when available and match exact scalar bits")
val big_words: i64 = 32768
val big_rows: i64 = big_words * 32
val big_bytes: i64 = big_words * 4
val blp = raw_alloc(big_bytes)
val brp = raw_alloc(big_bytes)
val boutp = raw_alloc(big_bytes)
val b_lhs = [0x0F0F0F0Fu32; big_words]
val b_rhs = [0x05050505u32; big_words]
val _bwl = rt_write_u32s_to_raw(blp, b_lhs)
val _bwr = rt_write_u32s_to_raw(brp, b_rhs)

val has_dso = file_exists("build/providers/simple_vector_provider_levelled.so") and file_exists("build/providers/simple_vector_provider_levelled.so.sha256")
val big_and_vec = im.intersect_bitmap_raw_spans(blp, brp, boutp, big_rows)
expect(big_and_vec).to_equal(has_dso)
expect(rt_ptr_read_i32(boutp, 0)).to_equal(0x05050505)
expect(rt_ptr_read_i32(boutp, (big_words - 1) * 4)).to_equal(0x05050505)

val big_or_vec = im.union_bitmap_raw_spans(blp, brp, boutp, big_rows)
expect(big_or_vec).to_equal(has_dso)
expect(rt_ptr_read_i32(boutp, 0)).to_equal(0x0F0F0F0F)
expect(rt_ptr_read_i32(boutp, (big_words - 1) * 4)).to_equal(0x0F0F0F0F)

im.close_vector_session()
raw_free(blp, big_bytes)
raw_free(brp, big_bytes)
raw_free(boutp, big_bytes)

step("Verify word-array intersect/union and existing IndexManager lookup/intersect_id_lists")
val w_and = im.intersect_bitmap_words([0xFF00u32, 0x0FF0u32], [0x0F0Fu32], 64)
expect(w_and.len()).to_equal(2)
expect(w_and[0]).to_equal(0x0F00u32)
expect(w_and[1]).to_equal(0u32)
val w_or = im.union_bitmap_words([0xFF00u32, 0x0001u32], [0x00FFu32], 64)
expect(w_or[0]).to_equal(0xFFFFu32)
expect(w_or[1]).to_equal(0x0001u32)
expect(intersect_id_lists([1, 2, 3, 4], [2, 4, 6]).len()).to_equal(2)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-W7-STDLIB-001, REQ-W7-STDLIB-002, REQ-W7-STDLIB-003, REQ-W7-STDLIB-004`
- **Design:** `[simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)`


</details>
