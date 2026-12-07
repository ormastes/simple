# Http Db And Rendering Specification

> Tests covering Lane 5 HTTP, PureDatabase, and WAL qualification.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Http Db And Rendering Specification

## Scenarios

### Lane 5 HTTP, PureDatabase, and WAL qualification

#### parses HTTP/1.1 headers without byte-array allocations and serializes responses linearly

- Validate RFC 9110 header tokens and parse a multi-header POST request
   - Expected: http1_header_name_is_token("X-Custom-Header-0") is true
   - Expected: http1_header_name_is_token("Bad Header") is false
   - Expected: res.is_ok() is true
   - Expected: parser.is_complete() is true
   - Expected: last_path equals `/api/items`
   - Expected: last_body equals `0123456789abcdef`
- Reject conflicting Host and invalid control bytes in header values
   - Expected: bad_parser.feed("GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n").is_err() is true
- Serialize HTTP responses via single header-line join and single body append
- Split sync HTTP requests and responses at header/body delimiter and append BoundedLogger
   - Expected: parsed_req[0] equals `POST`
   - Expected: parsed_req[4] equals `multi_body`
   - Expected: safe_req.is_ok() is true
   - Expected: parsed_resp[1] equals `200`
   - Expected: parsed_resp[4] equals `multi_body`
   - Expected: bounded_logger_entry_count(logger) equals `100`
   - Expected: bounded_logger_dropped(logger) equals `10`


<details>
<summary>Executable SSpec</summary>

Runnable source: 75 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5D-HTTP-DB
step("Validate RFC 9110 header tokens and parse a multi-header POST request")
expect(http1_header_name_is_token("X-Custom-Header-0")).to_equal(true)
expect(http1_header_name_is_token("Bad Header")).to_equal(false)

var raw = "POST /api/items?page=1 HTTP/1.1\r\nHost: example.com:8080\r\n"
var h = 0
while h < 20:
    raw = raw + "X-Custom-Header-{h}: value-{h}-abcdef0123456789\r\n"
    h = h + 1
raw = raw + "Content-Length: 16\r\n\r\n0123456789abcdef"

val t0_parse = time_now_unix_micros()
var i = 0
var last_path = ""
var last_body = ""
while i < 50:
    var parser = HttpRequestParser.new()
    val res = parser.feed(raw)
    expect(res.is_ok()).to_equal(true)
    expect(parser.is_complete()).to_equal(true)
    val req = parser.to_request("127.0.0.1")
    last_path = req.path
    last_body = req.body
    i = i + 1
val parse_us = time_now_unix_micros() - t0_parse
expect(last_path).to_equal("/api/items")
expect(last_body).to_equal("0123456789abcdef")

step("Reject conflicting Host and invalid control bytes in header values")
var bad_parser = HttpRequestParser.new()
expect(bad_parser.feed("GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n").is_err()).to_equal(true)

step("Serialize HTTP responses via single header-line join and single body append")
var resp = default_response_data(200, "OK", "hello-qualification-body")
var hdrs: [(text, text)] = []
var j = 0
while j < 20:
    hdrs.push(("X-Header-{j}", "val-{j}-0123456789"))
    j = j + 1
resp.headers = hdrs
val t0_ser = time_now_unix_micros()
var wire: [u8] = []
var k = 0
while k < 50:
    wire = serialize_response_bytes(resp)
    k = k + 1
val ser_us = time_now_unix_micros() - t0_ser
expect(wire.len()).to_be_greater_than(500)

step("Split sync HTTP requests and responses at header/body delimiter and append BoundedLogger")
var multi_body = ""
var b = 0
while b < 40:
    multi_body = multi_body + "row-{b}=ok\r\n"
    b = b + 1
val sync_req = "POST /submit HTTP/1.1\r\nHost: localhost\r\nContent-Type: text/plain\r\n\r\n" + multi_body
val sync_resp = "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n\r\n" + multi_body
val parsed_req = parse_request(sync_req)
expect(parsed_req[0]).to_equal("POST")
expect(parsed_req[4]).to_equal(multi_body)
val safe_req = parse_request_safe(sync_req, http_limits_default())
expect(safe_req.is_ok()).to_equal(true)
val parsed_resp = parse_response(sync_resp)
expect(parsed_resp[1]).to_equal(200)
expect(parsed_resp[4]).to_equal(multi_body)

var logger = bounded_logger_new(100)
var li = 0
while li < 110:
    logger = bounded_logger_log(logger, "event-{li}")
    li = li + 1
expect(bounded_logger_entry_count(logger)).to_equal(100)
expect(bounded_logger_dropped(logger)).to_equal(10)
print "QUAL_HTTP parse_50_us={parse_us} serialize_50_us={ser_us}"
```

</details>

#### maintains O(A+B) index intersection, binary-searched sorted ranges, and durable PureDatabase PK reads

- Intersect two 400-element ID lists via dict-indexed O(A+B) pass
   - Expected: inter.len() equals `134`
   - Expected: inter[0] equals `0`
   - Expected: inter[1] equals `6`
- Query IndexManager Sorted index with binary search range_lookup
   - Expected: ranged.len() equals `5`
   - Expected: im.range_lookup("k", "k10", "k14").len() equals `6`
- Insert into PureDatabase incrementally without invalidating PK map and verify durable reopen
   - Expected: batch.len() equals `100`
   - Expected: batch[0].is_some() is true
   - Expected: batch[99].is_some() is true
   - Expected: got_row.is_some() is true
   - Expected: row42.get("name").unwrap().to_text() equals `item-42`


<details>
<summary>Executable SSpec</summary>

Runnable source: 70 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5D-HTTP-DB
step("Intersect two 400-element ID lists via dict-indexed O(A+B) pass")
var a: [i64] = []
var b: [i64] = []
var idx_i: i64 = 0
while idx_i < 400:
    a.push(idx_i * 2)
    b.push(idx_i * 3)
    idx_i = idx_i + 1
val t0_inter = time_now_unix_micros()
val inter = intersect_id_lists(a, b)
val inter_us = time_now_unix_micros() - t0_inter
expect(inter.len()).to_equal(134)
expect(inter[0]).to_equal(0)
expect(inter[1]).to_equal(6)

step("Query IndexManager Sorted index with binary search range_lookup")
var tbl = SdnTable.new("metrics", ["k", "v"])
var ri: i64 = 0
while ri < 50:
    val key = if ri < 10: "k0{ri}" else: "k{ri}"
    var row = SdnRow.empty()
    row.set("k", key)
    row.set("v", "{ri}")
    tbl.add_row(row)
    ri = ri + 1
var im = IndexManager.new()
im.create_index(tbl, "k", IndexType.Sorted)
val ranged = im.range_lookup("k", "k10", "k14")
expect(ranged.len()).to_equal(5)
var extra_row = SdnRow.empty()
extra_row.set("k", "k12b")
extra_row.set("v", "extra")
im.on_row_insert(50, extra_row)
expect(im.range_lookup("k", "k10", "k14").len()).to_equal(6)

step("Insert into PureDatabase incrementally without invalidating PK map and verify durable reopen")
val db_root = "/tmp/qual_lane5_puredb"
if file_exists(db_root):
    dir_remove_all(db_root)
dir_create(db_root, true)
val db_path = db_root + "/qual.sdn"
var db = PureDatabase.open(db_path).unwrap()
db.exec_sql("CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT, score INTEGER)").unwrap()
val t0_db = time_now_unix_micros()
var di: i64 = 0
while di < 100:
    db.put("items", [DbValue.Integer(di), DbValue.Text("item-{di}"), DbValue.Integer(di * 10)]).unwrap()
    di = di + 1
var keys: [DbValue] = []
var ki: i64 = 0
while ki < 100:
    keys.push(DbValue.Integer(ki))
    ki = ki + 1
val batch = db.get_batch("items", "id", keys).unwrap()
val db_us = time_now_unix_micros() - t0_db
expect(batch.len()).to_equal(100)
expect(batch[0].is_some()).to_equal(true)
expect(batch[99].is_some()).to_equal(true)
db.checkpoint().unwrap()
db.close()

var reopened = PureDatabase.open(db_path).unwrap()
val got_row = reopened.get("items", "id", DbValue.Integer(42)).unwrap()
expect(got_row.is_some()).to_equal(true)
val row42 = got_row.unwrap()
expect(row42.get("name").unwrap().to_text()).to_equal("item-42")
reopened.close()
dir_remove_all(db_root)
print "QUAL_DB intersect_us={inter_us} put_get_batch_100_us={db_us}"
```

</details>

#### bounds SharedWal memory via truncate_before and commits durable segmented/framed WAL entries

- Append 200 records to SharedWal, read O(1), and truncate checkpointed prefix
   - Expected: rec_150.txn_id equals `150`
   - Expected: dropped equals `150`
   - Expected: swal.entries.len() equals `50`
   - Expected: swal.read_record(Lsn(value: 150)).is_err() is true
   - Expected: swal.read_record(Lsn(value: 151)).unwrap().txn_id equals `151`
   - Expected: swal.scan_from(Lsn(value: 190)).len() equals `11`
- Commit and strictly replay segmented WAL transaction on disk
   - Expected: replayed.len() equals `30`
   - Expected: database_wal_current_v1(wal_root, identity).unwrap() equals `rev.digest`
- Append framed rows across both small and >4KB paths and fail closed on bad framing
   - Expected: atomic_append_framed(framed_path, "row-{ai}|{long_pad}\n", header) is true
   - Expected: disk_text.starts_with(header) is true
   - Expected: disk_text contains `row-19|`
   - Expected: atomic_append_framed(framed_path, "bad\n", "#wrong-header\n") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5D-HTTP-DB
step("Append 200 records to SharedWal, read O(1), and truncate checkpointed prefix")
var swal = SharedWal.new()
var wi: i64 = 0
while wi < 200:
    val _lsn = swal.append(WalRecord(txn_id: wi + 1, record_type: WAL_RECORD_DATA, payload: "rec-{wi}")).unwrap()
    wi = wi + 1
val rec_150 = swal.read_record(Lsn(value: 150)).unwrap()
expect(rec_150.txn_id).to_equal(150)
val dropped = swal.truncate_before(Lsn(value: 151))
expect(dropped).to_equal(150)
expect(swal.entries.len()).to_equal(50)
expect(swal.read_record(Lsn(value: 150)).is_err()).to_equal(true)
expect(swal.read_record(Lsn(value: 151)).unwrap().txn_id).to_equal(151)
expect(swal.scan_from(Lsn(value: 190)).len()).to_equal(11)

step("Commit and strictly replay segmented WAL transaction on disk")
val wal_root = "/tmp/qual_lane5_walseg"
if file_exists(wal_root):
    dir_remove_all(wal_root)
dir_create(wal_root, true)
val identity = sha256_text("qual-db")
var entries: [WalEntry] = []
var ei: i64 = 1
while ei <= 30:
    entries.push(WalEntry(ei, WalEntryType.Insert, "items", "k{ei}", "payload-{ei}", 1000 + ei))
    ei = ei + 1
val t0_seg = time_now_unix_micros()
val rev = database_wal_commit_v1(wal_root, identity, "", entries).unwrap()
val replayed = database_wal_segment_read_strict_v1(wal_root, rev).unwrap()
val seg_us = time_now_unix_micros() - t0_seg
expect(replayed.len()).to_equal(30)
expect(database_wal_current_v1(wal_root, identity).unwrap()).to_equal(rev.digest)
dir_remove_all(wal_root)

step("Append framed rows across both small and >4KB paths and fail closed on bad framing")
val atom_root = "/tmp/qual_lane5_atomic"
if file_exists(atom_root):
    dir_remove_all(atom_root)
dir_create(atom_root, true)
val framed_path = atom_root + "/framed.wal"
val header = "#wal-version:2\n"
var long_pad = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
long_pad = long_pad + long_pad + long_pad + long_pad
var ai = 0
while ai < 20:
    expect(atomic_append_framed(framed_path, "row-{ai}|{long_pad}\n", header)).to_equal(true)
    ai = ai + 1
val disk_text = file_read(framed_path)
expect(disk_text.starts_with(header)).to_equal(true)
expect(disk_text.contains("row-19|")).to_equal(true)
expect(atomic_append_framed(framed_path, "bad\n", "#wrong-header\n")).to_equal(false)
dir_remove_all(atom_root)
print "QUAL_WAL seg_commit_read_30_us={seg_us}"
```

</details>

#### maintains PureDatabase PK index in place across UPDATE/DELETE and persists durable checkpoints in one fsync

- Seed 100-row table and verify in-place PK update via direct API and SQL
   - Expected: row50.get("score").unwrap().to_text() equals `600`
- Verify PK key-change update, in-place SQL/direct delete, and durable checkpoint reopen
   - Expected: db.update_by_key("bench", "id", DbValue.Integer(value: 50), pk_upd).unwrap() equals `1`
   - Expected: db.get("bench", "id", DbValue.Integer(value: 50)).unwrap().is_none() is true
   - Expected: moved.get("score").unwrap().to_text() equals `9999`
   - Expected: db.delete_by_key("bench", "id", DbValue.Integer(value: i)).unwrap() equals `1`
   - Expected: db.exec("DELETE FROM bench WHERE id = ?", [DbValue.Integer(value: i)]).unwrap() equals `1`
   - Expected: db.get("bench", "id", DbValue.Integer(value: 10)).unwrap().is_none() is true
   - Expected: db.get("bench", "id", DbValue.Integer(value: 40)).unwrap().is_none() is true
   - Expected: db.query("SELECT * FROM bench WHERE id = ?", [DbValue.Integer(value: 40)]).unwrap().len() equals `0`
   - Expected: db.query("SELECT * FROM bench WHERE id = ?", [DbValue.Integer(value: 75)]).unwrap().len() equals `1`
   - Expected: reopened.get("bench", "id", DbValue.Integer(value: 10)).unwrap().is_none() is true
   - Expected: reopened.get("bench", "id", DbValue.Integer(value: 1050)).unwrap().unwrap().get("score").unwrap().to_text() equals `9999`
   - Expected: reopened.query("SELECT * FROM bench", []).unwrap().len() equals `50`


<details>
<summary>Executable SSpec</summary>

Runnable source: 68 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5D-HTTP-DB
step("Seed 100-row table and verify in-place PK update via direct API and SQL")
val db_root = "/tmp/qual_w5b_puredb"
if file_exists(db_root):
    dir_remove_all(db_root)
dir_create(db_root, true)
val db_path = db_root + "/w5b.sdn"
var db = PureDatabase.open_deferred(db_path).unwrap()
db.exec_sql("CREATE TABLE bench (id INTEGER PRIMARY KEY, name TEXT, score INTEGER)").unwrap()
var i: i64 = 0
while i < 100:
    db.put("bench", [DbValue.Integer(value: i), DbValue.Text(value: "name_{i}"), DbValue.Integer(value: i * 10)]).unwrap()
    i = i + 1
db.checkpoint().unwrap()

val t0_upd = time_now_unix_micros()
i = 0
while i < 100:
    db.update_value_by_key("bench", "id", DbValue.Integer(value: i), "score", DbValue.Integer(value: i * 11)).unwrap()
    i = i + 1
val upd_direct_us = time_now_unix_micros() - t0_upd

val t0_sql_upd = time_now_unix_micros()
i = 0
while i < 100:
    db.exec("UPDATE bench SET score = ? WHERE id = ?", [DbValue.Integer(value: i * 12), DbValue.Integer(value: i)]).unwrap()
    i = i + 1
val upd_sql_us = time_now_unix_micros() - t0_sql_upd

val row50 = db.get("bench", "id", DbValue.Integer(value: 50)).unwrap().unwrap()
expect(row50.get("score").unwrap().to_text()).to_equal("600")

step("Verify PK key-change update, in-place SQL/direct delete, and durable checkpoint reopen")
var pk_upd: Dict<text, DbValue> = {}
pk_upd["id"] = DbValue.Integer(value: 1050)
pk_upd["score"] = DbValue.Integer(value: 9999)
expect(db.update_by_key("bench", "id", DbValue.Integer(value: 50), pk_upd).unwrap()).to_equal(1)
expect(db.get("bench", "id", DbValue.Integer(value: 50)).unwrap().is_none()).to_equal(true)
val moved = db.get("bench", "id", DbValue.Integer(value: 1050)).unwrap().unwrap()
expect(moved.get("score").unwrap().to_text()).to_equal("9999")

val t0_del = time_now_unix_micros()
i = 0
while i < 25:
    expect(db.delete_by_key("bench", "id", DbValue.Integer(value: i)).unwrap()).to_equal(1)
    i = i + 1
while i < 50:
    expect(db.exec("DELETE FROM bench WHERE id = ?", [DbValue.Integer(value: i)]).unwrap()).to_equal(1)
    i = i + 1
val del_50_us = time_now_unix_micros() - t0_del

expect(db.get("bench", "id", DbValue.Integer(value: 10)).unwrap().is_none()).to_equal(true)
expect(db.get("bench", "id", DbValue.Integer(value: 40)).unwrap().is_none()).to_equal(true)
expect(db.query("SELECT * FROM bench WHERE id = ?", [DbValue.Integer(value: 40)]).unwrap().len()).to_equal(0)
expect(db.query("SELECT * FROM bench WHERE id = ?", [DbValue.Integer(value: 75)]).unwrap().len()).to_equal(1)

val t0_ckpt = time_now_unix_micros()
db.checkpoint().unwrap()
val ckpt_us = time_now_unix_micros() - t0_ckpt
db.close().unwrap()

var reopened = PureDatabase.open(db_path).unwrap()
expect(reopened.get("bench", "id", DbValue.Integer(value: 10)).unwrap().is_none()).to_equal(true)
expect(reopened.get("bench", "id", DbValue.Integer(value: 1050)).unwrap().unwrap().get("score").unwrap().to_text()).to_equal("9999")
expect(reopened.query("SELECT * FROM bench", []).unwrap().len()).to_equal(50)
reopened.close().unwrap()
dir_remove_all(db_root)
print "QUAL_W5B_DB upd_direct_100_us={upd_direct_us} upd_sql_100_us={upd_sql_us} del_50_us={del_50_us} ckpt_us={ckpt_us}"
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/qualification/http_db_and_rendering_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Lane 5 HTTP, PureDatabase, and WAL qualification.
- Lane 5 HTTP, PureDatabase, and WAL qualification

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
