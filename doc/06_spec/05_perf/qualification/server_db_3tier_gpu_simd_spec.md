# Web Server & DB Server 3-Tier Execution Qualification

> Qualifies the three execution tiers (**Bare CPU**, **SIMD Added**, **GPU Offload**) for Simple's Web Server HTTP parser and DB Server (`ProcessingDbCudaExecutor` + `PureDatabase`) on physical NVIDIA GB10 ARM64 hardware: 1. HTTP vector parser CRLF/LF chunk framing, split-CR carry, remainder slicing, and body decode. 2. CUDA `u32` range filter fail-closed range rejection, warm buffer reuse, full per-stage timing breakdown (`ir_prepare_us`, `input_stage_us`, `upload_us`, `kernel_us`, `readback_us`, `oracle_us`, `device_time_us`, `total_us`), zero-mismatch readback receipt, and `StrictRows` selectivity execution. 3. `PureDatabase` transactional OLTP CRUD (`BEGIN`/`COMMIT`), point lookup, update, delete, and durable `checkpoint()` + `file_fsync` persistence.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Web Server & DB Server 3-Tier Execution Qualification

Qualifies the three execution tiers (**Bare CPU**, **SIMD Added**, **GPU Offload**) for Simple's Web Server HTTP parser and DB Server (`ProcessingDbCudaExecutor` + `PureDatabase`) on physical NVIDIA GB10 ARM64 hardware: 1. HTTP vector parser CRLF/LF chunk framing, split-CR carry, remainder slicing, and body decode. 2. CUDA `u32` range filter fail-closed range rejection, warm buffer reuse, full per-stage timing breakdown (`ir_prepare_us`, `input_stage_us`, `upload_us`, `kernel_us`, `readback_us`, `oracle_us`, `device_time_us`, `total_us`), zero-mismatch readback receipt, and `StrictRows` selectivity execution. 3. `PureDatabase` transactional OLTP CRUD (`BEGIN`/`COMMIT`), point lookup, update, delete, and durable `checkpoint()` + `file_fsync` persistence.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | N/A (Carbon lane PERF-Q5E-SERVER-3TIER) |
| Plan | [web_db_server_3tier_carbon_plan_2026-12-07.md](../../../doc/03_plan/app/server/web_db_server_3tier_carbon_plan_2026-12-07.md) |
| Design | [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md) |
| Research | N/A |
| Source | `test/05_perf/qualification/server_db_3tier_gpu_simd_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Qualifies the three execution tiers (**Bare CPU**, **SIMD Added**, **GPU Offload**) for Simple's Web Server HTTP parser and DB Server (`ProcessingDbCudaExecutor` + `PureDatabase`) on physical NVIDIA GB10 ARM64 hardware:
1. HTTP vector parser CRLF/LF chunk framing, split-CR carry, remainder slicing, and body decode.
2. CUDA `u32` range filter fail-closed range rejection, warm buffer reuse, full per-stage timing breakdown (`ir_prepare_us`, `input_stage_us`, `upload_us`, `kernel_us`, `readback_us`, `oracle_us`, `device_time_us`, `total_us`), zero-mismatch readback receipt, and `StrictRows` selectivity execution.
3. `PureDatabase` transactional OLTP CRUD (`BEGIN`/`COMMIT`), point lookup, update, delete, and durable `checkpoint()` + `file_fsync` persistence.

## Syntax

```simple
val result = processing_db_filter_u32_execute_cuda_with_executor(executor, ir)
expect(result.receipt.mismatch_count).to_equal(0)
expect(result.device_time_us).to_equal(result.upload_us + result.kernel_us + result.readback_us)
```

## Scenarios

### Web Server & DB Server 3-Tier Qualification

#### verifies HTTP vector parser CRLF framing, split carry, and zero-copy remainder

- Verify split CR/LF carry across HTTP read chunks
   - Expected: first.complete is false
   - Expected: first.error equals ``
   - Expected: bytes_to_text(first.bytes) equals `GET /health HTTP/1.1\r`
   - Expected: second.complete is true
   - Expected: second.line_ending_crlf is true
   - Expected: bytes_to_text(second.bytes) equals `GET /health HTTP/1.1\r\n`
   - Expected: bytes_to_text(remainder) equals `Host: localhost\r\n\r\n`
   - Expected: body_res.unwrap() equals `ok`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5E-001
step("Verify split CR/LF carry across HTTP read chunks")
val first_chunk = text_to_bytes("GET /health HTTP/1.1\r")
val first = http_vector_line_chunk_advance_v1([], first_chunk, 0, -1, -1)
expect(first.complete).to_equal(false)
expect(first.error).to_equal("")
expect(bytes_to_text(first.bytes)).to_equal("GET /health HTTP/1.1\r")

val second_chunk = text_to_bytes("\nHost: localhost\r\n\r\n")
val second = http_vector_line_chunk_advance_v1(first.bytes, second_chunk, 0, 0, -1)
expect(second.complete).to_equal(true)
expect(second.line_ending_crlf).to_equal(true)
expect(bytes_to_text(second.bytes)).to_equal("GET /health HTTP/1.1\r\n")

val remainder = http_vector_chunk_remainder_v1(second_chunk, second.cursor)
expect(bytes_to_text(remainder)).to_equal("Host: localhost\r\n\r\n")

val body_res = http_vector_request_body_v1(text_to_bytes("ok"), [("Content-Type", "text/plain")])
expect(body_res.unwrap()).to_equal("ok")
```

</details>

#### verifies DB CUDA u32 filter timing breakdown, device reuse, and StrictRows selectivity

- Reject malformed range IR before allocating CUDA buffers
   - Expected: rejected.completed is false
   - Expected: rejected.submitted is false
   - Expected: rejected.reason equals `db-filter-range-invalid`
   - Expected: executor.device_input equals `0`
- Execute warm CUDA Hybrid and StrictRows u32 filter and check timing breakdown
   - Expected: warmup.completed is true
   - Expected: hyb.completed is true
   - Expected: hyb.receipt.mismatch_count equals `0`
   - Expected: hyb.receipt.actual_checksum equals `hyb.receipt.expected_checksum`
   - Expected: hyb.device_identity > 0 is true
   - Expected: hyb.device_time_us equals `hyb.upload_us + hyb.kernel_us + hyb.readback_us`
   - Expected: hyb.total_us >= hyb.device_time_us is true
   - Expected: executor.device_input equals `stable_in`
   - Expected: executor.device_output equals `stable_out`
   - Expected: hyb.row_ids equals `expected_rows`
   - Expected: strict.completed is true
   - Expected: strict.receipt.mismatch_count equals `0`
   - Expected: strict.row_ids.len() equals `80`
   - Expected: strict.device_time_us equals `strict.upload_us + strict.kernel_us + strict.readback_us`
- Reuse staged resident raw u32 column with zero re-upload and bulk raw readback
   - Expected: resident.valid is true
   - Expected: res_strict.completed is true
   - Expected: res_strict.input_stage_us equals `0`
   - Expected: res_strict.upload_us equals `0`
   - Expected: res_strict.scan_upload_bytes equals `0u64`
   - Expected: res_strict.row_ids.len() equals `80`
   - Expected: res_raw.completed is true
   - Expected: res_raw.input_stage_us equals `0`
   - Expected: res_raw.upload_us equals `0`
   - Expected: res_raw.oracle_us equals `0`
   - Expected: res_raw.match_count equals `4096`
   - Expected: raw_read_i32(res_raw.raw_row_ids_ptr, 0) equals `256i32`
   - Expected: res_bit.completed is true
   - Expected: res_bit.bitmask_words equals `256`
   - Expected: raw_read_i32(res_bit.raw_bitmask_ptr, 0).to_u32() equals `0u32`
   - Expected: raw_read_i32(res_bit.raw_bitmask_ptr, 32).to_u32() equals `0xffffffffu32`
   - Expected: executor.release_resident_column(resident) is true
   - Expected: executor.shutdown() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 60 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5E-002
step("Reject malformed range IR before allocating CUDA buffers")
var executor = ProcessingDbCudaExecutor.create()
val bad_ir = processing_ir_db_filter_u32([1u32, 2u32, 3u32], 10u32, 5u32)
val rejected = processing_db_filter_u32_execute_cuda_with_executor(executor, bad_ir)
expect(rejected.completed).to_equal(false)
expect(rejected.submitted).to_equal(false)
expect(rejected.reason).to_equal("db-filter-range-invalid")
expect(executor.device_input).to_equal(0)

step("Execute warm CUDA Hybrid and StrictRows u32 filter and check timing breakdown")
val values = _sample_u32_column(8192)
val ir = processing_ir_db_filter_u32(values, 256u32, 767u32)
val warmup = processing_db_filter_u32_execute_cuda_with_executor(executor, ir)
expect(warmup.completed).to_equal(true)
val stable_in = executor.device_input
val stable_out = executor.device_output

val hyb = processing_db_filter_u32_execute_cuda_with_executor(executor, ir)
expect(hyb.completed).to_equal(true)
expect(hyb.receipt.mismatch_count).to_equal(0)
expect(hyb.receipt.actual_checksum).to_equal(hyb.receipt.expected_checksum)
expect(hyb.device_identity > 0).to_equal(true)
expect(hyb.device_time_us).to_equal(hyb.upload_us + hyb.kernel_us + hyb.readback_us)
expect(hyb.total_us >= hyb.device_time_us).to_equal(true)
expect(executor.device_input).to_equal(stable_in)
expect(executor.device_output).to_equal(stable_out)

val expected_rows = processing_db_filter_u32_row_ids(ir, processing_db_filter_u32_cpu_mask(ir))
expect(hyb.row_ids).to_equal(expected_rows)

val strict = executor.execute_strict_rows(processing_ir_db_filter_u32(values, 0u32, 9u32))
expect(strict.completed).to_equal(true)
expect(strict.receipt.mismatch_count).to_equal(0)
expect(strict.row_ids.len()).to_equal(80)
expect(strict.device_time_us).to_equal(strict.upload_us + strict.kernel_us + strict.readback_us)

step("Reuse staged resident raw u32 column with zero re-upload and bulk raw readback")
val resident = executor.stage_resident_column(values).unwrap()
expect(resident.valid).to_equal(true)
val res_strict = executor.execute_resident_strict_rows(resident, 0u32, 9u32)
expect(res_strict.completed).to_equal(true)
expect(res_strict.input_stage_us).to_equal(0)
expect(res_strict.upload_us).to_equal(0)
expect(res_strict.scan_upload_bytes).to_equal(0u64)
expect(res_strict.row_ids.len()).to_equal(80)
val res_raw = executor.execute_resident_raw_rows(resident, 256u32, 767u32)
expect(res_raw.completed).to_equal(true)
expect(res_raw.input_stage_us).to_equal(0)
expect(res_raw.upload_us).to_equal(0)
expect(res_raw.oracle_us).to_equal(0)
expect(res_raw.match_count).to_equal(4096)
expect(raw_read_i32(res_raw.raw_row_ids_ptr, 0)).to_equal(256i32)
val res_bit = executor.execute_resident_raw_bitmask(resident, 256u32, 767u32)
expect(res_bit.completed).to_equal(true)
expect(res_bit.bitmask_words).to_equal(256)
expect(raw_read_i32(res_bit.raw_bitmask_ptr, 0).to_u32()).to_equal(0u32)
expect(raw_read_i32(res_bit.raw_bitmask_ptr, 32).to_u32()).to_equal(0xffffffffu32)
expect(executor.release_resident_column(resident)).to_equal(true)
expect(executor.shutdown()).to_equal(true)
```

</details>

#### verifies PureDatabase OLTP CRUD and durable checkpoint fsync persistence

- Run transactional inserts, lookup, update, delete, and durable fsync
   - Expected: file_fsync(db_path) is true
   - Expected: file_size(db_path) > 0 is true
   - Expected: got.is_some() is true
   - Expected: updated.len() equals `1`
   - Expected: updated[0].values[0].to_text() equals `777`
   - Expected: after_del.is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5E-003
step("Run transactional inserts, lookup, update, delete, and durable fsync")
val db_path = "/tmp/server_db_3tier_qual.db"
file_delete(db_path)
var db = PureDatabase.open_deferred(db_path).unwrap()
db.exec_sql("CREATE TABLE bench (id INTEGER PRIMARY KEY, name TEXT, score INTEGER)").unwrap()
db.exec_sql("BEGIN").unwrap()
var i: i64 = 0
while i < 16:
    db.put("bench", [DbValue.Integer(value: i), DbValue.Text(value: "row_" + i.to_text()), DbValue.Integer(value: i * 10)]).unwrap()
    i = i + 1
db.exec_sql("COMMIT").unwrap()
db.checkpoint().unwrap()
expect(file_fsync(db_path)).to_equal(true)
expect(file_size(db_path) > 0).to_equal(true)

val got = db.get("bench", "id", DbValue.Integer(value: 7)).unwrap()
expect(got.is_some()).to_equal(true)
db.update_value_by_key("bench", "id", DbValue.Integer(value: 7), "score", DbValue.Integer(value: 777)).unwrap()
val updated = db.query("SELECT score FROM bench WHERE id = 7", []).unwrap()
expect(updated.len()).to_equal(1)
expect(updated[0].values[0].to_text()).to_equal("777")
db.delete_by_key("bench", "id", DbValue.Integer(value: 7)).unwrap()
val after_del = db.get("bench", "id", DbValue.Integer(value: 7)).unwrap()
expect(after_del.is_none()).to_equal(true)
file_delete(db_path)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `N/A (Carbon lane PERF-Q5E-SERVER-3TIER)`
- **Plan:** `[web_db_server_3tier_carbon_plan_2026-12-07.md](../../../doc/03_plan/app/server/web_db_server_3tier_carbon_plan_2026-12-07.md)`
- **Design:** `[simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)`


</details>
