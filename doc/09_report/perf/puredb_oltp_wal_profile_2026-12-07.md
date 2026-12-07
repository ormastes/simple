# PureDatabase In-Place PK Cache Maintenance & Single-`fsync` WAL/Checkpoint Profile — 2026-12-07

**Lane:** `PERF-W5B-PUREDB-PK-WAL`  
**Branch:** `work/perf-w5b-puredb-pk-wal-20261207` (base `origin/release/1.0.0` @ `df3c02f05a6`)  
**Host Hardware:** Linux `aarch64`, **SQLite Opponent:** `/usr/bin/sqlite3` (`3.45.1`, paired Python `sqlite3` `3.45.1` on identical host)  
**SPipe Spec:** [http_db_and_rendering_spec.spl](../../../test/05_perf/qualification/http_db_and_rendering_spec.spl)  
**Driver:** [db_crud_compare_driver.spl](../../../test/05_perf/bench/db_crud_compare_driver.spl)  

---

## 1. Root Causes Diagnosed on `origin/release/1.0.0`

1. **PK Cache Invalidation on `UPDATE` & `DELETE` (`O(N^2)` Rebuild):**
   - `_do_update` (SQL PK fast path), `update_by_key` (MVCC path), `_do_delete` (SQL PK fast path), and `delete_by_key` (MVCC path) all updated `_tbl_pk_map[ti]` / `_pk_flat` in place and then immediately set `self._tbl_pk_dirty[ti] = true`, forcing `_ensure_pk_map(ti)` to scan every tuple in the table on the next lookup/update/delete.
   - `checkpoint()` also unconditionally cleared `self._pk_flat = {}` and set `self._tbl_pk_dirty[avi] = true` for all tables even when row indices had not changed.
   - `update_by_key`, `_do_update`, `delete_by_key`, `_do_delete`, and `_do_insert_or_replace` called `MvccTable.delete_matching(tid, old_data)` (`O(N)` tuple scan) even when the exact tuple index `tidx` was already known.
   - `update_value_by_key` performed a linear column scan (`_find_idx`), called `_ensure_mvcc_sync(ti)`, and re-serialized `_serialize_row(row)` on every update even when `all_vis` / `use_typed` was active.
   - `exec()` only had a 1-parameter `UPDATE ... SET col = lit WHERE id = ?` fast path and fell back to full `sql_parse` for 2-parameter `UPDATE ... SET col = ? WHERE id = ?`, while running `_parse_txn_command(sql)` (`.trim().to_upper()`) and `.split(" ")` even on parameterized queries.

2. **Duplicate PK Index Maintenance & `insert_100` Overhead:**
   - Every `put()`, `_do_insert()`, `update_*`, and `delete_*` maintained two parallel dictionaries (`_tbl_pk_map[ti]` keyed by `pk_txt` AND `_pk_flat` keyed by `"{ti}:" + pk_txt` via string interpolation), doubling hash inserts and allocations.
   - `_do_insert()` unconditionally set `self._tbl_all_visible[ti] = false` even when all inserted rows were immediately committed with `xmax == 0`.
   - `get()` and `_query_key_direct()` deserialized `tbl.tuples[tidx].data` when `all_vis_fast` was false even when `use_typed` (`typed.len() == tbl.tuples.len()`) was true.

3. **Redundant `fsync` & Serialization in Durable Transaction/Checkpoint Path:**
   - `PureDatabase._persist()` and `_persist_transaction_if_current()` publish via `file_atomic_write(self._path, next_image)`, which already flushes and calls `fsync(temp_fd)` before atomic `rename(temp_path, self._path)` (`src/runtime/runtime_native.c` / `src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs`). Issuing an additional `file_fsync(db_path)` after `checkpoint()` caused a double `fsync` (~`+3–10 ms` on host NVMe).
   - `_ensure_mvcc_sync()` serialized every deferred row with `_serialize_row()` even though `_serialize_disk()` serializes directly from `_tbl_typed[ti]` via `_serialize_row_v2()`.
   - `_pdb_v2_escape()` executed 5 unconditional `.replace()` passes per string even when none of `%`, `|`, `\t`, `\r`, `\n` were present.

---

## 2. Changes Landed (Zero Duplication, Private Helpers Only)

- **[pure_database.spl](../../../src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl):**
  - Added private single-source helpers `_resolve_table_idx`, `_resolve_col_idx`, `_pk_set_entry`, `_pk_remove_entry`, `_apply_row_update_at`, and `_delete_pk_row_at` shared across `get`, `put`, `update_by_key`, `update_value_by_key`, `delete_by_key`, `_do_insert`, `_do_update`, and `_do_delete`.
  - Eliminated spurious `_tbl_pk_dirty[ti] = true` invalidations in `_do_update`, `update_by_key`, `_do_delete`, `delete_by_key`, and `checkpoint()`; replaced linear `MvccTable.delete_matching` scans in `use_typed` paths with `O(1)` direct `xmax` marking at `tidx`.
  - Consolidated PK lookups onto per-table `_tbl_pk_map[ti]` (eliminating `"{ti}:" + pk` string formatting and duplicate `_pk_flat` dict writes while keeping class field ABI unchanged).
  - Updated `_query_key_direct()` and `get()` to read `typed[tidx]` when `use_typed` is true; streamlined `exec()` parameterized `UPDATE` / `DELETE` fast paths ahead of `_parse_txn_command` without `.split(" ")` allocations; kept `_tbl_all_visible[ti]` intact across `_do_insert`; replaced `_serialize_row` in `_ensure_mvcc_sync` with index placeholders; hoisted `row_prefix` and `all_vis_ser` in `_serialize_disk()`.
- **[row_value_helpers.spl](../../../src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/row_value_helpers.spl):**
  - Added fast-path delimiter guard in `_pdb_v2_escape()` to skip 5 `.replace()` allocations on clean payloads.
- **[http_db_and_rendering_spec.spl](../../../test/05_perf/qualification/http_db_and_rendering_spec.spl) & [http_db_and_rendering_spec.md](../../06_spec/05_perf/qualification/http_db_and_rendering_spec.md):**
  - Added qualification coverage for in-place PK cache preservation across direct/SQL `UPDATE`, PK-changing `update_by_key`, direct/SQL `DELETE`, and single-`fsync` durable `checkpoint()` reopen.

---

## 3. 31-Sample Paired OLTP CRUD & Durable WAL Timings vs SQLite `3.45.1`

Matched schema: `CREATE TABLE bench (id INTEGER PRIMARY KEY, name TEXT, score INTEGER)`, 100 rows (`name_<i>`, `score=i*10`), 3 warmup + 31 measured samples per workload on this `aarch64` host (`SIMPLE_LIB` set to the worktree `src/`, vs Python `sqlite3` `3.45.1` / `/usr/bin/sqlite3`).

### 3.1 Single-Run `db_crud_compare_driver.spl` Comparison

| Workload (100 rows) | Wave 4 Report (µs) | BEFORE `origin/release/1.0.0` (µs) | AFTER W5-B (µs) | SQLite `3.45.1` p50 (µs) | AFTER vs SQLite |
|---|---:|---:|---:|---:|---|
| `insert_100` (`put`) | `203` | `183` | **`121`** | `133` | **`0.91×` (PureDB faster)** |
| `where_pk_param_100` (`get`) | `110` | `84` | **`61`** | `224` | **`0.27×` (3.67× faster)** |
| `update_pk_param_100` (`update_value_by_key`) | `554` | `384` | **`117`** | `135` | **`0.87×` (PureDB faster)** |
| `delete_pk_param_100` (`delete_by_key`) | `264` | `190` | **`148`** | `107` | `1.38×` |
| `transaction_insert_100` (`BEGIN` + `put` + `COMMIT`) | `193` | `157` | **`113`** | `128` | **`0.88×` (PureDB faster)** |

### 3.2 31-Sample Paired OLTP CRUD & Durable WAL Comparison (p50 / p95 µs)

| Workload (100 rows, 31 samples) | BEFORE `origin/release/1.0.0` p50 / p95 (µs) | AFTER W5-B p50 / p95 (µs) | Speedup (p50 / p95) | SQLite `3.45.1` p50 / p95 (µs) | AFTER vs SQLite (p50) |
|---|---:|---:|---:|---:|---|
| **`insert_100` (direct `put`)** | `371` / `491` | **`100` / `125`** | **`3.71×` / `3.93×`** | `133` / `155` | **`0.75×` (1.33× faster)** |
| **`where_pk_param_100` (direct `get`)** | `415` / `732` | **`76` / `106`** | **`5.46×` / `6.91×`** | `224` / `242` | **`0.34×` (2.95× faster)** |
| **`where_pk_param_100` (SQL `SELECT * ... WHERE id = ?`)** | `375` / `505` | **`155` / `197`** | **`2.42×` / `2.56×`** | `224` / `242` | **`0.69×` (1.45× faster)** |
| **`update_pk_param_100` (direct `update_value_by_key`)** | `1,223` / `1,310` | **`143` / `191`** | **`8.55×` / `6.86×`** | `135` / `146` | **`1.06×` (parity)** |
| **`update_pk_param_100` (SQL `UPDATE ... WHERE id = ?`)** | `11,229` / `26,208` | **`227` / `262`** | **`49.47×` / `100.03×`** | `135` / `146` | `1.68×` |
| **`delete_pk_param_100` (direct `delete_by_key`)** | `483` / `497` | **`226` / `493`** | **`2.14×` / `1.01×`** | `107` / `117` | `2.11×` |
| **`delete_pk_param_100` (SQL `DELETE FROM ... WHERE id = ?`)** | `908` / `952` | **`310` / `317`** | **`2.93×` / `3.00×`** | `107` / `117` | `2.90×` |
| **`transaction_insert_100` (`BEGIN` + `put` + `COMMIT`)** | `302` / `322` | **`186` / `194`** | **`1.62×` / `1.66×`** | `128` / `137` | `1.45×` |
| **`durable_wal_100` (`open_deferred` + `checkpoint()` single-`fsync`)** | `12,866` / `13,859` *(W4 double-`fsync`: `21,904` / `69,245`)* | **`8,745` / `9,575`** | **`1.47×` / `1.45×`** *(vs W4: `2.50×` / `7.23×`)* | `6,821` / `7,725` | `1.28×` |
| **`durable_wal_100` (`open` auto-commit single-`fsync`)** | `10,158` / `10,660` | **`9,186` / `11,488`** | `1.11×` | `6,821` / `7,725` | `1.35×` |

> Note: On SQLite `3.45.1` (`PRAGMA journal_mode=WAL`, `PRAGMA synchronous=FULL`, `PRAGMA wal_checkpoint(TRUNCATE)`), `durable_wal_100` p50/p95 measured `6,821` / `7,725 µs` on this host; `PureDatabase` single-`fsync` `checkpoint()` (`file_atomic_write`) cuts durable 100-row txn latency from Wave 4's `21,904 µs` (`12,866 µs` paired double-`fsync` on this host) down to `8,745 µs` p50 (`min=7,282 µs`), eliminating the redundant second `fsync` while preserving atomic rename + `fsync` crash durability.
