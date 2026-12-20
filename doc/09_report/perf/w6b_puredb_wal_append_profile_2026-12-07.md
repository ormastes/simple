# Wave 6 Lane W6-B: PureDatabase Prepared-SQL Cache + Append-Only WAL Profile

**Date:** 2026-12-07  
**Branch / Base:** `work/perf-w6b-puredb-wal-append-20261207` on `origin/release/1.0.0` (`b6f4a4dfe078`)  
**Scope:** `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl` (private internals only; zero `simple_nogc_sync_mut` public ABI change)

---

## 1. Changes Implemented

1. **Prepared-SQL Plan Cache (Bounded 256-slot Ring + 1-slot Fast Inline Cache)**
   - Added flat primitive-array plan storage (`_prep_idx_map`, `_prep_keys`, `_prep_kinds`, `_prep_ti`, `_prep_pk_ci`, `_prep_set_ci`, `_prep_key_pidx`, `_prep_val_pidx`, `_prep_is_replace`, `_prep_stmts`) + 1-slot MRU cache (`_last_prep_sql`, `_last_prep_slot`) and 1-slot table name index cache (`_last_tbl_name`, `_last_tbl_idx`).
   - Direct parameterized hot paths (`SELECT * FROM <t> WHERE id = ?`, `UPDATE <t> SET <col> = ? WHERE id = ?`, `DELETE FROM <t> WHERE id = ?`) bind directly to `_query_select_pk_idx`, `_exec_update_pk_col_idx`, and `_exec_delete_pk_idx` without re-parsing SQL.
   - General `INSERT` / `UPDATE` / `DELETE` / `SELECT` statements also cache parsed `SqlStatement` plans (`_PREP_KIND_PARSED_EXEC`, `_PREP_KIND_PARSED_SELECT`) up to `_PREP_PLAN_CAP = 256` with circular eviction.
   - Full invalidation via `_invalidate_prep_cache()` on `CREATE TABLE`, `DROP TABLE`, `ALTER TABLE`, `ROLLBACK` snapshot restore, and `_load_serialized_image()`.

2. **In-Place OLTP & Transaction Path Streamlining**
   - Eliminated outer `[[DbValue]]` array and `Dict<text, i32>` borrow/writeback copies in `put()`, `_exec_delete_pk_idx()`, and `_exec_update_pk_col_idx()` by mutating `self._tbl_typed[ti]` and `self._tbl_pk_map[ti]` directly in place.
   - Specialized `_copy_values()` for 0–4 column rows to avoid loop/push overhead on typical OLTP rows.
   - Added in-memory early returns in `_mark_dirty()` and `_do_commit()` when `self._path == ""`, eliminating redundant `checkpoint()` / `_ensure_mvcc_sync()` / `_refresh_visibility_flags()` passes on `memory()` and `memory_deferred()` handles.
   - Reordered `all_visible` fast-path checks ahead of MVCC sync in `_exec_delete_pk_idx()` and `_exec_update_pk_col_idx()`, and shrank stale MVCC tail lazily on `all_visible` deletes.

3. **Append-Only Framed WAL Log (`<db_path>.wal`)**
   - Framed WAL format: `#puredb-wal-v1|<base_sha256>` header followed by newline-delimited `TX|<byte_len>|<sha256>|<escaped_ops>` transaction frames encoding `P` (put), `U` (update-col), `R` (update-row / PK move), and `D` (delete-pk) deltas.
   - Committed transactions (`COMMIT` and new `commit_wal()` method) append only the delta frame and call a single `file_sync(wal_path)` instead of rewriting and fsyncing the entire `.sdn` snapshot.
   - `open()` / `open_deferred()` verify `<db_path>` base SHA-256, replay committed WAL frames, and ignore partial/corrupt trailing torn writes (`_wal_force_full = true` so subsequent commit compacts cleanly).
   - `checkpoint()` syncs dirty tables, atomically writes the compacted `.sdn` snapshot, and deletes `<db_path>.wal`. Concurrent `BEGIN`/`COMMIT`/`checkpoint()` compare both base image and `.wal` byte length under `<db_path>.commit.lock` to reject stale concurrent writers.

---

## 2. Paired 31-Sample Host Benchmark (PureDatabase Cranelift JIT vs SQLite 3.45.1)

Measured on Linux x86_64 host (`WARMUP = 10`, `SAMPLES = 31`, `N = 100` rows per batch unless noted) using `SIMPLE_LIB=src bin/simple run` (0 JIT fallbacks) paired with Python `sqlite3` (`SQLite 3.45.1`, `PRAGMA journal_mode=WAL`, `PRAGMA synchronous=FULL` for durable WAL cases).

| Operation (100 ops/batch unless noted) | W5-B Before (p50 / p95 us) | W6-B After (p50 / p95 us) | W6-B vs W5-B | SQLite 3.45.1 Paired (p50 / p95 us) | Target Check |
|---|---:|---:|---:|---:|---|
| `insert_100_put` | 133 / 159 | **56 / 79** | **2.38x faster** | 123 / 131 | Beats SQLite (2.20x) |
| `where_pk_param_100_get` | 84 / 97 | **53 / 72** | **1.58x faster** | 210 / 216 | Beats SQLite (3.96x) |
| `where_pk_param_100_sql` | 211 / 248 | **83 / 105** | **2.54x faster** | 210 / 216 | Beats SQLite (2.53x) |
| `update_pk_param_100_direct` | 127 / 138 | **101 / 135** | **1.26x faster** | 127 / 128 | Beats SQLite (1.26x) |
| `update_pk_param_100_sql` | 227 / 291 | **105 / 158** | **2.16x faster** | 127 / 128 | Target `<= 135 us` **PASS** (beats SQLite) |
| `delete_pk_param_100_direct` | 226 / 238 | **88 / 95** | **2.57x faster** | 110 / 123 | Beats SQLite (1.25x) |
| `delete_pk_param_100_sql` | 310 / 338 | **109 / 123** | **2.84x faster** | 110 / 123 | Target `<= 150 us` **PASS** (parity w/ SQLite) |
| `transaction_insert_100` | 186 / 201 | **73 / 83** | **2.55x faster** | 58 / 123 | Target `<= 128 us` **PASS** |
| `durable_wal_100_checkpoint` | 9238 / 11108 | **7333 / 8125** | **1.26x faster** | 3243 / 4069 | Full atomic snapshot + fsync |
| `durable_wal_100_open_commit` | 8433 / 9383 | **8453 / 9516** | parity (initial `.wal` create) | 3243 / 4069 | Initial empty-WAL commit |
| `durable_wal_10_on_1000_commit` | N/A | **6808 / 8225** | 2.95x faster than ckpt | 3495 / 4194 | Append-WAL `BEGIN`/`COMMIT` on 1000 rows |
| `durable_wal_10_on_1000_commit_wal` | N/A | **5488 / 6481** | **3.66x faster than ckpt** | 3495 / 4194 | Append-WAL `commit_wal()` on 1000 rows |
| `durable_wal_10_on_1000_checkpoint` | N/A | **20075 / 21844** | baseline full rewrite | — | Full 1000+ row snapshot compaction |

---

## 3. Qualification & Spec Verification

All required PureDatabase & qualification specs pass with 0 failures and 0 stubs after the final edit:

- `test/02_integration/storage/dbfs/pure_db_spec.spl`: **69/69 passed**
- `test/01_unit/lib/database/pure_database_delete_visibility_spec.spl`: **5/5 passed**
- `test/01_unit/lib/database/pure_database_transaction_identity_spec.spl`: **4/4 passed**
- `test/02_integration/lib/database/pure_database_rollback_dirty_state_spec.spl`: **1/1 passed**
- `test/02_integration/storage/dbfs/pure_db_update_readback_spec.spl`: **3/3 passed**
- `test/02_integration/storage/dbfs/pure_db_where_semantics_spec.spl`: **15/15 passed**
- `test/01_unit/lib/database/pure_sql_select_cache_spec.spl`: **10/10 passed**
- `test/02_integration/storage/dbfs/pure_db_correctness_spec.spl`: **1/1 passed**
- `test/05_perf/qualification/http_db_and_rendering_spec.spl`: **5/5 passed** (SPipe doc `doc/06_spec/05_perf/qualification/http_db_and_rendering_spec.md` regenerated, 1/1 complete, 0 stubs)
