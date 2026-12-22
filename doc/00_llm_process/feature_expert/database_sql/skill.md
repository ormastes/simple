# Feature Expert: database / SQL (and the SQLite counterpart map)

## Role

Own feature-specific process knowledge for **database and SQL** work in Simple:
which module owns which capability, what is genuinely blocked on a C toolchain
versus what already exists in pure Simple, and the defects that silently corrupt
query results.

**Read this before writing any "SQLite is blocked" note.** Simple has its own SQL
engine. The C-amalgamation blocker applies only to the SFFI wrappers.

## Pipeline Links

- [research](../../skill_command/skills/pipe/research/skill.md)
- [design](../../skill_command/skills/pipe/design/skill.md)
- [impl](../../skill_command/skills/pipe/impl/skill.md)
- [verify](../../skill_command/skills/pipe/verify/skill.md)
- [release](../../skill_command/skills/pipe/release/skill.md)
- [pipeline next step plan](../../pipeline_next_step_plan.md)

## Canonical owner map

| Capability | Owner | Status |
|---|---|---|
| SQL engine (DDL/DML/joins/aggregates/txn) | `src/lib/nogc_sync_mut/database/pure_sql/` → `PureDatabase` | pure Simple, in-tree; module map below |
| Row store | `database/core.spl` (`SdnDatabase`/`SdnTable`/`SdnRow`) | pure Simple |
| Atomic write + lock | `database/atomic.spl` (`atomic_write`, `FileLock`) | pure Simple |
| WAL | `database/wal.spl` | pure Simple; **no txn-boundary record**, so an entry-by-entry append is torn by a mid-run crash |
| Index / FTS / query | `database/{index,fts,query}.spl` | pure Simple |
| Client surface (connection, pool, migration, repository, query-builder, escaping) | `database/sql/` | pure Simple |
| Server tier (sessions, txn scoping, capability, framing, durable commit) | `database/server/` incl. `durability.spl` | pure Simple; TCP listener serves one connection at a time; no program starts it |
| PostgreSQL protocol server (simple query, SCRAM) | `database/postgres_mimic/`, listener `src/app/postgres_mimic_server/wire_serve.spl` | pure Simple; no TLS or prepared statements; [guide](../../../07_guide/lib/database/postgres_mimic_server.md), [gaps](../../../08_tracking/bug/pgwire_server_open_gaps_2026-12-22.md) |
| DB filesystem engine (pager, MVCC, B-tree, checkpoint) | `src/lib/nogc_async_mut/db/dbfs_engine/` | pure Simple |
| **C SQLite via SFFI** | `src/lib/*/io/sqlite_sffi.spl`, `src/app/io/sqlite_ffi.spl` | **needs a C toolchain; cannot run in-guest** |
| `sqlite3_vfs` contract for a ported C SQLite | `src/os/port/sqlite/sqlite_vfs_contract.spl` | contract; `xShmMap` fails closed → WAL gated on writable shared mmap |

## PureDatabase module map (2026-12-22)

Under `database/pure_sql/_PureDatabase/`; parser in `db/dbfs_engine/sql_parser.spl`.

| Module | Owns |
|---|---|
| `pure_database.spl` | connection, statements, transactions, WAL append / checkpoint / replay, typed API, search |
| `table_store.spl` | rows, primary-key order, lazy hash indexes, UNIQUE / NOT NULL checks, undo log |
| `cell_values.spl` | column affinity, comparison, key encoding, number parsing |
| `expression.spl` | compiled expressions, NULL logic, scalar functions |
| `select_plan.spl` | access path, hash joins, grouping, ordering |
| `disk_format.spl` | v3 image, WAL header and frames, replay of older logs |

- Every write path ends in `_store_insert` / `_store_update` / `_row_delete`; put
  constraints and undo there, not in a caller.
- A commit appends one fsynced frame of the changed rows. Only a last frame cut
  short is dropped on open; any other damage refuses to open.
- Files written before 2026-12-22 carry no NOT NULL, UNIQUE, DEFAULT or index
  records: re-run `CREATE UNIQUE INDEX IF NOT EXISTS` after upgrading. That
  restores uniqueness only; NOT NULL, DEFAULT and column UNIQUE need the table
  created again and its rows copied.
- `CHECK`, `FOREIGN KEY` and `REFERENCES` are parse errors.
- A log of an earlier version that names another image is ignored only when the
  image already shows all its changes by primary key; otherwise opening refuses.
- WAL operations: `P` append, `X`/`Y` replace/delete by row position, `I`
  AUTOINCREMENT counter (`U`/`R`/`D` only in older logs). A `VOID` line takes back
  the frame before it, whose commit was refused because it could not be synced.
- `last_columns()` names the output columns, also of an empty result.
- A refused autocommit leaves the handle's rows as they were. After a refused
  `COMMIT` the transaction stays open until `ROLLBACK`.
- Kept differences from SQLite: `AVG` of integers with a whole result is an
  integer; REAL prints up to 17 digits without an exponent; `UPPER`/`LOWER` are
  Unicode; `INSERT OR REPLACE` into a table without any key replaces by its first
  column; an `AUTOINCREMENT` counter also counts ids
  set by `UPDATE`, so those are never handed out again; `ROUND` of a decimal tie such as 2.675 can differ in
  the last digit. Blobs written before 2026-12-23 lost their contents on reopen.
- Regression spec: `test/01_unit/lib/database/pure_sql_constraints_join_spec.spl`.
- Seed traps met here: `doc/08_tracking/bug/seed_array_field_assignment_aliases_and_trailing_minus_2026-12-22.md`.

## Feature Links

- Guide (canonical map): [doc/07_guide/lib/database/sqlite_counterparts.md](../../../07_guide/lib/database/sqlite_counterparts.md)
- Glossary: `doc/glossary.md` § *SQLite counterparts (pure-Simple SQL)* and § *In-Tree Counterpart Rule*
- Ledger row: `database:` in `doc/08_tracking/os/production_status.sdn`
- Source: `src/lib/nogc_sync_mut/database/`, `src/lib/nogc_async_mut/db/dbfs_engine/`, `src/os/port/sqlite/`

## Durability contract (established, follow it)

`src/lib/nogc_sync_mut/database/server/durability.spl` is the house pattern:
precheck → undo pre-images → apply to memory → persist via `save()`
(`atomic_write` = `FileLock` + `.tmp` + `rt_file_sync` + rename) → ack.
**The commit point is the rename.** Stated non-guarantees: `_version` is not
serialized, undeclared columns are not durable, durability is per-COMMIT not
per-PUT, and a crash after persist but before ack is at-least-once.

## Known constraints and landmines

- **Tier shadowing:** `use std.X` resolves `nogc_async_mut` **first**. `pure_sql`
  exists in more than one tier — confirm which copy executes before editing, or
  you will fix an unreachable file.
- **The seed's SQLite shim is not SQLite:** `src/compiler_rust/compiler/src/interpreter_extern/sffi_db.rs`
  implements only CREATE TABLE / INSERT / DELETE. `CREATE INDEX IF NOT EXISTS`
  fails on the seed — the usual cause of a store dying in `_init_schema`.
- **`Some(<i64>)` is 8×n on the JIT.** `core.spl`'s `get_i32`/`get_i64` used
  `Some(parsed)`, so every integer column read back eight times too large. Never
  wrap an integer in `Some` on a column-read path.
- **`.to_int()` never returns nil** (declared `i64?`, yields `0`), so `?? default`
  never fires and non-numeric text parses as `0` — fail-open. Use `try_parse_int`
  from `src/lib/common/convert.spl`.
- **`x.f += v` drops the operator entirely** — write `x.f = x.f + v`.
- **A module-global written in a function is invisible to helpers it then calls**
  (commits on return) — build in a local, publish once.
- Use a distinct file path per test; a shared `/tmp` path makes concurrent specs
  contend on `FileLock`.

## Verification commands

```
bin/simple run test/01_unit/os/port/sqlite_vfs_contract_spec.spl
bin/simple run test/03_system/database/server/db_durability_spec.spl
SIMPLE_EXECUTION_MODE=interpreter bin/simple run <same spec>   # always A/B
```
sspec prints one `"N examples, M failures"` line **per describe block** — check
every line. Never run whole-suite `simple test`.

## Update Rule

When database/SQL research, requirements, architecture, design, tests,
implementation, verification, or release artifacts change, update this skill with
the new links and current handoff notes — and re-check the owner map above, since
its whole purpose is to stop the next session re-deriving "SQLite is blocked".
