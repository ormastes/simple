# PureDatabase Piecewise Image Fold Design

**Tracks:** `pure_database_image_written_in_one_event_2026-12-25`
**Scope:** `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/{log_writer.spl,pure_database.spl}`

## 1. Problem

`PureLogWriterV1.fold_held(expected)` materializes the entire v3 image string, hashes it twice, writes it, and calls `fsync` in a single blocking call. Under 4,096 logins (~2 MiB image, ~4 MiB WAL), measured latency is:

- 126 ms median on a calm host (~82 ms CPU time);
- 858 ms median (343–3302 ms) at host load ~100.

Because event-driven servers such as the sign-on server (`authority_db_v1`) run folds inside an event turn, every incoming request stalls for the full duration of the fold.

## 2. Goal

Spread image serialization, SHA-256 hashing, staged file writes, and stage sync across bounded work units (`fold_held_step(max_bytes)`) over multiple events while live `PureLogWriterV1.commit(...)` calls continue appending to the existing WAL. Finish with a crash-safe atomic switch that never overwrites the live image in place and never loses commits made while the fold was in flight.

## 3. On-Disk Files

At most four files exist in `<dir>` for database `<path>`:

| File | Role |
|---|---|
| `<path>` | Committed active v3 image (`I0`, then `I1`). Never rewritten in place. |
| `<path>.wal` | Active write-ahead log (`W0` naming `I0`, then `W1` naming `I1` or absent). |
| `<path>.fold-stage` | Temporary staging file where `I1` is written in bounded pieces (`max_bytes` per step). |
| `<path>.wal.next` | Carry-over delta WAL naming `I1`, containing only the key-addressed `PureLogWriterV1` frames (`F1..Fm`) committed to `W0` after `fold_held_begin()` captured the `I1` row snapshot. Created **only** when `F1..Fm` is non-empty, via `file_atomic_write_text_durable` + `dir_sync`, **before** renaming `<path>.fold-stage -> <path>`. |

## 4. Piecewise Write & Switch Protocol

### 4.1 Header Reservation

A v3 image begins with:

```text
simple-pure-db-v3\n
<decimal payload byte length>\n
<64 lowercase hex SHA-256 of payload>\n
<payload>
```

Because `fold_held_begin(expected)` has all snapshot lines `[head..., rows...]`, it computes the exact decimal `payload_bytes` in O(N) integer additions (no payload string concatenation) and knows the exact byte offset of `<payload>`:

`payload_offset = "simple-pure-db-v3\n".byte_len() + payload_bytes.to_text().byte_len() + 1 + 65`.

1. **`fold_held_begin(expected)`**:
   - Validates held lines, row count (`== expected`), not failed, no fold already active.
   - Removes any stale `<path>.fold-stage`, writes the placeholder header (`"0" * 64` in the SHA-256 slot) at offset `0`.
   - Initializes incremental `Sha256StreamV1` for payload hashing and an empty in-memory delta list `_fold_delta`.
   - Does **not** hold `<path>.commit.lock`.
2. **Concurrent live commits (`commit(rows, gone)`)**:
   - Continue appending durable frames `F_i` to `<path>.wal` (`W0`) under `<path>.commit.lock` as usual.
   - After each durable append, also records `F_i` in `_fold_delta` and updates `_held`.
3. **`fold_held_step(max_bytes)` — Phase 0 (`Writing`)**:
   - Writes one bounded slice of snapshot lines (`>= 1` line, stopping at `>= max_bytes`) into `<path>.fold-stage` at `write_offset` via `file_write_text_at`, feeding the same UTF-8 bytes into the payload `Sha256StreamV1`.
   - When the final line is written, finalizes `payload_sha256`, patches the 64-byte header slot at `header_sha_offset` via `file_write_text_at`, starts the image `Sha256StreamV1` with the finalized header bytes, and advances to Phase 1. Returns `Ok(PureFoldStepV1.More)`.
4. **`fold_held_step(max_bytes)` — Phase 1 (`HashingImage`)**:
   - Feeds snapshot lines up to `max_bytes` per call into the image `Sha256StreamV1` (zero disk I/O) to obtain `new_image_sha256` without materializing the full image string.
   - When complete, advances to Phase 2. Returns `Ok(PureFoldStepV1.More)`.
5. **`fold_held_step(max_bytes)` — Phase 2 (`SyncStage`)**:
   - Calls `file_sync(<path>.fold-stage)` **outside** `<path>.commit.lock` so disk flush does not block readers/lock acquisition longer than needed.
   - Advances to Phase 3. Returns `Ok(PureFoldStepV1.More)`.
6. **`fold_held_step(max_bytes)` — Phase 3 (`Switch`)**:
   - Acquires `<path>.commit.lock` via `_lock_files(path, _image_identity, _bytes, "LOG")?`. If an external handle modified `<path>` or `<path>.wal`, aborts cleanly (deletes `<path>.fold-stage`), leaves live files untouched, and returns `Err`.
   - If `_fold_delta` is non-empty: writes `<path>.wal.next = _wal_header(new_image_sha256) + _fold_delta.join("")` via `file_atomic_write_text_durable` and `dir_sync(parent)`.
   - Atomically renames `<path>.fold-stage -> <path>` via `file_rename` (never falls back to an in-place rewrite) and calls `dir_sync(parent)`.
   - Finalizes the WAL:
     - If `_fold_delta` is non-empty: renames `<path>.wal.next -> <path>.wal` via `file_rename` and calls `dir_sync(parent)`. Updates writer state (`_image_sha256`, `_image_identity`, `_bytes`, `_in_use = true`).
     - If `_fold_delta` is empty: deletes `<path>.wal` (or puts aside if another image's log) and calls `dir_sync(parent)`. Updates writer state (`_in_use = false`).
   - Releases `<path>.commit.lock`, clears staging state, and returns `Ok(PureFoldStepV1.Done)`.

## 5. On-Disk States and Crash / Half-Done Switch Recovery Matrix

| State | `<path>` | `<path>.wal` | `<path>.fold-stage` | `<path>.wal.next` | What Start Does |
|---|---|---|---|---|---|
| **S0** Idle | `I0` | `W0(I0)` | absent | absent | `PureDatabase.open` loads `I0` + replays `W0`. |
| **S1** Mid-piece write | `I0` | `W0(I0)` (+ live commits) | partial | absent | Loads `I0` + replays `W0` (all commits intact). Ignores `.fold-stage`. |
| **S2** Stage patched & synced | `I0` | `W0(I0)` (+ `F1..Fm`) | complete `I1` | absent | Loads `I0` + replays `W0` (`S0 + F1..Fm`). Ignores `.fold-stage`. |
| **S3a** Writing `.wal.next` (partial) | `I0` | `W0(I0)` (+ `F1..Fm`) | complete `I1` | partial/unsynced | `W0` matches `I0` (`_WAL_CURRENT`), so start replays `W0` and never reads `.wal.next`. |
| **S3b** `.wal.next` durable, before image rename | `I0` | `W0(I0)` (+ `F1..Fm`) | complete `I1` | complete `W1(I1)` | `W0` matches `I0` (`_WAL_CURRENT`), so start replays `W0` and ignores `.wal.next` (names `I1 != I0`). |
| **S4a** Image renamed, before `dir_sync` | `I0` or `I1` | `W0(I0)` | absent or `I1` | complete `W1(I1)` (already durable) | If `I0` survives: S3b (`I0 + W0`). If `I1` survives: S4b (`I1 + W1`). Both yield `S0 + F1..Fm`. |
| **S4b** **Half-done switch** (`I1` durable, before `.wal.next -> .wal`) | `I1` | `W0(I0)` (stale) | absent | complete `W1(I1)` | `PureDatabase._replay_wal()` sees `W0` is `_WAL_STALE`, checks `<path>.wal.next`, matches `I1`, replays `W1` with full integrity checks, sets `_needs_image = true` and `_wal_in_use = true`. `PureLogWriterV1.open()` refuses until `PureDatabase.checkpoint()` folds and cleans `.wal` + `.wal.next`. |
| **S4c** Half-done switch, zero delta | `I1` | `W0(I0)` (stale) | absent | absent | `W0` is `_WAL_STALE` and ignored; `I1` already contains all rows. |
| **S5a** `.wal.next -> .wal` renamed, before `dir_sync` | `I1` | `W0(I0)` or `W1(I1)` | absent | `W1(I1)` or absent | If rename reverted: S4b (`W1` recovered from `.wal.next`). If persisted: S6 (`W1` replayed from `.wal`). |
| **S6** Switch complete | `I1` | `W1(I1)` (or absent) | absent | absent | Loads `I1` + replays `W1` (if present). |

## 6. Startup & Cleanup Guarantees

1. **`PureDatabase.open_deferred(path)` / `PureDatabase.open(path)`**:
   - Loads `<path>` (`I`).
   - Replays `<path>.wal` when its header matches `I`.
   - When `<path>.wal` is absent or `_WAL_STALE`, checks `<path>.wal.next`: if its header matches `I`, replays `<path>.wal.next` with the exact same torn-tail and corruption refusal checks as `<path>.wal`, and marks `_needs_image = true` and `_wal_in_use = true`.
   - Keeps `_wal_bytes = _file_bytes(<path>.wal)` so the subsequent `checkpoint()` commit-lock check succeeds without false staleness.
2. **`PureDatabase.checkpoint()` / `_image_put()`**:
   - After durably writing and `dir_sync`ing the new image, removes `<path>.wal` (when `in_use` or put aside), `<path>.wal.next`, and any stale `<path>.fold-stage`.
3. **`PureLogWriterV1.open(path, table, key_at)`**:
   - Refuses with `"a fold switch was cut short; open the database and checkpoint it"` whenever `<path>.wal.next` exists and names the current image, preventing a writer from appending over an incomplete switch before recovery completes.
4. **No in-place fallback**:
   - Both staging writes (`<path>.fold-stage`), carry-over WAL writes (`file_atomic_write_text_durable`), and the final `file_rename(<path>.fold-stage, <path>)` fail closed on `EACCES`/`EPERM`/`EROFS`/`EBUSY`/`EXDEV`, leaving `<path>` and `<path>.wal` untouched.
