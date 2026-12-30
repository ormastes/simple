# A sector lost from the log of a PureDatabase can drop confirmed changes

- **Status:** fixed (2026-12-26)
- **Severity:** P3, loss after a disk fault, always reported
- **Where:** `_wal_torn_at` in `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl` and `_wal_line` / `_wal_frame_ops` in `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/disk_format.spl`

## Fix

Each WAL transaction frame now repeats its payload byte length in a trailing
field (`TX|<length>|<sha256>|<payload>|<length>\n`), while remaining backwards
compatible when reading earlier 4-field lines. During recovery, `_wal_torn_at`
verifies the trailing length (`_wal_trailer_whole`), checks for any embedded
`TX|` after the line start (`_wal_has_embedded_tx`, impossible inside a single
frame because `|` is escaped as `%7C`), and checks for a zero-joined `VOID\n`
trailer (`_wal_ends_with_void`). A lost sector that wipes the newline and any
part (or all) of a confirmed line's `TX|<length>|` prefix is now detected and
refused (`_WAL_ZEROED`) instead of silently dropping both lines.

- Reproducer: `test/01_unit/lib/database/pure_database_lost_sector_boundary_reproducer_spec.spl`
- Prevention: `test/01_unit/lib/database/pure_database_lost_sector_prevention_spec.spl`

## Original Report

A power failure can leave whole sectors of the last log line unwritten; they read
as zeros. That change was never confirmed, so opening drops the line. A disk that
loses a sector later leaves the same bytes. Three things follow:

1. **The last line was confirmed and lost a sector.** It is dropped. Opening says so
   on stderr, with the line, the byte where it begins and its length.
2. **Two lines dropped.** Zeros over the end of the line before the last join the
   two. That is refused as long as the first of them still begins with
   `TX|<length>|`: the joined line is longer than it says. When the lost sector
   covers any part of that beginning as well, both lines are dropped, with the
   same message. The first of them was confirmed.
3. **Refused although nothing was confirmed.** A frame whose sync failed is followed
   by a `VOID` line. When a power failure then leaves a hole over the end of the
   frame, the joined line is longer than it says, and the database does not open.
   This is the safe side.

One hole excuses every other zero in the same line.

## What would tell them apart

A frame that names the length or the checksum of the frame before it. That is a new
version of the log format.
