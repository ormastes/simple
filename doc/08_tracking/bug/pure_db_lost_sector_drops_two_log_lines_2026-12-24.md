# A sector lost from the log of a PureDatabase can drop confirmed changes

- **Status:** open
- **Severity:** P3, loss after a disk fault, always reported
- **Where:** `_wal_torn_at` in `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/pure_database.spl`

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
