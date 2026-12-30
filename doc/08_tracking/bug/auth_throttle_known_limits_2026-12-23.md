# Known limits of the first shared login throttle

- **Date:** 2026-12-23
- **Status:** open, to be replaced by the later version of the service base
- **File:** `src/lib/nogc_async_mut/net_service/auth_throttle.spl`
- **Users:** `ssod` (login sessions); no other service yet

`AuthThrottle` counts failed logins per peer host and per account, in at most
4096 rows. What this version does not solve:

1. **The wait of a name can be caused by anybody.** Failures are counted per
   account whoever makes them, so a stranger can make the owner wait, up to
   `lock_ms`, and lock the account when `max_failures` can be reached. There are
   no known addresses that stay free of it. `ssod` reduces this itself: it never
   locks, caps the wait of a name at 4 seconds and counts known browsers apart.
2. **Order of eviction.** When all 4096 rows are used and none has expired, a new
   key takes the unlocked row that failed longest ago, and any locked row when
   every row is a lock. Somebody who fails for thousands of other names or from
   thousands of addresses can push out a count, and so a wait or a lock, early.
3. **Lookup is linear.** Each question compares the key with every used row: up to
   4096 rows, twice for each attempt. A flood of invented names makes each answer
   more expensive for everybody.
4. **Keys are stored as they are.** There is no keyed hash: memory and the file of
   `save` hold the names and hosts that failed (hex is no protection), among them
   passwords typed into the name field. A later index by hash must use a random
   key per process, or an attacker can choose names that meet in one place.
   `ssod` passes digests, not names, and never calls `save`.
5. **`save` is not synced.** After a power loss the last counts can be gone. It
   also builds one text piece by piece, which stays allocated in native code.

A service that takes logins from the network must not use this version without
its own answer to 1 and 2.
