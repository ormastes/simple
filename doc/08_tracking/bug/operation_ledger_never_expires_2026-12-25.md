# The operation ledger never expires (2026-12-25)

`AuthorityStoreV1.operation_ledger` remembered each operation id for ever, so that a
repeated request is answered with the first result. At the 65,536-row cap, new operations
of DevHub and workload admission were refused once full.

**Fixed (2026-12-26):**
- Ledger rows now store an expiry timestamp (`timed/<id>` with meta version 4/5, keeping
  old `operation/<id>` rows readable).
- Expiry is `store_time + max(24 h, lease + 120 s)` (callers without a lease, such as
  DevHub, get 7 days + 120 s); leases `<= 0` or `> 366` days are refused.
- An ordered expiry queue cleans up to 256 ended rows per request with a save; when full,
  unexpired rows are never dropped.
- `lookup_idempotent_op` remains `pub fn` so frozen `src/app/devhub/wiki_git_page_v1.spl`
  stays unchanged (behaviour read, not tested here).
