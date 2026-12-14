# scv_settlement_queue_journal_file_order_2026-12-14

**Status:** FIX IMPLEMENTED; queue IT examples 1-5 verified green on Windows 2026-12-14 (log C:/dev/keep/sweep-logs/goal-settle-queue/queue_after.log); examples 6-10 not yet run (3600 s file budget exhausted inside example 6).

`test/02_integration/app/scv_db_settlement_queue_it_spec.spl` example
"retains prepared uncertainty when the remote history cannot prove publication
or rejection" failed at `expect(retained).to_equal(prepared.view)`. A field
probe (sweep log `goal-settle/r3/queue_probe.log`) showed every field equal
except `journal.files`.

Root cause: `db_settlement_journal_encode`
(`src/app/scv/db/settlement_journal_codec.spl`) writes files as a canonical map
keyed by the framed path (tag, length, bytes), so decode returns them in that
order: `scv/settled.snapshot` (20 bytes), `scv/identity.snapshot`,
`scv/semantic.snapshot`. `db_settlement_snapshot_files` produces
`[semantic, identity, settled]`, and `_queue_record_candidate` /
the replay branch of `_queue_prepare`
(`src/app/scv/db/settlement_resume_local.spl`) stored that producer order in
the in-memory queue view. The persisted and in-memory views of the same queue
generation therefore compared unequal although all bytes matched.

Fix: `db_settlement_files_canonical` (journal codec) sorts files with the same
key order as the wire; both queue journal builders use it. Projection digest
is unchanged (already order-independent). `files[1]` is the identity snapshot
in both orders, so `_queue_record_candidate` and spec line 115 are unaffected.

Specs:
- Reproducer + generalization:
  `test/01_unit/app/scv/settlement_journal_file_order_spec.spl` (producer
  order does not round-trip, canonical order does; every permutation orders
  identically, idempotent, content stays bound to path).
- Integration: the queue IT example above.

Not changed: `db_settlement_prepare` (`settlement_journal.spl`) takes caller
files as given; a multi-file caller in non-canonical order has the same latent
in-memory vs reopened mismatch.
