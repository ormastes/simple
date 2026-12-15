# SCV settlement queue re-decodes and re-encodes the whole queue on every operation (2026-12-15)

Status: OPEN (performance, design gap; nothing implemented). No `bug_db.sdn` row exists for this bug.

## Symptom

`test/02_integration/app/scv_db_settlement_queue_it_spec.spl` example 6 (the
64-item backpressure example) did not finish within a 7200 s budget before PR
#17454. The #17454 commit message (`c2db2901ed5`, read in git history) says it
"exceeded 7200 s" and attributes that to the pure-Simple NFC walk over ASCII
text. That PR added an ASCII fast path to `db_canonical_text` / `db_read_text`.

Unverified: a figure of 1483 s for the same example after #17454 was given to
me with the task. I found it in no repository doc and no commit message, so
treat it as a reported number until a log is attached. Even if true, it is a
constant-factor win. The structural cost below is still there.

## Where the whole queue is re-processed (read from source, not profiled)

The queue is persisted as ONE blob under the store key `settlement-work`
(max 16 MiB, at most 64 items).

Per operation, the code reads the entire blob, decodes every item, and then
re-encodes every item:

1. `src/app/scv/db/settlement_queue.spl:14` (`db_settlement_queue_open`) calls
   `db_settlement_queue_decode(stored.state)`.
2. `src/app/scv/db/settlement_queue_codec.spl:108-137`
   (`db_settlement_queue_decode`) loops over all items (line 123). Each item
   does `db_patch_decode` on its wire text (line 134) and, when a journal is
   present, `db_settlement_journal_decode` (line 129).
3. `settlement_queue_codec.spl:136`: after decoding, the function calls
   `db_settlement_queue_encode(queue)` over the whole queue and compares it with
   the input (the canonical-form check). This encodes every item again, and
   each item re-encodes its patch (`_queue_item_bytes`, line 61) and its journal
   (line 71).
4. `src/app/scv/db/settlement_journal_codec.spl:136`: the same canonical
   re-encode check runs again inside every journal decode.
   `_journal_encode_version` (lines 74-95) first recomputes the projection
   digest through `db_settlement_files_bytes` (lines 28-48), which includes a
   pairwise path-collision scan (lines 41-43).
5. `settlement_queue.spl:21-29` (`db_settlement_queue_commit`) encodes the
   whole queue again (line 22), reads the store again (line 23, a whole-blob
   read), and writes the whole blob. The encode at line 22 is a second full
   encode per operation (the third full pass over the queue, after decode and the canonical re-encode).
6. `src/app/scv/db/settlement_resume_local.spl:53-57` (`_queue_result`) routes
   every state transition through step 5.
   `_queue_resume` (lines 219-274) calls `db_settlement_queue_open` at line 232
   once per invocation. Its header comment (line 3) says each invocation
   performs ONE persisted transition.
7. `settlement_queue.spl:31-49` (`db_settlement_enqueue`) does open (line 41),
   then `db_patch_encode` for the (at most one) existing item with the same `batch_id`, and
   then commit. This is the same open plus commit pair per enqueue.

Resulting shape (inference from the call graph above, not a measurement): one
operation costs O(N) item decodes plus about 2N item encodes, where N is the
queue length. A queue that is filled by N enqueues and then advanced by resume transitions therefore does
O(N^2) decode and encode work. The #17454 commit message estimates about three
NFC passes per queued item per enqueue, which matches steps 1-5.
`_queue_resume` also has an O(N^2) loop in memory (lines 246-254, nested
dependency scan). That one is small next to the codec cost and is not the
subject of this record.

Not measured: the per-stage split between decode, re-encode and commit, and
whether the cost is the decode or the encode. No profile of example 6 exists in
this tree.

## Design direction (not implemented)

Goal: an operation that touches one item should cost O(1 item) decode and
encode, not O(N).

- Keep the on-disk queue bytes and the digest exactly as they are. The canonical
  wire and `transaction_id == sha256(state)` are authority-bearing.
- Per-item encoded segment cache. Decode splits the blob into item frames once
  (cheap framing, `db_read_children`). It keeps each item's frame bytes keyed by
  position and a hash of the frame. An item is decoded lazily, only when
  `_queue_resume` or `db_settlement_enqueue` reads it. Commit re-encodes only
  the item that changed and splices the cached bytes of the untouched items.
- Replace the whole-queue `encode(decode(x)) == x` check by a per-item check
  applied to the item that is actually decoded. Whole-blob integrity is already
  carried by the store transaction id (`settlement_queue.spl:15`). Whether
  per-item checks are enough for the stated security property needs owner
  review. Do not weaken the check without that review.
- Index by `batch_id`. Enqueue duplicate detection (`settlement_queue.spl:43-46`) and the
  dependency scan in `_queue_resume` should use a map, not a linear scan.
- Alternative: one store record per item. This is a larger format change and
  would need a migration. It is listed for completeness, not recommended first.

Acceptance idea (to be written as a spec when implemented): enqueue N items for
N = 16, 32, 64. Wall time must be about linear in N, not quadratic. Compare
against the same-process timing-ratio style already used in the #17454
canonical-text spec.

## Related

- `scv_settlement_queue_journal_file_order_2026-12-14.md` (same example 6 never
  completing, before or after that fix).
- `scv_db_100mib_hydration_example_exceeds_interpreter_budget_2026-12-15.md`
  (the other interpreter-budget example).
- PR #17454 (merge `0fed712f167`), ASCII NFC fast path.
