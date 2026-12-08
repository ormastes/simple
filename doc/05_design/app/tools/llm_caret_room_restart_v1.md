# Native cross-process room-store qualification

A6 extends the canonical messaging SQL owner and [cursor/receipt transaction](llm_caret_messaging_cursor_transaction_v1.md). The existing `pure_sql_store_spec.spl` exercises close/reopen in one process. This additional entry-closure diagnostic uses separate process identities against a synthetic private on-disk database.

| Mode | Expected durable observation |
|---|---|
| `<parent> start` | Allocate a private child, retain a random owner marker, create one room and two memberships, append Alice's message at sequence 1 and advance Alice's cursor. Close the process connection. |
| `<token> <root> reply` | Independently open the exact private database, verify the room and both exact initial memberships, read sequence 1, append Bob's reply at sequence 2, retry that same key and preserve one logical message, advance Bob's cursor, remove Bob's membership, close. |
| `<token> <root> recover` | Independently reopen, verify the room, check persisted idempotency by replaying Bob's original key (internal store only, no new send), and verify two exact messages, sender/body/reply chain, bounded history page after sequence 1, distinct cursors, read receipt evidence and retained membership removal. |

The fixture entry is `test/fixtures/llm_caret/messaging_room_restart/main.spl`. A positive start supplies the generated private root and token; subsequent modes require the matching marker and expected regular database. Verify that a wrong token and unrelated root return refusal before opening the store. The harness must use only a fresh private parent, never an existing user database. The fixture invokes no provider or network path. It exercises store persistence and membership state, not authenticated application authorization after removal, concurrent writers, abrupt power-loss, hosted chat exchange or external acknowledgements. Native execution receipts remain outstanding.
