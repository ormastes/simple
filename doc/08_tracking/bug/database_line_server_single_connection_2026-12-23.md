# std.database.server: one client at a time over TCP

**Status:** open. Found 2026-12-23 with the Rust seed JIT
(`bin/local/simple`, 63,760,408 bytes, 2026-12-05), aarch64 Linux, load 16-18.

`DbServerCapsule.serve_listener` drains one accepted connection to its end
before it accepts the next (`connection_capacity()` is 1, stated as intended in
the source and asserted by `secure_pure_simple_db_server_spec`). Observed:

- While one client sent a request every 10 ms, a second client got no answer
  in 12 s. Only 100,000 messages or a 5 s pause ends the first client's turn.
- An idle client blocked the next one for 5.0 s and was then disconnected; its
  open transaction is discarded.
- A connection is ended with `serve_bound` after 100,000 messages.

Serving connections in turns needs a check that a session belongs to the
connection using it: session ids are small consecutive numbers sent by the
client, and today only the one-connection rule keeps clients apart.

Other limits: `OPEN` sends the credential in plaintext, so use loopback or a
tunnel. The caller chooses the bind address and nothing refuses a public one.
Every commit takes longer as the tables grow (p50 8.7 ms with up to 636 rows).

Worked in the same run: wrong credential and unopened session refused, quoting
and UTF-8, malformed line then continued use, pipelining, and a 20,000-byte
line (connection reset, server goes on). After `kill -9` during writes, none of
364 acknowledged commits was missing.

No program in the tree starts this listener.
