# Incident Reports

`serve` collects incident records from other programs and shows them in masked
form; `send` delivers the records of one host to it. Both are optional and run
only when started by hand. Code: `src/app/incident_report/`.

```bash
simple incident-report serve --spool DIR --port N --token-file FILE --read-token-file FILE
simple incident-report send --spool DIR --outbox DIR --server https://HOST[:PORT] --token-file FILE
```

The other two commands, `queue` and `work`, publish approved records to GitHub;
see the header of `main.spl`.

## Tokens

| Option of `serve` | Variable without the option | Allows |
|-------------------|-----------------------------|--------|
| `--token-file` | `SIMPLE_INCIDENT_INGEST_TOKEN` | sending records; required, also by `send` |
| `--read-token-file` | `SIMPLE_INCIDENT_READ_TOKEN` | reading; without it nobody can read |

A token file holds the token and at most one newline. It must be a regular file
that the group and others cannot access (`chmod 600`). `--token` is refused,
because every user of the host can read the arguments of a process. `work` takes
its GitHub token from `--token-file` or `SIMPLE_INCIDENT_GITHUB_TOKEN`.

Send a token as `Authorization: Bearer <token>`. A token has 32 to 256 bytes, no
white space, and must not look like a known kind of credential; the two must
differ. `serve` and `send` refuse to run when a GitHub credential is in their
environment. Only the publishing worker (`work`) may have one, so run the two
under separate accounts.

## Address

The server speaks plain HTTP on `127.0.0.1`. `--bind IPV4` with another address
is refused unless `--plaintext-behind-tls-proxy` is given too, because tokens and
incident text could be read on the way. Use that flag only with a TLS proxy in
front.

## Sending

The reporting program only writes to its spool directory and never waits for the
network. `send` makes one pass and ends, so start it from a timer. It prints
counts only, and it fails when the pass ended early.

- The address must be `https://` with a lower-case host; certificates are checked
  against the roots of the system and redirects are not followed. `http://` is
  accepted only for `127.0.0.1`. Only IPv4 addresses are tried.
- `the server was reached, but TLS failed` means that the certificate is not
  trusted on this host, or that the program was built without TLS.
- Records are masked before they leave the host, as the server does it.
- A record may be sent twice, for example after a crash; the server stores it once.
- When the server does not answer within 10 s (over https also after 5 s of silence),
  is full, or gives an unknown answer or one over 64 KiB,
  nothing is sent until a delay has passed. It doubles from 1 s to at most
  5 minutes, without an end, and batches get smaller.
- HTTP 401, 403, 404, 405 and redirects mean a wrong token or address. The pass
  ends and nothing is changed.
- `refused` lists the records the server will never take. They stay in the outbox.
  To try one again, delete its file there; to drop it, delete both files.
- Delete a spool record only after it was sent. The next pass then removes its
  outbox entry. Until then the entry keeps the record from being sent again.
  `missing` counts records that were deleted or damaged before they were sent.
- A damaged file in the outbox stops new records from being queued; the message
  names it. Delete that file: its record is sent again and stored once.
- After a change of `--server` every spool record is sent to the new one. When the
  outbox has no room, entries the old server acknowledged are removed, oldest
  first; going back to it sends those records again, and it stores them once.
  Entries it never acknowledged stay and take up room: delete them when that
  server is gone. To send to two servers, give each its own outbox.
- One pass queues at most 128 new records. The spool and the outbox hold 1024
  files each.

## Endpoints

| Request | Token | Answer |
|---------|-------|--------|
| `GET /incident/v1/health` | either | `ok` |
| `POST /incident/v1/occurrence` | ingest | one encoded record; one code |
| `POST /incident/v1/occurrences` | ingest | `{"records":["...", ...]}` as `application/json`; `{"results":[code, ...]}` in the same order |
| `GET /incident/v1/groups?limit=N&after=ID` | read | one page of groups |
| `GET /incident/v1/occurrence/ID` | read | one record, without its event tail |
| `GET /incident/v1/metrics` | read | counts of the spool |

- The records of a batch are independent. `recorded` and `already_recorded` mean
  the record is stored, so a batch can be sent again. A refused batch
  (`batch_malformed`, `batch_too_large`, `batch_too_many_records`) stores nothing.
- A page of groups covers `limit` occurrences (1 to 50, default 20) in the order
  of their ids, not of time. Pass `next` as `after` until it is empty. A group can
  come back on a later page: add up its counts. A page may be empty and still have
  a `next`. `corrupt` counts unreadable files of this page, `unlisted` the files
  of the whole spool whose name looks like a secret.

## Masking

Records are masked before they are stored and again when they are read. Invisible
characters are removed. A secret that is split by them, by a line break or over
neighbouring fields cannot be cut out safely, so each field it touches becomes
`[REDACTED LINE]`:

- After `password`, `passwd`, `secret`, `api_key`, `access_key`, `private_key`,
  `authorization` or `x-api-key` with `=` or `:`, the text on the next line is
  withheld whatever it looks like, so also in `password:` followed by a prompt.
  Further lines are withheld up to the last one that is not an ordinary word.
- After `token`, `credential` or `cookie`, which are also ordinary words in
  compiler messages, the value and the next line are kept when they look like
  words, paths or source positions: `unexpected token: EOF` and then
  `parse_failed at line 3` stays. A split value made of letters only is not
  recognised there.
- After a value that was cut out at the end of a line, the next line is withheld
  when it could be the rest of that value.
- A private key is withheld from its `BEGIN` to its `END`, also over several
  frames, and without an `END` up to the last field.

A record with a secret in a field that identifies or classifies
it is refused with `record_contains_secret`. Masking knows common kinds of
secrets, not all of them: treat the answers as confidential.

## Limits

| Limit | Value |
|-------|-------|
| request body, so also a batch | 64 KiB |
| one record | 16 KiB |
| records in a batch | 32 |
| headers in a request | 16 |
| time for a whole request to arrive | 5 s |
| stored records examined per page | 50, and about 32 KiB |
| connections at once | 4 |

Requests are handled one after the other. A silent client delays the others by up
to 5 s, also without a token, and a full batch can hold them up for
several seconds when the server runs in the interpreter.
