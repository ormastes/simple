# Incident Report Server

Collects incident records from other programs and shows them in masked form. It
is optional and runs only when started by hand. Code: `src/app/incident_report/`.

```bash
SIMPLE_INCIDENT_INGEST_TOKEN=... SIMPLE_INCIDENT_READ_TOKEN=... \
  bin/simple run src/app/incident_report/main.spl serve --spool DIR --port N
```

## Tokens

| Variable | Allows |
|----------|--------|
| `SIMPLE_INCIDENT_INGEST_TOKEN` | sending records; required |
| `SIMPLE_INCIDENT_READ_TOKEN` | reading; without it nobody can read |

Send a token as `Authorization: Bearer <token>`. A token has 32 to 256 bytes, no
white space, and must not look like a known kind of credential; the two must
differ. The server refuses to start when a GitHub credential is in its
environment. Only the publishing worker (`work`) may have one, so run the two
under separate accounts.

## Address

The server speaks plain HTTP on `127.0.0.1`. `--bind IPV4` with another address
is refused unless `--plaintext-behind-tls-proxy` is given too, because tokens and
incident text could be read on the way. Use that flag only with a TLS proxy in
front.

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
to 5 s, also without a token, and a full batch can hold them up for 4 to 10 s when the server runs
in the interpreter.
