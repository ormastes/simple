# `/ui/resume` echoes a non-ASCII session id as replacement characters

- **Status:** closed (P3, fixed 2026-12-25)
- **Found:** 2026-12-25, while testing the Content-Length of the same answer

## What is wrong

`ui_web_auth_json_field` (`src/app/ui.web/auth_params.spl`) walks the JSON text one byte at a time with `slice(pos, pos + 1)` and
joins the pieces. A character of more than one byte is cut, and each byte becomes U+FFFD.

## Evidence

Over a loopback socket, `POST /ui/resume` with the session id `é` answers with two U+FFFD. The async, TLS and plain servers all
do it, since they share the parser. Linux x86_64, seed interpreter.

The login path uses the same function. Its values are ASCII, so login is not affected.

## To close

Copy whole runs of the string between escapes instead of single bytes. The function also decides login, so the size limit and the
refusal of malformed text must stay exactly as they are; add cases for both.
