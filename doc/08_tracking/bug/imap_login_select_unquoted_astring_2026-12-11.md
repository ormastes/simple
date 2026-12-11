# IMAP LOGIN / SELECT / LIST arguments were sent unquoted

Status: verification-pending (fixed on work/wp11-mail-integration-20261211;
exercised by a native driver generated from the spec, not yet by `bin/simple test`)

## Problem
`imap_build_login`, `imap_build_select` and `imap_build_list`
(`src/lib/nogc_sync_mut/imap/build.spl`) interpolated their arguments straight
into the command line. RFC 3501 §4.3 makes them `astring`s:

- a password or user name with a space, `"`, `\`, `(`, `)`, `%`, `*` or `]` was
  split or misparsed by the server, so sign-in failed (`BAD`) for a valid
  account;
- a folder such as `Sent Items` could not be opened (`SELECT Sent Items` is two
  arguments);
- a value containing CRLF ended the command and started another one. The
  values come from configuration (`config_mail_user`, `config_mail_secret`) and,
  for the mailbox, from the `mail_list` tool argument.

Callers: `src/app/llm_caret/infra_mail.spl` and `infra_mail_starttls.spl`.

## Fix
`imap_quote_astring` (exported from the `std.nogc_sync_mut.imap` facade): a
non-empty atom is sent bare, so existing wire text is unchanged; anything else
is a quoted string with `\` and `"` escaped; CR / LF are dropped because a
quoted string cannot carry them. `LIST` keeps wildcards bare and passes an
already quoted argument through.

Also added, because the workflow had no way to enumerate folders:
`imap_parse_list_data` / `imap_parse_list_response` (atom, quoted and `{N}`
literal names, `NIL` delimiter).

## Evidence
`test/02_integration/app/mail_protocol/mail_fixture_workflow_spec.spl`:
"signs me in when my password has spaces, quotes and a backslash" (reproducer),
"delivers every awkward password or user name ... as one unchanged argument"
(generalization, 9 values + CRLF), "shows my folders ... and opens it".

## Not covered
- Non-ASCII in a quoted string needs a literal or `UTF8=ACCEPT`; it is quoted
  as-is, which most servers accept but RFC 3501 does not promise.
- Mailbox names are not converted to or from modified UTF-7 (§5.1.3).
- `LOGIN` with a CR/LF-bearing secret now sends the secret without them, so the
  server answers `NO`; before, the tail became a second command.
