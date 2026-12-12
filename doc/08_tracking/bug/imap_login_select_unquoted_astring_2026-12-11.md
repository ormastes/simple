# IMAP LOGIN / SELECT / LIST arguments were sent unquoted

Status: verification-pending (fixed on work/wp11-mail-integration-20261211,
reopened and extended by the 2026-12-11 review, see "Review follow-up"; the
follow-up is authored and compile-checked only, not yet run)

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
is a quoted string with `\` and `"` escaped. (First version: CR / LF were
dropped and `LIST` passed an already quoted argument through; both were wrong,
see "Review follow-up".)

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
- Mailbox names are converted TO modified UTF-7 (§5.1.3) by
  `imap_mailbox_utf7`, which Caret's `_imap_select` applies to the name the
  model gives (2026-12-12, spec "names a non-ASCII folder in modified UTF-7").
  `imap_build_select` / `imap_build_list` still send their argument as given,
  so a name taken from a LIST reply (already encoded) is not encoded twice.
  Decoding LIST names back to Unicode is not implemented.
- A value with CR, LF or NUL is refused (no `{n}` literal support), so such a
  password cannot be used at all.

## Review follow-up (2026-12-11)
Scope widened from LOGIN / SELECT to every IMAP command argument.

- **LIST injection (P1).** `_imap_list_arg` returned any value that began and
  ended with `"` unchanged, so `"x"\r\nA2 DELETE "INBOX"` was sent as two
  commands. The pass-through is removed: LIST arguments use the same quoting as
  every other astring (`_imap_astring`); only `%` / `*` of an atom-safe
  argument stay bare. A caller that passed `"\"\""` for the empty reference
  must now pass `""`.
- **No silent rewrite (P2).** CR / LF / NUL are no longer removed from an
  astring (that changed the password). The value is rejected:
  `imap_quote_astring` and every `imap_build_*` return `""`, and
  `imap_astring_is_sendable` reports it. Callers: `_imap_command`
  (`infra_mail.spl`) and the STARTTLS login state machine
  (`infra_mail_starttls.spl`) turn `""` into an error and send nothing.
- **FETCH / UID FETCH (P2).** The message set must match the RFC 3501
  `sequence-set` grammar (`imap_sequence_set_is_valid`); the item list must be
  one printable-ASCII line with balanced `()` / `[]` and no string syntax
  (`imap_fetch_items_is_valid`). Otherwise no command is built. `mail_read`'s
  `uid` argument reaches the server only through this check.
- `imap_build_command` (generic) rejects an argument with CR / LF / NUL.

Evidence (authored, not yet run): describe "hostile credentials, folder names
and FETCH arguments" in the spec above.

Not covered: `$` (RFC 5182) and quoted header names in FETCH items are
refused; the generic `imap_build_command` still trusts the syntax of its
arguments apart from line breaks.

Follow-up 2 (2026-12-11): the SMTP side of the `""` rejection convention now
reports a rejected command as "smtp command rejected, nothing was sent"
(`mail_smtp_unsent_error`, `infra_mail.spl`) instead of a write failure; see
the SMTP record's "Review follow-up 2".
