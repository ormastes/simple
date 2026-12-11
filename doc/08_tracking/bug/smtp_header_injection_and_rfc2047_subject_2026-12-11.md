# SMTP: header / command injection through letter fields, and a corrupt RFC 2047 encoder

Status: verification-pending (fixed on work/wp11-mail-integration-20261211,
reopened and extended by the 2026-12-11 review, see "Review follow-up"; the
follow-up is authored and compile-checked only, not yet run)

## Problems (owner: `src/lib/nogc_sync_mut/smtp`)
1. `header_subject` / `header_from` / `header_to` / `header_cc` / `header_bcc`
   (`send.spl`) copied the value verbatim. Caret's `mail_send` passes the model's
   `subject` to `mail_build_message`, so `"Lunch?\r\nBcc: mallory@..."` added a
   Bcc header, and `\r\n\r\n` started the body early. Measured before the fix:
   `header_subject("a\r\nBcc: x@y")` returned `Subject: a\r\nBcc: x@y\r\n`.
2. `smtp_command_rcpt_to` / `smtp_command_mail_from` (`connect.spl`) copied the
   address verbatim; `mail_send` only checked that `to` contains `@`, so
   `a@b>\r\nRCPT TO:<mallory@...` added a recipient.
3. A non-ASCII subject went out as raw 8-bit header text. The encoder that
   exists for this, `mime_encode_header_value` (`mime.spl`), was never called,
   and was wrong: it base64-encoded `char_code_at` code points, not UTF-8
   bytes. Measured: `"Résumé 한글"` -> `=?utf-8?B?UulzdW3pI==A?=` (Latin-1 bytes
   under a utf-8 label, the Hangul lost, invalid padding); correct is
   `=?utf-8?B?UsOpc3Vtw6kg7ZWc6riA?=`.
4. There was no receive side at all: no quoted-printable / base64 body decode,
   no multipart split, no encoded-word decode. `mail_read` returned the raw
   `BODY[]`, `mail_list` the raw `=?utf-8?B?...?=` subject.

## Fix
- Header builders drop CR / LF from the value; `header_subject` then applies
  `mime_encode_header_value`, rewritten on the canonical
  `std.common.base_encoding.base64` over UTF-8 bytes, split on character
  boundaries into encoded-words of at most 64 chars joined by folding.
- (First version, replaced: see "Review follow-up") `smtp_path_one_line`
  stripped CR, LF, `<`, `>` from MAIL FROM / RCPT TO paths; `mail_send` rejects a `to` with spaces, angle brackets or line breaks.
- New `src/lib/nogc_sync_mut/smtp/mime_decode.spl`: `mime_qp_decode`,
  `mime_decode_header`, `mime_header_param`, `mime_parse_message`,
  `mime_message_header`, `mime_message_text`. `infra_mail` uses it in
  `mail_list` rows and in the new `mail_render_message` behind `mail_read`.

## Evidence
`test/02_integration/app/mail_protocol/mail_fixture_workflow_spec.spl`:
"never lets a subject or an address add a header, a recipient or a command"
(reproducer + From/To generalization), "keeps every subject readable on the
wire ..." (4 scripts, line length and round trip), "delivers my letter
unchanged ...", "shows the text of a multipart letter ...".

## Still open
- The same builders exist unfixed in the non-owner copies
  `src/lib/{gc_sync_mut,gc_async_mut,nogc_async_mut}/smtp/`.
- `qp_encode` (`utilities.spl`, no caller) encodes code points, not bytes:
  measured `qp_encode("é한", 76)` -> `=C3=A9`, dropping the second character.
- `base64_encode_bytes` in the same file has the code-point defect too, and
  `auth_plain_encode` / attachments still use it: AUTH PLAIN with a non-ASCII
  user name or password is sent wrong. Not changed here (binary-as-text
  attachment callers may depend on it); it should delegate to
  `std.common.base_encoding.base64`.
- `mail_build_message` sends an 8-bit UTF-8 body with no `MIME-Version` or
  `Content-Transfer-Encoding` header; display names in From/To are not encoded.
- `mail_read` output changed shape: decoded From/To/Date/Subject, an empty
  line, the text part, attachment names. The live-server system specs
  (`test/03_system/app/llm_caret/`) were not re-run.
- Charsets other than utf-8 / us-ascii / iso-8859-1 are not transcoded.

## Review follow-up (2026-12-11)
Scope widened from five header builders to every header builder, the SMTP
command arguments, the multipart reader and what Caret shows the model.

- **All header builders (P1).** `header_reply_to`, `header_sender`,
  `header_return_path`, `header_message_id`, `header_date`, `header_custom`
  (name and value), `header_content_disposition`, `header_content_type` and
  `header_content_transfer_encoding` were still raw. Every builder now goes
  through one helper, `header_field(name, value)` (`send.spl`): the name must
  match the RFC 5322 field-name grammar (else no header is produced) and the
  value is one line (CR / LF / NUL removed). Attachment file names
  (`mime.spl` `mime_attachment_build`, `send.spl`
  `message_build_with_attachment`) use `header_param_quoted`; In-Reply-To /
  References / Message-ID / Return-Path use `header_msg_id_value`.
- **SMTP arguments (P2).** MAIL FROM / RCPT TO / VRFY / EHLO / HELO reject an
  empty argument or one with a space, control byte, `<` or `>`
  (`smtp_argument_is_valid`, `connect.spl`): the builder returns `""` and
  `_smtp_step` reports it without sending. `smtp_path_one_line` is deleted.
  The null reverse-path `MAIL FROM:<>` can no longer be built (no caller).
- **Bare CR in DATA (P2).** `smtp_dot_stuff` normalises a lone CR as well as a
  lone LF to CRLF before dot-stuffing.
- **Multipart split (P1).** `mime_decode.spl` split the body on the substring
  `--boundary`, so `--ab` inside text, or an inner boundary `abcd`, split an
  outer `ab`. `_mime_multipart_segments` now recognises a delimiter only as a
  whole line (`--boundary` + optional spaces / tabs, or `--boundary--`), gives
  the preceding line break to the delimiter, and drops preamble and epilogue.
- **Forged lines in Caret output (P2, security).** A decoded encoded-word can
  hold CR / LF (`=?utf-8?Q?=0Auid=3D9...?=`), which forged a `uid=` row in
  `mail_list` and a header line in `mail_read`. `mime_header_one_line` turns
  every control byte into a space after decoding; `mime_message_header`,
  attachment names and `mail_list_row` apply it. `mail_read` shows Cc,
  Reply-To and Message-ID again.
- Also: a quoted-printable soft break tolerates trailing spaces / tabs;
  `mail_read` adds a `[charset ... not converted ...]` line for a text part in
  a charset other than utf-8 / us-ascii / iso-8859-1.

Evidence (authored, not yet run): the spec's "builds no SMTP command ...",
"keeps a lone carriage return ...", "keeps every header builder to one header
line ...", and describe "a letter cannot misrepresent itself".

Not covered:
- `message_build_reply`, `message_build_with_attachment` and
  `mime_attachment_build` are not executed by the spec; it checks the helpers
  they call (`header_custom` + `header_msg_id_value`, `header_param_quoted`).
- The spec is an in-process protocol fixture (plain functions, no sockets).
  Transport, timeouts and Caret's `_imap_command` / `_smtp_step` drivers are
  not covered by it; a real mail fixture workflow over a socket is open work.
- Header values other than Subject are not RFC 2047-encoded; a non-ASCII
  attachment name is sent as raw UTF-8 in a quoted string (no RFC 2231).
- C1 controls and U+2028 / U+2029 are not flattened by `mime_header_one_line`.
- The non-owner copies in `src/lib/{gc_sync_mut,gc_async_mut,nogc_async_mut}/smtp/`
  remain unfixed.
