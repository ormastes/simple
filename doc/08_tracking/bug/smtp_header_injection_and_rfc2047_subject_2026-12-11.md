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
  *(Follow-up 2: `smtp_command_mail_from_null()`.)*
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
- ~~C1 controls and U+2028 / U+2029 are not flattened by `mime_header_one_line`.~~
  Fixed in follow-up 2.
- ~~The non-owner copies in `src/lib/{gc_sync_mut,gc_async_mut,nogc_async_mut}/smtp/`
  remain unfixed.~~ Fixed in follow-up 2 (delegation).

## Review follow-up 2 (2026-12-11, P2 items of PR #16034)

- **Null reverse-path.** `smtp_command_mail_from_null()` (`connect.spl`) builds
  `MAIL FROM:<>` (RFC 5321 §4.5.5, bounces / DSNs). `smtp_command_mail_from("")`
  and `("<>")` stay rejected, so a forgotten sender never becomes a null path.
- **One-line headers.** `mime_header_one_line` (`mime_decode.spl`) now decodes
  UTF-8 and replaces with a space: C0, DEL, C1 (U+0080..U+009F, incl. NEL
  U+0085, which iso-8859-1 byte 0x85 reaches through `mime_charset_text`),
  U+2028 and U+2029. A byte that is not well-formed UTF-8 (stray, truncated,
  overlong, surrogate) becomes U+FFFD. In practice
  `base_encoding_bytes_to_text` has already replaced such bytes with `?`
  before the value is text, so the U+FFFD branch is a second line of defence
  and is not reached by the spec.
- **Body region (REQ-WP11-005).** The requirement said "nothing a sender wrote
  can forge a line of what I am shown", but the body was appended verbatim and
  could write its own `[attachment: invoice.pdf (application/pdf)]` line.
  `mail_render_message` (`infra_mail.spl`) now writes headers, a blank line,
  the attachment / charset notes, the fixed `MAIL_BODY_SEPARATOR` line, and
  then the body with every display line prefixed `| ` (`mime_text_lines`
  splits at CRLF, CR, LF, VT, FF, NEL, U+2028, U+2029). The requirement text is
  reworded to that claim: structure cannot be forged; the content of the body
  is the sender's and is not vouched for. The attachment list now precedes the
  body, so `MAIL_MAX_BODY` truncation cannot drop it.
- **Quoted parameters.** `mime_header_param` split on every `;`, so
  `filename="a;b.txt"` read as `"a` and `note="; charset=koi8-r"` invented a
  charset. It now scans tokens and RFC 2045 quoted-strings (quoted-pair
  unescaped). `mime_rfc2231_decode` reads a single RFC 2231 `filename*`
  (charset'lang'percent-encoded), preferred over `filename` (RFC 6266).
- **Rejection reported as rejection.** The 587 submit loop reported a rejected
  (never built) command as `smtp send failed while writing ''`.
  `mail_smtp_unsent_error` says "smtp command rejected, nothing was sent" for
  `""`; a real write failure names the verb only. Before, `_smtp_step` put the
  whole line in the error, which for `AUTH PLAIN <base64>` handed the encoded
  credentials (and for DATA the whole letter) to the model.
- **Duplicate SMTP copies.** `src/lib/{gc_async_mut,nogc_async_mut}/smtp/send.spl`
  and `mime.spl` built `"From: {email}\r\n"`, `<{id}>` and
  `filename="{name}"` raw. Delegation is allowed: 160 files in
  `nogc_async_mut` and 157 in `gc_async_mut` already import
  `std.nogc_sync_mut.*`, and the builders are pure text functions. Every
  `header_*` in both copies now calls the owner's `header_field`; file names
  use `header_param_quoted`, ids `header_msg_id_value`. `gc_sync_mut/smtp` is a
  re-export facade of `gc_async_mut` and inherits the fix. `header_subject` in
  these copies is one line but still not RFC 2047-encoded.

Evidence (authored, not run under the test runner): in the workflow spec
"builds no SMTP command ...", "shows a header as one line for every line
break ...", "keeps the sender's text apart ...", "reads a quoted header
parameter ..."; and `test/01_unit/lib/smtp/async_header_owner_delegation_spec.spl`.

## Review follow-up 3 (2026-12-12, remaining P2 items of PR #16034)

- **RFC 2231 continuations.** `mime_header_param_extended` joins
  `name*0` / `name*0*`, `name*1` / `name*1*`, ... in index order (charset
  and language from section 0 only, `*`-sections percent-decoded, plain
  sections literal); `_mime_leaves` uses it for `filename` and the
  Content-Type `name`.
- **Bidi controls.** `_mime_char_class` classes ALM U+061C, LRM/RLM
  U+200E/U+200F, U+202A..U+202E and U+2066..U+2069 as controls, so headers,
  attachment names, list rows and body lines show a space instead.
- **Truncation trailer.** `mail_truncate_rendered` cuts at a whole line (never
  a partial "| " line or UTF-8 character) and closes with one reader-written
  `--- message cut by the reader at <n> bytes ---` line; the old unprefixed
  `... [truncated at N bytes]` line sat below the separator in breach of the
  "every line below starts with | " contract.

Evidence (authored, not run: no full self-hosted CLI deployed): workflow spec
scenarios "reads an RFC 2231 parameter split into numbered sections", "shows
no bidi control a sender wrote ...", "cuts a long letter at a whole line ...".

Still open:
- Comments in parameter lists.
- The async copies remain separate files (message assembly, address parsing);
  only their header lines are owned by `nogc_sync_mut`.
- No caller sends bounces yet; `smtp_command_mail_from_null` has no in-repo user.
