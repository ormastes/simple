# Mail server per-recipient delivery transition contract (A7)

The completion plan assigns mailbox identities, raw messages, delivery spool and recipient outcomes to the mail service, not to DevHub/Caret clients. Existing SMTP/IMAP client and MIME primitives remain transport dependencies. This first implementation is the pure owner transition contract, not an SMTP listener or a durable store.

One immutable delivery identity references a message identity, payload SHA-256 and one envelope recipient. Admission validates structural identity; the future spool writer must authenticate submission, authorize relay and atomically persist the message and all recipient rows before acknowledging SMTP submission. Delivery recipient strings are normalized/validated by the envelope parser before admission; this model does not authorize addresses or infer routing.

| Current | Event | New state |
|---|---|---|
| Pending or due Retry | Grant lease with exact worker and increasing generation | Leased |
| Leased | Persist intent before crossing the SMTP end-of-DATA boundary | Submitting |
| Leased | Definitive 4xx/5xx reply (e.g. RCPT rejected) | Retry/PermanentFailure |
| Submitting | Definitive final 250 / 4xx / 5xx reply | RemoteAccepted / Retry / PermanentFailure |
| Leased | Expired lease or known pre-boundary failure | Retry |
| Submitting | Lost response or expired lease | Uncertain |

The owner must persist `Submitting` before sending the final DATA terminator (or equivalent provider commit action). A crash between persistence and transmission may conservatively yield Uncertain; never fabricate a remote acceptance or automatically retry that state. A 250 received in Leased can be an intermediate RCPT or MAIL reply and is not final delivery evidence. Each response carries its observed SMTP phase and clock; a Submitting row accepts only final-DATA observations at or after its persisted boundary time, never delayed envelope replies (even at the same clock tick). 3xx and unrelated 2xx responses cannot settle a recipient. RemoteAccepted records an SMTP peer’s acknowledgement, not final mailbox delivery. Temporary retry time must be strictly later than the observation clock. The owner appends immutable attempt/observation events and performs a compare-and-swap of the current row under one serialized writer; the pure record alone stores only the last response and does not implement durable CAS. All mutable worker events require exact delivery identity, live lease owner and generation. No automatic retry or re-lease after a terminal or uncertain row.

**Remaining integration:** durable message/spool storage with replay, per-recipient receipt history and queue bounds, mailbox append/IMAP identity, authorized submission, TLS/MIME/SMTP peer implementation, two-account client interoperability, backup and restore. The fixture uses only in-memory records; no external network or mail operation is performed.
