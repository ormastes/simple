# PureDatabase UPDATE primary-key placeholder ignores preceding SET parameter

Status: observed; shared SQL binding correction and qualification outstanding.

A7 mailbox fixture source `9d44a5b5bab0580e9a14c6bb2f31d4c2a8ca2e94`
built with the admitted Stage 2 compiler under core-c-bootstrap (exit 0);
probe SHA256 `6e63a0d9ebe05344a08aac5a22f3e38fa04757f73e951faa72e95a8eab217e63`.
Start exited 59 when a tentative flag update did not read back as 9.
The actual retained mailbox WAL contains only two accepted entry/meta
transactions, with flags=0. The preceding `replace_flags(1,5)` had
reported success but left no flag update record.

At the same source, `PureDatabase._do_update` asks
`_extract_pk_eq_params` for the WHERE key before evaluating SET
assignments. In `row_value_helpers.spl`, `_check_pk_eq_op_params`
uses `params[0]` for a WHERE placeholder. For
`UPDATE mailbox_entries SET flags = ? WHERE uid = ?` with values
[9,1], the fast path looks up UID 9, not UID 1; a missing row returns
Ok(0). A different existing UID could be selected, so this is not a
valid provider behavior. The mailbox wrapper previously discarded the
affected count.

Required shared regression: two rows with different keys; update with
both SET and WHERE placeholders, assert affected count 1 and exact
target/non-target before/after values, then reopen and verify durability.
Cover multiple SET placeholders and non-PK predicates, rollback and
prepared reuse. The unmerged sixth-attempt mailbox source `44e2ed8ffb5` uses the
preexisting typed `update_value_by_key` API with explicit key/value
and checks the affected count and readback before commit. This does not fix general
SQL parameter binding.

Raw logs and private WAL retained in
`/home/yoon/dev/simple-completion-a7-mailbox-store-native-core-c`.
No shared DB correction or release PASS is claimed.

The same relevant `_do_update` call and `_check_pk_eq_op_params` implementation are present at release review pin `3b16bbc4b75758a818f93e8b97da297172cd017c` (physical `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/` owner). The expected general SQL contract is unchanged: placeholder binding follows statement occurrence order; SET values must not substitute for WHERE values. The typed helper's explicit key/value arguments are a narrow separate API, not a repaired SQL implementation. The sixth mailbox run later passed provisioning and failed an independent page assertion, with correct persisted rows; do not infer complete mailbox recovery from the typed update receipt. No seventh A7 repair cycle is authorized in this session.
