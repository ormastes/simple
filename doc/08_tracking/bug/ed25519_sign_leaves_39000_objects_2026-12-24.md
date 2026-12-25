# One Ed25519 signature leaves about 39,000 objects behind

- **Status:** open
- **Severity:** P3, performance
- **Where:** `jwt_sign_eddsa_v1` in `src/lib/common/jwt/eddsa.spl` and the
  Ed25519 code below it
- **Shown by:** `test/03_system/ssod/event_walk_native.spl` (first line, rows `signature`)

## What was measured

Native, rc.78 compiler, linux-aarch64, 2026-12-24, on a host with a load of about 60.
Two signatures of an ssod token leave 78,622 heap objects and 6,138,688 bytes in
their buffers: about 39,000 objects and 3 MB for each. Making the two signatures
takes 41 to 46 ms of processor time (median of 15). Freeing what they left takes
another 18 to 20 ms, whether 0 or 4,096 logins are held.

So nearly a third of the cost of a signature is freeing its own temporaries. In a
program that does not free at the end of an event they stay for good.

ssod issues at most 13 to 15 token pairs for each second of processor time for this
reason.

## Not known

Which objects these are. Likely are the arrays of the field arithmetic, one for each
operation; nobody has looked. A signing workspace that is used again, as the
password check has one (`account_password_workspace`), would avoid them.
