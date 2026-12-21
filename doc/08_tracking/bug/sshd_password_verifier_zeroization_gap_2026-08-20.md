# SSHD password verifier zeroization gap

Status: Open, production password authentication fail-closed.

`src/os/apps/sshd` has no compiler-resistant pure-Simple wipe primitive proven
for password and KDF temporary buffers. The existing byte-list wipe helpers are
crypto-module-local and are not admitted as a general credential contract.
PBKDF2-HMAC-SHA256 is available in `src/lib/common/crypto/pbkdf2.spl`, but using
it for SSH password verification before a proven wipe would retain password,
salt, HMAC, and derived-key temporaries in an unbounded compiler-visible form.

Until a compiler-resistant wipe primitive and an SSH-specific verifier record
KAT are admitted, SSHD password authentication must return false. Public-key
authentication is unaffected. Do not restore plaintext password fields or
default credentials as a workaround.


---

## Lane disposition 2026-11-13 (p3-misc-b)

open fail-closed production gap (password verifier zeroization); owner: sshd/security lane - not a bounded side-fix.

---

## Update 2026-12-11 — fix implemented, verification pending

- The precondition "no compiler-resistant pure-Simple wipe primitive" no longer
  holds: `src/lib/common/crypto/secure_memory.spl` provides
  `secure_zero_u8_slots` (volatile `fill_span` + independent readback).
- Remaining zeroization gap found in current source: the legacy/console path
  `SshUserDb.authenticate_password` (`src/os/apps/sshd/ssh_auth.spl`, also used by
  the riscv32/riscv64 consoles) converted stored and given passwords into
  `[u8]` buffers and left them unwiped after the constant-time compare.
- Fix: `ssh_password_bytes_match_and_wipe(mut stored, mut given)` compares
  with `_blobs_equal`, then wipes both buffers via `secure_zero_u8_slots` on
  match and mismatch. `authenticate_password` now calls it.
- Spec: `test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl`
  `it "zeroes both password buffers after verification on match and mismatch"`.
- Verification status: the spec could not be executed on the Windows host —
  the only runnable binary (old seed `bin/simple.exe run`) rejects
  `@representation_boundary` used by `ssh_auth`'s transitive imports
  (`signature_sffi.spl`) and by `secure_memory.spl` itself; this is
  pre-existing (the existing six `it`s in that spec fail to load the same way).
  A self-contained seed proxy with the identical two-level `mut` + `fill_span`
  chain passed 1/1 (caller observed all-zero buffers, length preserved).
- Known limit: `text` values (`SshUser.password`, the `password_val` argument)
  are immutable and are not wiped by this change.
- Unchanged: production daemon password auth remains fail-closed
  (`ssh_session.spl` password branch); the SSH-specific KDF verifier record and
  KAT are still unadmitted, so this record must not be read as enabling
  password authentication.

---

## 2026-12-21 Verification Check (`wave-l3-p2-p3-seed-vp`, `linux_aarch64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b` (`<tip-seed>` `sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`).
- Buffer-wipe fix verified live: `test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl` now executes and passes `7/7` (`rc=0`) in default, interpreter, and strict JIT modes (the prior `@representation_boundary` seed blocker is resolved on `<tip-seed>`), and `test/01_unit/lib/crypto/secure_memory_fill_span_prevention_spec.spl` passes `7/7` (`rc=0`).
- **Reason kept `verification_pending`:** The SSH-specific KDF verifier record and KAT remain unadmitted, immutable `text` password fields (`SshUser.password`, `password_val`) are not wiped, and `src/os/apps/sshd/ssh_session.spl:437` keeps production daemon password auth fail-closed.
- Evidence: `doc/08_tracking/evidence/wave_l3_p2_p3_seed_vp_2026-12-21.md`.
