# Native SHA-512 leaves private seed words on the heap after signing

- **Status:** open
- **Severity:** P1 for any process that holds a signing key
- **Found:** 2026-12-29, rc-1.0.0-rc.87 linux-x86_64 `native-build --release`, in the constant-time review of the Ed25519 speedup. Older than that change.

`sha512_family_absorb` (`src/lib/common/crypto/sha512.spl`) keeps its state and block words in `[i64]`. A native
store into that array boxes the value with `rt_value_int_wide` (`src/runtime/runtime_native.c`). A value that does not
fit in 61 signed bits goes into a separate `malloc` block, and the array holds a pointer to it.

1. **Residue.** `_pure_ed25519_sha512_secret` wipes the array slots, not the blocks they point to. After 200
   signatures with a known seed (`test/05_perf/security/ed25519_native_timing.spl`), a scan of writable memory at exit
   found seed words 1, 2 and 3 in plain form, all inside integer boxes. Word 0 fits inline and was not found.
   The scan looked for the big-endian-loaded words, which the seed array itself does not contain.
2. **Timing.** Whether `malloc` runs depends on the value. How much of this can be measured from outside is not known.

So the statement in [the 2026-11-20 update](host_identity_ed25519_std_temporaries_unwiped_2026-11-19.md) that the
state and block words are wiped does not hold for native builds. The interpreter and other targets were not checked.

**Likely fix:** keep the words in `[u64]`. The Ed25519 field workspace does, and compiles to plain 8-byte loads and
stores. The family API is shared with SHA-384, SHA-512/256, HMAC and PBKDF2 callers, so they change too.
Check with the same memory scan.

## Also unwiped, from source review only

- `src/lib/common/crypto/ed25519_scalar.spl`: `sc_reduce` leaves the nonce in its limb array; `sc_muladd` leaves the
  reduced key, the nonce and their product. The nonce and one signature are enough to recover the key.
- `src/lib/common/crypto/ed25519.spl`: the projective nonce point and the temporaries of `ed_point_encode`.
