# Native SHA-512 leaves private seed words on the heap after signing

- **Status:** fixed for native x86_64 Linux signing on 2026-12-29; see [Fix](#fix-2026-12-29) for what is still open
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

## Also unwiped, from source review only

- `src/lib/common/crypto/ed25519_scalar.spl`: `sc_reduce` leaves the nonce in its limb array; `sc_muladd` leaves the
  reduced key, the nonce and their product. The nonce and one signature are enough to recover the key.
- `src/lib/common/crypto/ed25519.spl`: the projective nonce point and the temporaries of `ed_point_encode`.

## Fix 2026-12-29

- SHA-512 block and state words, and the PBKDF2 SHA-384/512 states, are `[u64]` arrays built from literals. The type
  alone is not enough: compiled by rc.87, `[0u64; n]` builds an array of tagged slots, and storing a word of 2^60 or
  more in one allocates an unsigned box (`rt_typed_words_u64_set`). A literal builds packed words. The first version of
  this fix used `[0u64; 16]` and still left seed words 1, 2 and 3 in such boxes.
- `sc_reduce` and `sc_muladd` wipe their limb arrays.
- Signing and public key derivation encode the point inside the wiped workspace. Only the public x and y leave it.

Evidence, same compiler and host as above:

- `test/01_unit/lib/crypto/native/secret_memory.shs` now also looks for the seed and both hashes as single 64-bit
  words, and for the keys and the nonce as bytes and as limbs. It scans all writable memory. The old code fails it with
  8 wrong lines. With the fix each of these is found 0 times.
- After 200 signatures, a heap scan finds no seed word and no integer box at all.
- SHA-512, SHA-384, SHA-512/256, HMAC, streaming and PBKDF2 output matches Python on about 1,050 inputs.
- Speed did not change: sign p50 1.2 ms, verify p50 13.4 ms.
- An independent review pointed out that `free` overwrites the first 16 bytes of a block, so the test could miss a freed
  secret. It now also searches the later bytes, and looks for the key times the public challenge. The merged code passes
  all 50 checks.

Still open:

- SimpleOS, bare-metal and wasm builds do not pack `[u64]` arrays at all (`packed_f64_lane_target_v1`), so wide words
  are probably still boxed there. Found by source review, not run. Measured since for the SimpleOS lowering:
  [freestanding_u64_literal_arrays_box_wide_words_2026-12-29.md](freestanding_u64_literal_arrays_box_wide_words_2026-12-29.md).
- `src/os/crypto/ed25519.spl` is a separate signer, used by the SimpleOS `sshd` and others. It wipes nothing: the seed
  hash, clamped key and nonce all stay in memory. `src/os` is frozen here, so the fix belongs in `simple-os`.
- The Ed25519 curve workspaces are created with `[0u64; n]`, which rc.87 does not pack. They are safe there only because
  their values stay below 2^60; the scan above found no box from them. Later compilers pack them on hosted targets.
- Callers of `sha512_bytes` and HMAC, and the streaming hasher, do not wipe their state.
- The interpreter and other targets were not checked. CPU registers were not checked.
