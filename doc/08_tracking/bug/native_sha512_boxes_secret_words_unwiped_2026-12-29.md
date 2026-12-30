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
- ~~Callers of `sha512_bytes` and HMAC, and the streaming hasher, do not wipe their state.~~ Wiped inside the
  primitives since [the follow-up of the same day](#follow-up-2026-12-29-the-primitives-wipe-for-direct-callers).
- The interpreter and other targets were not checked. CPU registers were not checked.

## Follow-up 2026-12-29: the primitives wipe for direct callers

A caller of `sha512_bytes`, an HMAC or the streaming hasher had no way to wipe what these left behind. They wipe it
themselves now; results are unchanged.

- `sha512_bytes`, `sha384_bytes`, `sha512_256_bytes`: block words and state words.
- `hmac_sha512_bytes`, `hmac_sha384_bytes`, `hmac_sha512_256_bytes`, `hmac_sha256_bytes`: the hashed long key, the key
  block, both pad blocks, the inner digest and its copy in the outer message. They no longer copy the caller's key
  (`var k = key` did), and never write to it.
- `sha256_bytes`: the padded last block, the schedule and the digest words.
- `Sha512Hasher`: `update` compresses into the state of the hasher in place and wipes its block words; `finalize`
  wipes its copies (state, buffered bytes, block words) and still leaves the hasher unchanged, so it may be called
  again. `reset()` is the wipe of the hasher itself: it overwrites the state with the IV in place and zeroes the
  buffer. No new method was needed.

The wipes call the volatile `Array.fill_span` directly. Through `secure_zero_*_slots`, with its read-back and report,
a 64-byte `sha512_bytes` took 4.2 us instead of 3.2 us and a short HMAC-SHA-512 18.6 us instead of 14.5 us; with the
direct fill they take 3.3 us and 14.8 us (rc.87 native, best of three runs).

`test/01_unit/lib/crypto/native/secret_memory.shs` has a case for each of these except a direct
`sha256_bytes` (`hash_wipes_main.spl`). HMAC-SHA-256 covers its last block; the wipes of its schedule and digest
words have no test. rc.87
linux-x86_64 native: the code before this change fails 93 of 186 checks, all 93 in the new cases; with it all 186 pass.

Speed, rc.87 native, best of three runs against the code before (ns): SHA-512 64 B 3178 -> 3291, HMAC-SHA-512 64 B
14499 -> 14823, HMAC-SHA-256 64 B 36647 -> 37941, streaming SHA-512 64 B 6689 -> 5795, SHA-512 1 MB unchanged.
Averaged over four code placements (0, 16, 32, 48 bytes of padding, minimum of two runs each): SHA-512 64 B +2.0%,
HMAC-SHA-512 64 B +2.4%, HMAC-SHA-256 64 B +1.2%, streaming 64 B -14.9%, 1 MB +0.1%, PBKDF2 +0.3%, Ed25519 sign +1.0%
and verify +1.1%.

Ed25519 in the same benchmark binary is slower: sign 1.036 -> 1.086 ms (4.8%), verify 11.56 -> 12.33 ms (6.6%),
PBKDF2-SHA-512 2.5%. This is mostly where the linker puts the unchanged field code. The same objects relinked with
16 bytes of padding (the session coordinator's measurement, one core, minimum times):

| objects | `_x25519_fe_mul_at` at | sign us | verify us |
|---|---|---|---|
| before | 0 or 32 mod 64 | 1037-1039 | 11559-11678 |
| before | 16 or 48 mod 64 | 1085-1087 | 12412-12433 |
| with the wipes | 16 or 48 mod 64 (as built) | 1086-1090 | 12322-12563 |
| with the wipes | 0 or 32 mod 64 | 1057-1058 | 11886-11974 |

About 2 to 3% is left at equal alignment. No instruction of the 93 Ed25519 functions differs (4 differ in data
addresses only), so this rest is an unexplained placement effect; that is not proven.

Not wiped:

- The byte copy of the key or data that the text forms make: `hmac_sha256`, `hmac_sha512`, `sha512_text`,
  `sha512_256_text`, `sha384_text`. The caller cannot reach it; use the bytes forms for secrets.
- The copy of the caller's message that an HMAC makes behind the inner pad block. Wiping it costs a pass over every
  message. An HMAC over the word-level SHA-512 core, as PBKDF2 has, would not make that copy.
- HMAC-SHA-1 and HMAC-SHA3, `sha1_bytes`, the SHA-3 functions, and the other SHA-256 entry points
  (`sha256_u8_hex`, `Sha256Hasher`, `Sha256StreamV1`).
- A hasher that is dropped without `reset()`.
- Under `simple run` a plain array argument is a separate value in the callee, so the interpreter holds copies of
  inputs that library code cannot reach. Only native memory was searched.
