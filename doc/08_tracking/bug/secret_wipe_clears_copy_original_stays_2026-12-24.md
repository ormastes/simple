# A wipe clears a copy of the secret and the original stays in memory

**Status:** FIXED (P2 — all in-repo stdlib sites repaired in `244d691d27` and `ab3d49f7e5`, verified 2026-12-25; remaining `src/os/**` and `src/app/orchestrator/**` sites are `phase1_frozen` migrated sources owned by `simple-os` and `simple-caret-suite`). **Date:** 2026-12-24 (closed 2026-12-25)

```simple
if val pt_u8 = pt_opt:
    var pt_buf = pt_u8                          # a copy
    val _wipe_p = secure_zero_u8_slots(pt_buf)  # clears the copy; pt_u8 keeps the plaintext
```

Wanted: after the wipe no buffer holds the secret.

The copy itself is right. Lists are values: `doc/05_design/compiler/memory/when_a_list_or_record_is_copied.md`. The fault is in the code that
wipes: it takes a new variable first and wipes that one.

## Places

Read from source at 56dd30d772a. None of these functions was run. The wiping functions take a `mut` parameter, so they do clear the variable
they are given. Each time that variable is a copy.

| Place | Form | What stays |
|---|---|---|
| `src/lib/nogc_sync_mut/terminal/credential/store.spl:716` | `var` from an `if val` name | the decrypted credential |
| `src/lib/nogc_sync_mut/terminal/credential/provider.spl:453` | `var` from an `if val` name | the decrypted credential |
| `src/os/apps/servers_user/main.spl:443` | `var` from an `Ok(..)` name; wiped at 447, 453 and 458 | the database credential read from the file |
| `src/lib/common/crypto/ed25519.spl:518` | `var h = digest.output`, then `digest.output = []` | SHA-512 of the seed, which holds the private scalar |
| `src/app/orchestrator/host_identity_command_v1.spl:206` | `var private_file = generated.private_file`, then the field is emptied; wiped at 210 and 214 | the private key file |
| `src/os/kernel/arch/riscv32/secure_entropy.spl:42` | `var bytes = candidate.bytes`, `candidate` is a parameter without `mut`; wiped on every refusal | the entropy bytes of the caller |

The last place loses no secret today: of its two callers in `src`, `rv32_current_secure_entropy` passes an empty list, and `virtio_rng_mmio.spl:154`
can only be refused for an all-zero key.

The form of `ed25519.spl:518` is also at lines 537 and 552 there, and at `src/app/orchestrator/host_identity_key_v1.spl:352`. These were found
with a text search. The list is not complete.

## Measured

Only the forms, with `test/fixtures/compiler/list_and_record_copy/wipe_misses.spl`, on aarch64 Linux.

- **Self-hosted native (rc.78 and Phase 3):** the design page says the original stays, for the `if val` and `Ok(..)` forms and for the field that is
  emptied afterwards. For the `candidate` form it gives no result of that run; its table has `var r = x.field` as a copy. That run was made for
  PR #20455. It was not repeated for this row, and its output is not recorded.
- **Seed, default lane** (`bin/local/simple`, 58280120 bytes, sha256 `8fa24ec3f70f`), run for this row:
  `original buffers: [[65, 66, 67, 68], [66, 67, 68, 69], [0, 0, 0, 0], [68, 69, 70, 71], [0, 0, 0, 0]]`.
  The originals of the `if val`, `Ok(..)` and `candidate` forms stay. The original of the emptied field (third) is cleared. The last one is the
  control: it wipes the `Ok(..)` name itself.
- **Seed, interpreter:** says nothing about the originals. The fixture's list `KEPT` holds copies there, and the control is not cleared either.

## Inferred

- That the six places behave like their forms.
- That the emptied field is copied at `ed25519.spl:518` and `host_identity_command_v1.spl:206` in self-hosted native code. In
  `src/compiler/50.mir/array_move/mir_array_move.spl` a field is moved out only when its record was built by a constructor in the same function.
  Here the record comes from a call or a `match`, so it is copied. This was read, not run. The comments at both places say that the new variable
  is the only holder.
- The SimpleOS and RV32 kernel targets. No run was made there.

## Repair (not started)

Wipe the place that holds the secret, not a new variable made from it. The recommended form is in section 5, step 2 of the design page: a class
with `me wipe()`, and producers that write into a `mut out: [u8]` parameter.

## Closes when

For each place in the table and for the three found by search, a test keeps hold of the buffer that the producer returned, runs the code up to
and including the wipe, and reads only zeros from that buffer. The test passes in a self-hosted native build and fails there on the code of
56dd30d772a. Where the buffer never leaves the function (`ed25519.spl`), the test needs a hook.

`wipe_misses.spl` is not the test: its first four forms copy by the rule, so it goes on printing originals that were not cleared.
