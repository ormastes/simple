# SSH AES-256-GCM SFFI decrypt collapses failure into an empty byte array
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: VERIFICATION-PENDING (2026-12-05) — v1 native exports removed; native/JIT proof still open (todo 905)
- Filed: 2026-08-27
- Severity: security boundary / cross-lane SFFI contract defect
- Scope: `rt_ssh_aes256_gcm_decrypt_packet`

## Evidence

The raw Simple declaration in
`src/os/apps/sshd/ssh_cipher_live.spl` returns `[u8]`, which has no failure
state.  The native Rust provider in
`src/compiler_rust/runtime/src/value/aes.rs` converts every invalid input or
authentication failure from `ssh_aes256_gcm_decrypt_packet_bytes` to
`empty_runtime_array()`.  The Rust interpreter handler in
`src/compiler_rust/compiler/src/interpreter_extern/simd.rs` independently does
the same with `unwrap_or_default()`.

The Simple wrapper currently interprets an empty result as
`Err("GCM packet decryption failed")`.  This is not a typed raw contract, and
it still represents a foreign failure as a fabricated ordinary value before
the wrapper happens to inspect it.  It also leaves native and interpreter
implementations independently responsible for retaining identical sentinel
semantics.

`rt_ssh_aes256_gcm_decrypt_packet_payload_len` returns `-1` on the same
failure class, but calling it before the payload function would decrypt and
authenticate the packet twice.  That is not an acceptable safety repair
because it adds avoidable crypto work and allocation pressure to the SSH hot
path.

## Required resolution

Introduce one canonical, single-pass v2 raw contract.  It must return an
explicit status plus an output descriptor (or an equally explicit tagged
descriptor), with these semantics:

```text
OK                 -> initialized authenticated payload
AUTH_FAILED        -> no payload
INVALID_ARGUMENT   -> no payload
INTERNAL_FAILURE   -> no payload
```

Generate or implement one lifting wrapper returning
`Result<[u8], SshCryptoError>` and make the old v1 raw entry unsafe-only during
migration.  Update all of the following from the same contract definition:

- Rust native provider/export;
- Rust interpreter extern registration/handler;
- JIT/native registration and dynload ABI metadata;
- Simple SSH safe wrapper and its raw declaration;
- negative conformance fixtures for malformed input and tampered tag.

The v2 implementation MUST decrypt/authenticate once per call, retain cached
typed dispatch, and add neither per-call hashing/signature lookup nor a second
payload copy beyond the already-required owned Simple result. A tagged array
carrier may append the status byte and let the Simple lift wrapper remove it
in place. It MUST NOT use empty arrays, `0`, `false`, or `nil` as failure
sentinels.

## Implemented containment (2026-08-27)

`rt_ssh_aes256_gcm_decrypt_packet_v2` now returns a non-empty tagged carrier:
invalid input is `[0x00]`, authentication failure is `[0x01]`, and success is
`[payload..., 0x02]`.  The Simple wrapper removes the trailing status with
in-place `pop()`, retaining the result array without a payload rebuild.  Native
Rust, the interpreter handler, the interpreter registry, runtime symbol list,
and JIT/native runtime-function table now name the same v2 symbol.  Legacy
interpreter registrations were removed, so old Simple source cannot dispatch to
the empty-array or `-1` handlers.

`sh scripts/audit/ssh-gcm-sffi-v2-authority.shs` passes.  The focused Rust
test is presently blocked before test execution by unrelated missing imports in
`src/compiler_rust/compiler/src/interpreter/expr/collections.rs` (`CompileError`
and `codes`); the workspace-wide formatter is also red from unrelated existing
formatting drift.  Consequently this is not a full runtime/JIT proof, and the
provider remains unsigned and unverified.

The SSH-cipher optimizer run reports 110 module-wide existing opportunities
(45 bounds-check, 27 dead-code, 18 loop-invariant, and 20 general); there is no
pre-change performance baseline, so it is not a regression claim.  The changed
success path is one raw invocation followed by O(1) in-place `pop()`.  No
dedicated SSH-GCM performance benchmark currently exists; add one before a
throughput or peak-RSS claim.

## Acceptance evidence

1. Native, interpreter, JIT/AOT, and sealed-dynload lanes yield the same typed
   error category for malformed key/IV/packet and tag mismatch.
2. A valid encrypted packet yields its exact payload, including the documented
   empty-payload policy if SSH packet rules ever admit it.
3. The v1 symbol cannot be called from safe Simple code.
4. A focused benchmark demonstrates one AES-GCM decrypt/authentication per
   successful or failing wrapper call, with no new per-call lookup, hash, or
   auxiliary allocation.
5. The provider remains unsigned/unverified until its exact artifact, ABI
   registry, and evidence manifest are admitted by the SFFI v2 loader policy.


## Update 2026-12-05 (lane sffi-crypto)

- The native Rust v1 exports `rt_ssh_aes256_gcm_decrypt_packet` (empty-array
  failure) and `rt_ssh_aes256_gcm_decrypt_packet_payload_len` (-1 failure), plus
  the `ssh_aes256_gcm_decrypt_packet_bytes` helper, are deleted from
  `runtime/src/value/aes.rs`, the `value/mod.rs` re-export and the
  `runtime_symbols.rs` list. Only the tagged v2 provider remains in native,
  interpreter, codegen table and symbol list.
- `scripts/audit/ssh-gcm-sffi-v2-authority.shs` now also asserts the native
  provider and runtime symbol list no longer carry the legacy names (audit now PASS, 21
  assertions).
- Rust tests: `ssh_v2_native_carrier_separates_invalid_auth_and_success`
  (runtime) and `ssh_gcm_v2_distinguishes_auth_failure_malformed_input_and_success`
  (interpreter extern) pin `[0x00]` / `[0x01]` / `[payload.., 0x02]`.
- Simple specs: `test/01_unit/os/apps/sshd/ssh_aes256_gcm_v2_typed_failure_spec.spl`,
  `test/02_integration/os/crypto/sffi_crypto_typed_failure_spec.spl`,
  `test/03_system/os/crypto/sffi_crypto_typed_failure_acceptance_spec.spl`.
- Still open (todo 905): native/JIT/sealed-dynload parity evidence, benchmark.

## Update 2026-12-09 (Wave 6 / TODO #905)

- Restored `src/os/apps/sshd/ssh_cipher_live.spl` `rt_ssh_aes256_gcm_decrypt_packet_v2` `@unsafe` contract note (`tagged [u8] carrier ([0x00] invalid, [0x01] auth failed, [payload..., 0x02] ok)`) and updated `scripts/audit/ssh-gcm-sffi-v2-authority.shs` and `scripts/audit/ssh-cipher-live-sffi-contract.shs` so both authority/contract audits PASS (`21/21` assertions).
- Fixed error-path empty-array allocation in `src/runtime/runtime_crypto_sffi_v2_impl.h` (`rt_tls13_aes256_gcm_encrypt` / `rt_tls13_aes256_gcm_decrypt`) to use `spl_crypto_make_bytes(NULL, 0)` consistently with tagged `[u8]` runtime arrays.
- Added Rust runtime symbol-table resolution test `runtime_symbol_table_crypto_v2_contracts_resolve_exact_providers` (`src/compiler_rust/runtime/src/lib.rs`) and JIT/AOT codegen ABI parity test `crypto_v2_sffi_abis_are_registered_exactly` (`src/compiler_rust/compiler/src/codegen/runtime_sffi.rs`).
- Verified `test/02_integration/runtime/sffi_crypto_v2_c_runtime_test.c` (`SFFI_CRYPTO_V2_C_RUNTIME_TEST PASSED (0 failures)`), `ssh_aes256_gcm_v2_typed_failure_spec.spl` (4/4), `ssh_aes256_gcm_v2_bench_spec.spl` (5/5), `sffi_crypto_typed_failure_spec.spl` (4/4), and `sffi_crypto_typed_failure_acceptance_spec.spl` (3/3).
