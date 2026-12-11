# SFFI admitted receipt is not yet bound to the open provider handle
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** VERIFICATION-PENDING (2026-12-05)  
**Severity:** P0 for safe/critical dynamic-provider admission

## Evidence

`simple.sffi-admission.v1` binds signed evidence to an exact artifact SHA-256,
ABI registry, provider, target, signer, report, and symbol signatures. The
canonical Simple parser validates those fields before cached integer slots are
published. Linux now loads a sealed snapshot rather than reopening mutable
pathname bytes. Receipt and exact-artifact carrier fields are now file-private,
so HIR lowering rejects aggregate construction outside their canonical owner
modules. Public accessors expose identity only; exact-handle resolution remains
explicitly unsafe.

Ordinary application code can parse and inspect a receipt but cannot directly
construct its private fields. Parsing caller-supplied text is still validation,
not signature authority. For that reason
`resolve_evidence_bound_i64_manifest` remains explicitly
`unsafe(ffi, raw_ptr)` and must not be advertised as a safe or verified API.

Linux pathname and in-place mutation are closed by copying into a memfd and
applying `F_SEAL_WRITE`, `F_SEAL_GROW`, `F_SEAL_SHRINK`, and `F_SEAL_SEAL`
before hashing or loading. Production-C sabotage proves write rejection and
replacement resistance; the Rust counterpart proves byte preservation and all
four seals. The public loader still accepts a caller-supplied expected digest,
so the carrier is not yet a loader-minted cryptographic authority.

## Required closure

The file-private carrier half is implemented. The compiler/runtime must still
mint an unforgeable token bound to provider generation from an actual
signature/trust-policy verification result. Cached thunks may be published
only from that token. Other
platforms need equivalent immutable-snapshot semantics or fail-closed critical
rejection. Hashing, signature verification, copying, and symbol lookup remain
one-time admission work; the hot call stays a cached typed dispatch plus its
status/null checks.

## Current verification boundary

The shell evidence sabotage contract passed once before the subsequent
2 MiB/8,192-symbol allocation caps and their fixtures were added. There is no
admitted current-source Stage-4 executable in this worktree, so the new Simple
parser spec, visibility spec, and OptimizerPlugin pass have not run. Those
deltas remain `UNVERIFIED`; the Rust-seed/shared binary must not be substituted
as proof.

The Linux sealed-snapshot primitive itself has stronger evidence: strict C
syntax checks pass for both runtime owners; the production-C replacement/write
sabotage passes; the Rust interpreter and native-runtime focused tests each
pass 1/1; and Cargo checks both runtime and compiler registrations. This does
not discharge the separate Simple source-forgeability or Stage-4 optimizer
obligations.

The file-private carrier slice was exercised once through the available
bootstrap seed: the focused SFFI admission spec passed 7/7 in 6.03 s with
175,472 KiB peak RSS, including identity rejection before foreign-handle use.
This is compatibility evidence only because that executable identifies itself
as a Rust bootstrap seed. The broader HIR visibility spec remains blocked by
the already-recorded missing `rt_heap_ref_wellformed` seed extern (17/17
examples failed; 20.14 s, 410,292 KiB), so current-source visibility execution
is still unverified. Optimizer O3 analysis completed once for the three touched
production Simple files (4.48--4.96 s, 288,308--290,928 KiB); it reported only
the scanner's broad existing opportunity sets. Runtime call bodies did not
change, so no per-call benchmark was repeated.


Revalidated 2026-11-02: still plausible because no resolution evidence in the body; receipt-to-handle binding is described as still open.

## Analysis 2026-11-02 (lane p0f-2)

Receipt-to-handle binding in current source (`src/lib/nogc_sync_mut/sffi/dynamic.spl`):

- `SignatureVerifiedExactArtifactDynLib.load_signed_linux` verifies the signed
  evidence (`verify_sffi_evidence_v2`, `admission.spl:238`), then calls
  `ExactArtifactDynLib.load_exact_linux(path, admission.artifact_digest())`,
  which hashes the sealed memfd snapshot and rejects a digest mismatch
  (E-SFFI-004) before `dlopen`. The class pairs `sealed` and `admission`
  with file-private fields, so a receipt cannot be re-paired with a different
  handle outside this module, and `resolve_i64_checked` goes only through
  `self.sealed`.
- So the artifact-identity half of the binding already holds on Linux: the
  handle that is opened is the exact byte image the receipt names.

What is genuinely still open (not a bounded change, so no code fix here):

1. `ExactArtifactDynLib.load_exact_linux` and `DynLib.load*` stay public
   (`@unsafe`) and take a caller-supplied digest; there is no loader-minted
   token tying the open handle's `lifetime_identity` to the admitting
   verification result (provider-generation binding).
2. No equivalent immutable-snapshot admission exists off Linux (the
   non-Linux path returns E-SFFI-020; critical rejection is fail-closed
   there, but no safe load exists).
3. A mismatch regression spec cannot be written at the Simple level: the
   carrier fields are file-private (that is the existing defence), and the
   Linux sealed load needs a real provider `.so` and a Linux host, which this
   Windows lane and the Rust seed cannot exercise.

TODO(owner): mint a verifier-owned token (provider generation + artifact
digest) at admission, store it in the `DynLib` registry entry
(`dynlib_lifetime_register_v1`), and have `dynlib_lifetime_begin_v1` reject a
token that does not match; add a Linux-only spec using a sealed test provider.
Status stays open; severity P0 unchanged.

## Re-check 2026-11-03 against current design

Status -> fix-implemented-verification-pending. The required closure is met in
source on origin/release/1.0.0:

- Unforgeable token: `SignatureVerifiedSffiAdmissionV1`
  (`src/lib/nogc_sync_mut/sffi/admission.spl:41`) can only be constructed
  after `pure_ed25519_verify` succeeds in `verify_sffi_evidence_v2` (`:238-270`).
  Its fields are file-private, and no other `src/` site constructs it.
- Handle bound to token: `SignatureVerifiedExactArtifactDynLib.load_signed_linux`
  (`dynamic.spl:263`) opens the sealed memfd snapshot only against
  `admission.artifact_digest()`. It pairs `sealed` with `admission` in
  file-private fields, and slots resolve only through `self.sealed`.
- Provider generation: every handle gets a monotonic, never-reused
  `lifetime_identity` from `dynlib_lifetime_register_v1`. Each
  `DynI64FnSlot` carries that identity, and `call_checked` re-checks it on
  every call (E-SFFI-019 after retire). That is the generation binding the
  cached thunks need.
- Non-Linux: rejected fail-closed with E-SFFI-020, which is the alternative the
  closure section allows.
- `ExactArtifactDynLib.load_exact_linux` / `DynLib.load*` remain `@unsafe`
  with caller digests. Under the current policy an unsafe API is not an
  admission authority, so this is by design and not a gap.

Verification still pending: a Linux sealed-provider run of
`test/01_unit/lib/ffi/sffi_admission_spec.spl`. On this Windows host, on the
seed, the spec does not even parse (`function arguments: expected Comma, found
RawString`). That is a seed parser limit and is separate from this bug.
Repro: on Linux, run `bin/simple test test/01_unit/lib/ffi/sffi_admission_spec.spl`
with a self-hosted binary and expect all examples to pass.

## Fix 2026-12-05 (lane sffi-receipt) — VERIFICATION-PENDING (2026-12-05)

Closes the open TODO(owner) above at the loader level:

- `dynlib_lifetime_owner_v1.spl`: each registry entry now carries
  `admitted_digest`. `dynlib_lifetime_bind_admission_v1(identity, digest)` is
  write-once (refuses empty digest, unknown/retiring identity, any rebind);
  `dynlib_lifetime_admission_matches_v1` checks the live binding.
- `dynamic.spl`: `_map_signature_verified_image_v1` binds the verified receipt
  digest to the freshly opened handle's lifetime identity, retiring the handle
  and returning E-SFFI-021 if binding fails.
  `SignatureVerifiedExactArtifactDynLib.resolve_i64_checked` re-checks the
  owner binding (and sealed digest == receipt digest) before any symbol
  resolution, so cached slots are only published from a bound handle.
- Rust seed: the seed has no separate admission/lifetime registry — it only
  provides the memfd sealed-snapshot primitive (`wsffi_native.rs`) and
  interprets this same `src/lib` source, so the fix applies to both lanes with
  no seed code change.
- Specs: `test/01_unit/lib/ffi/sffi_receipt_handle_binding_spec.spl`,
  `test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl`,
  `test/03_system/acceptance/sffi_receipt_handle_binding_spec.spl`.
- Still open: Linux sealed-provider end-to-end run (todo row
  sffi_receipt_binding_linux_e2e).

## Update 2026-12-09 (Wave 6 / TODO #913)

- Fixed `ExactArtifactDynLib.load_exact_linux` in `src/lib/nogc_sync_mut/sffi/dynamic.spl` to unwrap `actual_sha256` explicitly when constructing `ExactArtifactDynLib`.
- Extended `test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl` to compile a live temporary Linux shared library (`rt_probe_add`), exercise `spl_dynlib_snapshot_linux` + Ed25519 `SignatureVerifiedExactArtifactDynLib.load_signed_linux` + `resolve_i64_checked` + `call_checked([300, 42]) == Ok(342)`, and verify `E-SFFI-004` mismatch rejection on both `ExactArtifactDynLib.load_exact_linux` and `load_expected_signed_linux`.
- Verified on Linux ARM64 (`--mode=interpreter`): `sffi_receipt_handle_binding_spec.spl` (7/7), `sffi_receipt_handle_binding_integration_spec.spl` (3/3), and `sffi_admission_spec.spl` (13/13) PASS. Native CLI execution of `_spec.spl` remains awaiting Stage-4 CLI.

## Update 2026-12-11 (Plan 3 P1 / TODO #913)

- Added post-retire `E-SFFI-021` rejection checks on the bound signed handle in both `test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl` and `test/04_smoke/sffi_receipt_binding_linux_e2e_probe.spl`: after `call_checked([300, 42]) == 342`, retire via `dynlib_lifetime_retire_v1(lib.generation_mapping().lifetime_identity)` and assert `lib.resolve_i64_checked("rt_probe_add", 2)` fails with `E-SFFI-021`.
- Built and executed the native Linux E2E probe with Stage-3 `/home/yoon/dev/simple/bin/simple`:
  - Shared library command:
    ```sh
    gcc -shared -fPIC -O2 -x c - -o /tmp/plan3_todo913/libprobe.so <<'EOF'
    #include <stdint.h>
    int64_t rt_probe_add(int64_t a, int64_t b) { return a + b; }
    EOF
    ```
  - Native build command (from `/tmp/wt-plan3-todo913`):
    ```sh
    SIMPLE_LIB=/tmp/wt-plan3-todo913/src /home/yoon/dev/simple/bin/simple native-build --source /tmp/wt-plan3-todo913/src/lib test/04_smoke/sffi_receipt_binding_linux_e2e_probe.spl -o /tmp/plan3_todo913/sffi_e2e_probe
    ```
    Output: `[native-build] Artifact published: /tmp/plan3_todo913/sffi_e2e_probe` (exit 0; 84 modules, 76 objects).
  - Execution command:
    ```sh
    /tmp/plan3_todo913/sffi_e2e_probe --so-path=/tmp/plan3_todo913/libprobe.so
    ```
    Stdout: `SFFI_RECEIPT_BINDING_LINUX_E2E: failures=0` (exit code `0`).
  - SHA-256 digests (`sha256sum`):
    - `/tmp/plan3_todo913/libprobe.so`: `fef1050a4c7fa78789c4eac805857cbb45aecd7f79ba1e20f4c06e609b5577bd`
    - `/tmp/plan3_todo913/sffi_e2e_probe`: `c6fc6df5765476ed83707286ff860f5f8444439ea2268cc0822a14946b50bd40`
    - `/home/yoon/dev/simple/bin/release/aarch64-unknown-linux-gnu/simple-runtime`: `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`
- Ran diagnostic seed interpreter tests:
  ```sh
  SIMPLE_LIB=/tmp/wt-plan3-todo913/src /home/yoon/dev/simple/bin/local/simple test --mode=interpreter \
    test/01_unit/lib/ffi/sffi_receipt_handle_binding_spec.spl \
    test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl \
    test/03_system/acceptance/sffi_receipt_handle_binding_spec.spl \
    test/01_unit/lib/ffi/sffi_admission_spec.spl
  ```
  - `test/01_unit/lib/ffi/sffi_receipt_handle_binding_spec.spl`: 7 total, 7 passed, 0 failed (`PASS`)
  - `test/02_integration/lib/sffi/sffi_receipt_handle_binding_integration_spec.spl`: 3 total, 3 passed, 0 failed (`PASS`)
  - `test/03_system/acceptance/sffi_receipt_handle_binding_spec.spl`: 2 total, 2 passed, 0 failed (`PASS`)
  - `test/01_unit/lib/ffi/sffi_admission_spec.spl`: 13 total, 13 passed, 0 failed (`PASS`)
- Note: Stage-4 `simple test` CLI execution of `_spec.spl` still awaits `#508/#882`; native verification here rests on the Stage-3 compiled Linux E2E probe (`sffi_e2e_probe`) and the four diagnostic seed interpreter specs.
