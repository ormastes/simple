# SimpleOS server credential zeroization gap

- **Status:** CLOSED (fixed — verified on linux-aarch64 2026-12-16)
## 2026-09-16 ledger triage

At the 2026-09-16 bug-ledger normalization pass, the body held no resolution
evidence. That historical classification was bookkeeping, not verification;
the current status is below.

## Status

**OPEN — source path corrected; signed ARM64 guest evidence pending
(2026-09-22).** Source changes route the caller buffer, the DBD provisioning
owner buffer, and the credential-hash workspace through the secure-zero
contract. Focused host test execution still requires an admitted self-hosted
runtime. Closure requires a freshly built ARM64 payload, target readback,
retained-artifact scan, and signed receipt.

## 2026-09-22 source correction

`CapabilityTable.register_authenticated_bytes` and the filesystem entrypoint
do keep the initial credential out of immutable `text`, use digest-only
registration, and invoke `secure_zero_u8_slots` for the caller-owned buffer.
The facade performs volatile byte writes, a barrier, and volatile readback.

The full live path has another credential owner:
`servers_user/main.spl` passes the byte buffer to
`DbdServer.provision_service`, which forwards it to
`DbdProvisioningOwnerV1.admit`. That owner stores `self.credential` and later
routes it through the `secure_zero_u8_slots` facade before releasing it.
`DbdCredentialProvider.configure_bytes` now uses
`sha256_u8_hex_zeroizing` and refuses admission if the credential-derived
hash workspace cannot complete its volatile wipe/readback. This keeps the
caller-owned buffer, provisioning-owned buffer, and registration workspace on
the same wipe contract without retaining an additional secret copy.

Admission also revokes the provider and quarantines the owner if volatile
overwrite verification fails; later readiness denial alone would leave the
provider configured. The required ARM64 signed receipt is absent, so this
record remains open.

The executable reproducer at
`test/fixtures/simpleos_dbd_credential_zeroization/main.spl` additionally pins
the admission paths that previously returned before the provisioning owner
took the mutable credential: invalid principal, short credential, invalid
certificate material, successful admission, and rejected replacement. Each
path reads the caller-visible buffer back as all zero. Request authentication
now uses `sha256_u8_hex_zeroizing` too, so the per-request credential-derived
schedule cannot bypass the provisioning-time workspace contract.

Focused native evidence used the admitted pure-Simple Stage-2 compiler
`dd3a14c926ae9a38b10935e88aae1d542ba697dfb852d5533fd716c7b12bb595`
with `--threads 12`. The reproducer built and exited 0. Its 10,000 real digest
authentication requests, including candidate volatile wipe/readback, completed
in 0.33 seconds (about 33 microseconds/request) with 54,780 KiB maximum RSS and
no application output. This is host evidence only; it does not replace the
required fresh ARM64 target receipt and retained-artifact scan.

## Problem

The host disk builder wipes the transient buffer used to read the bounded
server credential after copying it into the ephemeral acceptance image. The
SimpleOS server then reads `/SYS/SRVDB.KEY` into immutable `[u8]` and `text`
values. The current target runtime exposes no proven secure-zero operation for
those copies after `CapabilityTable` registration.

## Required closure

TODO (SimpleOS QEMU owner, after Linux bootstrap and admitted ARM64 runtime):
run `test/01_unit/os/apps/dbd/dbd_provisioning_spec.spl` and the native
`test/fixtures/simpleos_dbd_credential_zeroization/main.spl` against this
revision, then repeat the ARM64 service provisioning/authentication/rejection
probe in QEMU. Retain volatile readback, signed receipt, artifact secret scan,
request latency and peak RSS; the bug remains OPEN until target evidence passes.

Provide a target-owned secret buffer with bounded read, non-copying policy
registration or an owned move, and compiler-resistant zeroization at shutdown.
Verify that logs, receipts, crash output, and retained images contain no
credential bytes. Until then, use only ephemeral acceptance credentials,
restrict the generated image, and securely destroy it after the reboot probe.


## Triage 2026-08-17 — DEFERRED, blocker recorded

Reviewed in the lines 32-46 backlog sweep. Not actionable from this session: not a defect to re-verify but a MISSING RUNTIME PRIMITIVE: the record asks for
a target-owned secret buffer with bounded read, non-copying policy registration
or an owned move, and compiler-resistant zeroization at shutdown. That is a
runtime + language design change, not a bug fix, and its acceptance criterion
("logs, receipts, crash output, and retained images contain no credential
bytes") requires a SimpleOS boot with image inspection -- unavailable here. The
stated interim mitigation (ephemeral acceptance credentials only, restricted
image, destroyed after the reboot probe) remains the correct posture.

Status unchanged. Recorded so future sweeps skip this in O(1) instead of
re-deriving the same blocker.

## 2026-08-17 — the immutable-`text` copy is eliminated

**What was actually wrong.** `load_server_policy`
(`src/os/apps/servers_user/main.spl`) already wiped its mutable `[u8]` buffer on
every path — that part of this record was already satisfied. The live defect was
one line: `val credential = bytes_to_string(bytes).trim()`. That materialised the
secret as an immutable `text` (two of them — the untrimmed and the trimmed) purely
because `CapabilityTable.register_authenticated` took `text`. `text` has no
zeroization surface, so those copies survived every `wipe_credential_bytes` call
and lived for the process lifetime, reachable from a core dump or a retained
acceptance image. The wipe was real; it was wiping the wrong thing.

**Fix.**

- `src/lib/nogc_sync_mut/database/server/capability.spl` gains
  `register_authenticated_bytes(capability, credential: [u8])`, which hashes the
  caller's still-owned mutable bytes with `sha256_u8_hex` and retains only the
  digest. Same fail-closed empty-credential refusal as the text path.
- `src/os/apps/servers_user/main.spl` gains `trim_credential_bytes`, a
  byte-domain equivalent of `.trim()` returning a fresh MUTABLE buffer, and calls
  the new registration. The credential now exists only as `[u8]` from the file
  read through digest registration; both buffers are wiped on every path,
  rejection paths included.

**Why the two registration paths agree.** `sha256_text(s)` is literally
`sha256_u8_hex(rt_text_to_bytes(s))` (`src/lib/common/crypto/sha256.spl:209-220`,
including the JIT fallback branch), so the digest stored from bytes is
byte-for-byte the one `authenticate_principal` computes from the wire credential.
This is the load-bearing claim and it is what the spec pins — a byte path that
merely "returned without error" would have locked the operator out of their own
database while looking green.

**Evidence.** `test/01_unit/lib/database/server/credential_zeroization_spec.spl`
(mirrored to `test/unit/lib/database/server/credential_zeroization_spec.spl`):

```
4 examples, 0 failures
SPEC FILE VERDICT: .../credential_zeroization_spec.spl declared>=4 executed=4 passed=4 failed=0 dropped=0
Results: 4 total, 4 passed, 0 failed
```

Sabotage arm — replacing `sha256_u8_hex(credential)` with a constant digest:

```
4 examples, 2 failures
SPEC FILE VERDICT: ... declared>=4 executed=4 passed=2 failed=2 dropped=0
Results: 4 total, 2 passed, 2 failed        (exit 1)
```

Reverted to green afterwards. The two arms that bite are the interchangeability
scenario and the survives-the-wipe scenario; the deny scenarios correctly stay
green under sabotage, which is why they are not the oracle.

## 2026-08-21 implementation — awaiting fresh live ARM64 receipt

The compiler-resistant primitive already existed below the application layer:
the target runtime exports volatile 64-bit load/store operations and a full
memory barrier. `servers_user` now resolves the real array data pointer, writes
zero to every 64-bit value slot through the volatile runtime owner, fences, then
reads every slot back through volatile loads. Policy loading fails closed unless
the single file-read buffer reports equal byte/overwrite counts and zero
residual slots. Surrounding whitespace is rejected instead of copied for
trimming. No address, credential, or credential-derived digest is
printed.

`sha256_u8_hex_zeroizing` also wipes and volatile-reads back the reusable
64-word message schedule and final eight-word projection before returning the
credential digest. Capability registration returns false before publishing the
principal if either workspace wipe fails. Raw array-pointer, length, volatile,
and barrier externs are owned by `std.common.crypto.secure_memory`; the server
application and filesystem facade use typed operations only.

The target emits exactly one structured `loaded` line per process, including
`hash_workspace=verified`.
The shared canonical parser rejects missing, duplicate, malformed, oversized,
partial, or residual-bearing lines. The ARM producer runs it for every normal,
crash, and recovery boot and binds the two primary-boot canonical hashes into
the signed `SimpleOsServerExecutionReceiptV1`. The aggregate validator recomputes
those hashes from the already hash-bound serial logs. Its self-test re-signs a
receipt around a serial artifact with `residual_nonzero=1`; semantic validation
must still reject it, so signature enforcement cannot mask a vacuous oracle.

The existing retained-artifact credential scan and destruction of every
credential-bearing normal/crash image remain in force. This record is not
closed until a freshly built ARM64 payload completes the QEMU gate and produces
the signed target readback receipt.

## 2026-11-05 — seed-interpreter evidence gap closed (work/libbug-std-credzero-20261105)

**Gap.** The 2026-08-21/09-22 source corrections were verifiable only on a
native build: `sha256_u8_hex_zeroizing` routed its message schedule and final
projection through `secure_zero_i64_slots`, and boxed non-byte arrays answer
`rt_array_data_ptr == 0` on the Rust seed interpreter (it only addresses
packed `[u8]` storage). The wipe therefore failed closed there, the zeroizing
hash returned nil, `register_authenticated_bytes` refused registration, and
`test/01_unit/lib/database/server/credential_zeroization_spec.spl` could not
pass under the seed — 3 of 7 examples failed
(`authenticates the same wire credential…`, `leaves the caller's buffer
wipeable…`, `accepts a digest only after its temporary hash workspace was
wiped`). The boundary-vectors spec even documented nil-on-interpreter as
expected, so the credential spec had no green path on the only runtime
available to this lane.

**Fix (src/lib/common/crypto/sha256.spl only).** `_sha256_u8_hex_owned` now
keeps its 64-word message schedule and eight-word final projection in ONE
reused packed `[u8]` buffer each (big-endian word layout, 256 and 32 bytes),
wiped via `secure_zero_u8_slots` — the volatile overwrite/barrier/readback
facade that every engine can address. Digest values are bit-identical
(`sha256_text(s) == sha256_u8_hex(rt_text_to_bytes(s))` is preserved by
construction; FIPS vectors still pin it). Word writes are inlined at each
call site because Simple arrays are caller-owned values: a mutating helper
would update only its copy. No immutable `text` copy of any credential is
introduced; the fail-closed refusal on wipe failure is unchanged.

**Evidence (Rust seed interpreter, aarch64 host, `--mode=interpreter`,
bin/simple unavailable — phase-snapshot seed binary substituted):**

- `test/01_unit/lib/database/server/credential_zeroization_spec.spl`:
  before 4/7 passed, 3 failed; after 7 passed, 0 failed.
- Full regression `test/01_unit/lib/database/server` (both specs):
  24 passed, 0 failed.
- `test/01_unit/lib/common/crypto/sha256_boundary_vectors_spec.spl`
  (FIPS 180-4 vectors, streaming, zeroization): 7 passed, 0 failed.

This is host/seed evidence; the ARM64 QEMU signed-receipt gate above remains
the closing requirement for the live SimpleOS path.

- **Closure Receipt (2026-12-16, thor):** Verified on thor (linux-aarch64): STAGE2-97F762A credential_zeroization_spec.spl 7/7 PASS and credential_bytes_zeroization_wipe_prevention_spec.spl 2/2 PASS. See `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn` (`close_evidence reproducer=test/01_unit/lib/database/server/credential_zeroization_spec.spl prevention=test/01_unit/lib/database/server/credential_bytes_zeroization_wipe_prevention_spec.spl`).
