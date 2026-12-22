# TODO: host identity private-store adapter and authenticated enrollment

Status: OPEN. Public parsing, fingerprint comparison, public registration
request export, generation and persistent pin installation are source
implemented. Authenticated public-key send/receive through the fixed SSH gateway
is source implemented; uploads remain pending administrative grant. The retained
platform-store implementation is merged in [PR #9485](https://github.com/ormastes/simple/pull/9485).
Shared server/key commands and protected profile installation are merged in
[PR #9502](https://github.com/ormastes/simple/pull/9502) and
[PR #9515](https://github.com/ormastes/simple/pull/9515).
Runtime verification: NOT_RUN. Live setup: NOT_APPLIED. These source merges do
not close the qualification, administrative enrollment or stronger storage work below.

Protected SSH profile installation is source implemented with canonical-content
`.profile` references and transport preflight. Windows external SSH transport
projection remains unqualified; native `GLOBAL??` persistence does not authorize
rewriting a path into the ordinary drive namespace. Key/pin receipts preserve
observed publication and logical references when the dedicated validated
projection-unavailable result occurs; profile setup requires projection before
publication. Qualify this boundary with actual namespace-rebinding evidence
before enabling Windows external SSH paths.

## Minimal private store qualification

- Qualify the generic retained POSIX private-store writer anchored to validated
  directory ancestry and effective UID ownership; directory mode 0700, file
  mode 0600 before any private bytes. Reject links, unexpected ownership,
  untrusted writable ancestors, replacements and changed identity metadata.
- Qualify reuse of the Windows protected-root/private-file owner from
  `43d32352d40d5f3a72f218c63a26865354400f75`; use its ACL/security_current,
  create_private_stage, seal and publish_no_replace methods. Do not interpret
  Windows chmod success or POSIX mode bits as proof of private ACLs.
- Publish private key, public metadata and immutable trust binding with an
  explicit crash recovery/uncertainty contract. Preserve unresolved cleanup
  owners until close/discard is confirmed. Never overwrite an existing
  reference, follow a symlink, or accept private output in logs/config/replies.
- Map each shared `secret://` reference to exactly one identity/profile for
  Simple, Orchestrator and Caret, with separate `trust://` server-host-key pins.
  Atomically reject conflicting alias bindings. Shared reference equality is
  not evidence of possession, enrollment or server authorization.
- Qualify the existing pure Ed25519 implementation and the internal OpenSSH
  private wire codec against an independent OpenSSH implementation. Verify
  private seed/public consistency, none/none KDF fields, nkeys, checkints,
  length fields, Ed25519 64-byte seed-plus-public field and block padding.
  Current implementation invokes no key-generation subprocess and has no
  external child-pathname handoff. Never derive a private key from text/time.
- User text/current time should affect only sanitized naming metadata. Obtain
  all private entropy from the OS CSPRNG; do not accept plaintext passwords.
- Pin an explicitly supplied offline server SSH key after independent expected
  fingerprint comparison. Read existing pins through retained authority;
  changed keys hard fail, including concurrent publication conflicts. Rotation
  requires a separate explicit verified administrative operation.

## Later OS secret storage

- TODO: macOS Keychain binding with narrow application access and opaque refs.
- TODO: Windows DPAPI/key protection or suitable native key storage; preserve
  protected file/root ACLs and retain private material outside ordinary config.
- TODO: Linux Secret Service/libsecret or approved keyring integration with
  explicit locked/unavailable behavior. No plaintext fallback on unlock failure.
- TODO: avoid immutable entropy-hex and private-PEM text intermediates; add a
  checked OS byte-buffer entropy owner, locked storage and complete crypto
  intermediate cleanup with evidence. Current best-effort mutable buffer wipes
  do not prove complete RAM erasure or protection from swapping/core dumps.

## Administrative grant and executable gates

- Integrate an explicit administrative grant policy beyond the existing
  authenticated pending-public-registration gateway. Pending receipts never
  authorize login, prove possession of a newly uploaded key or claim enrollment.
  Require a separately verified server grant before reporting enrollment.
  Current SSH authentication proves the existing login key only; avoid a
  redundant invented application challenge protocol.
- Test no-replace races, path swaps, symlinks/reparse points, invalid owner/ACL,
  permissions before data, failed fsync/close/discard, output limits/timeouts,
  existing/changed pins, conflicting aliases and secret-free diagnostics.
- Run the identity unit spec with an independently admitted self-hosted runtime.
  Add actual POSIX and Windows private-store/provider evidence before claiming
  production qualification. An export-only response is not enrollment proof.
- Run exchange unit/system/provider acceptance with installed controller
  allowlists, independent expected fingerprints, correlated request receipts,
  exact idempotent pending records, changed-pin refusals and transport/store
  cleanup ownership. Qualify the actual authenticated SSH send/receive path;
  authored callback code is not successful live-exchange evidence.

## 2026-12-22 — first live Linux run of the retained store (Rust seed, diagnostic)

Host `thor` (Linux aarch64), seed sha256 `ff153e6b44e2671e6d658796214e49bc480986dabc777b7d80d3321064e531d4`. The Linux store is
implemented; `identity-store-host-unsupported` is only its non-Linux arm.
Fixtures were disposable directories under a 0700 parent in the user's home
(every ancestor owned by the user or root, no group/other write), removed after
the run. The store root and its `journal` were created 0700 beforehand.

| Spec | Result |
|---|---|
| `host_identity_store_profile_locator_v1_spec` | 3/3 PASS |
| `host_identity_store_v1_spec`, unsafe ancestry and unsafe leaf examples (run alone) | 2/2 PASS |
| `host_identity_store_v1_spec`, persist without replace | FAIL on the seed: no ABI contract for `fchmod` (`host_identity_store_linux_v1.spl:525`) |
| `host_identity_v1_spec`, `_store_text`, `_store_leaf`, `_store_secret_wipe` | 27/27, 2/2, 2/2, 3/3 PASS |

The seed interpreter dispatches a fixed libc list
(`src/compiler_rust/compiler/src/interpreter_extern/posix_abi.rs`,
`LINUX_NAMES`) that lacks `mkdirat`, `fchmod`, `linkat` and `unlinkat`, all
used by the store. So publication, no-replace and first-time root creation
cannot run on the seed. That stop happens while the store gate is held, so the
next example in the same process waits forever; run the spec with a timeout.

Next for Linux: add those four names to the seed list or use an admitted
self-hosted binary, then run the whole spec. Fixture variables:
`SIMPLE_HOST_IDENTITY_FIXTURE_ROOT`, `_FIXTURE_PUBLIC_LINE`, `_UNSAFE_ROOT`
(below a mode 0777 directory), `_UNSAFE_LEAF_ROOT` (`journal/b*64.key` is a
symlink), `_PROFILE_LOCATOR_ROOT`/`_LEAF` (`journal/<sha256>.profile`) and
`_PROFILE_UNSAFE_ROOT` (`journal/b*64.profile` is a symlink).
