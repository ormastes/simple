# Registry/package distribution work packages and acceptance ledger

Date: 2026-11-30. Target: user-authorized `release/1.0.0` work lane, landed
through reviewed PRs. Canonical contract:
[design](../../05_design/infra/simple_registry_package_distribution.md).
Companion executable and self-installing SPK proposal (WP6 adapter and v2 crypto contract, 2026-12-07):
[Complete executable and self-installing SPK in Simple](../release/1.0.0/complete_executable_and_self_installing_spk_2026-12-07.md).
User selected the supplied consolidated architecture. This ledger preserves the
full scope; incomplete rows must not become done marks through partial tests.

The public registry and development submodule landed through
[release-line PR #13033](https://github.com/ormastes/simple/pull/13033).
GitHub validated the exact [publisher submission](https://github.com/ormastes/simple_registry/pull/2)
and the trusted-main workflow produced the approved
[greeting namespace record](https://github.com/ormastes/simple_registry/pull/4).
The updated registry pin landed through [release-line PR #13116](https://github.com/ormastes/simple/pull/13116).
The package preview, both executable manual specs, and their companion manuals
landed through [release-line PR #13037](https://github.com/ormastes/simple/pull/13037).
The registry's read-only GitHub intake landed in [registry PR #5](https://github.com/ormastes/simple_registry/pull/5).
Its exact snapshot is pinned through [release-line PR #13196](https://github.com/ormastes/simple/pull/13196).
Native qualification for the later POSIX update, signed offline search, plain
manual generator, and archived Windows promotion preflight is tracked through
[release-line PR #13200](https://github.com/ormastes/simple/pull/13200).
The Windows native search build at `e782a10822a` passed the signed metadata-only
fixture, including the moderation decision and refusal of an incomplete shard
set. Its executable SHA-256 was
`c503a2c2334481e1b061972c7830c8b4ea84891b08b89a5d761689099a567b1f`.
The first plain native generator linked, then the package manual reached a
checked array access with index `-1` in the renderer. With explicit array
bounds, the Windows generator produced both manuals with eight scenarios, 23
steps, and zero stubs. They landed through
[release-line PR #13221](https://github.com/ormastes/simple/pull/13221).
Executable SSpec results remain pending.

The [Windows benchmark](../benchmark/package_offline_install.md) recorded
seven fresh-store and seven already-active native runs for one signed
17.8 MB package. It includes the checks for correct payload bytes, unchanged
activation with an unavailable archive, and corrupt-object refusal. The
stage counters, Linux and macOS measurements, and wider workload matrix remain
pending. [Release-line PR #13218](https://github.com/ormastes/simple/pull/13218)

The Windows native resolver replay verified that the fixed client activates
one generation and installs all 81 selected payloads byte-for-byte from the
same signed 481-release catalog that the prior client refused at its work
limit. The source SSpec is present. The independent native CLI replay supplies
the execution evidence. [Release-line PR #13224](https://github.com/ormastes/simple/pull/13224)

The Linux seed guard fix cleared a stale source check in the hosted compiler
workflow. The opt-in Linux LLVM lane now runs the focused POSIX Git update
and registry publication SSpecs on its own verified full CLI. The first
hosted scenario results remain pending. [Guard PR #13220](https://github.com/ormastes/simple/pull/13220) · [Qualification PR #13225](https://github.com/ormastes/simple/pull/13225)

Release artifact admission and signed public catalog deployment still require
hosted qualification.

The manual SSpec defines seven examples, including cold and warm exact Git
replay. The execution attempt produced zero passing scenarios. Native Windows
preview diagnostics verified real archive bytes, generated a matching release
sidecar, reproduced the reviewed GitHub submission, and activated the
signed offline fixture with exact source readback. Its repeat retained the
existing activation pointer. The client refused tampered or missing data,
an expired signed snapshot, a signed package denial, and untrusted TLS.
See the
[candidate execution record](../../bug_report/package_manager_candidate_execution_2026_11_30.md)
for exact preview evidence and remaining verification. The acceptance ledger
still requires the complete stage receipts named below.

WP1 has a pure-Simple, bounded USTAR writer for regular files in
`src/lib/common/archive/ustar.spl`. The rc.71 candidate ran
`test/diagnostic/ustar_write_probe.spl` successfully and checked selected header
bytes against Python's independent `tarfile.USTAR_FORMAT` fixture. It also
verified binary payload bytes, padding, and refusal of duplicate paths,
traversal, and an output over the limit. The bounded regular-file reader
recovered the prefixed path, mode, and binary bytes and rejected an excessive
member count and corrupted header. Its candidate diagnostic then stopped at
an unsupported test-side array slice, which the probe now replaces with a
copy. The final truncation assertion has not executed. Logs use `ustar-read-`
under `build/pkg-registration-hash-diagnostic/`. ASCII conversion now uses a
one-byte substring to avoid rc.71 treating text indexing as array indexing.
Streaming, independent reader interoperability, Unicode runtime verification,
PAX and safe extraction remain open. The package archive composition now
connects USTAR to single-member gzip and enforces compressed, expanded, and
member-count limits for reading. The expanded limit applies during DEFLATE
decoding. `gzip_package_limit_probe.spl` uses an independent Python-generated
gzip frame. The candidate reached trailer verification and stopped in the
shared CRC-32 path at `crc32.spl:214` when a `to_u32` receiver was nil. No gzip
PASS was recorded on that attempt. Gzip now uses the shared IEEE table with
portable byte loads, and the stored-block fixture subsequently passed payload,
expansion limit, and trailer CRC checks on rc.71. The independent compressed
USTAR package probe uses Python-produced fixed Huffman data. Direct fixed
lookup tables avoid the interpreter's indexed-write failure, while bytewise
back-reference copying avoids its unavailable array slice. With those changes
the independent fixture passed on rc.71. It recovered both members and the
binary payload at a 3,072-byte expansion limit, and refused a 3,071-byte limit.
Logs use `gzip-limit-portable-crc-` and `package-fixed-block-` under the same
diagnostic directory. Dynamic codebook construction now appends its canonical
tables, and `gzip_dynamic_huffman_probe.spl` passed against a Python-produced
dynamic-Huffman frame. It checked all 3,615 decoded bytes and rejection at
3,614 bytes. The fixed-Huffman package fixture passed again with the shared
table helper. Logs use `gzip-dynamic-` and `package-after-dynamic-`.
Performance comparison and broader malformed-codebook coverage remain open.

The writer fixture `test/diagnostic/package_archive_encode_probe.spl` calls
the production package encoder and emits one `SPK_HEX=` line on success. The
independent oracle must decode that line with Python `bytes.fromhex`,
`gzip.decompress`, and `tarfile`, then check the two member names, mode 493 for
`bin/tool`, and its `[0, 128, 255]` payload. The rc.71 attempt progressed from
a nil filename option and an optional-array match error to `invalid operands
for <` after the writer began calling the existing LZ77 and fixed-block cores
with typed arrays. It emitted no archive bytes. The compression algorithm
and legacy codec entrypoints were retained. The failing comparison had no
source location. Logs use `package-write-` in the registration diagnostic
directory. Writer interoperability remains pending.

A sparse bucket map trial avoided indexed array replacement and reached the
bit writer on rc.71. It consumed an observed working set of 9.3 GB for the
3,072-byte fixture after about 37 seconds, so the trial was discarded and the
original indexed hash-chain compressor retained. Its logs use
`package-write-buckets-`. The bit writer's scalar addition was independently
repaired. `deflate_fixed_encode_probe.spl` emitted a raw fixed block from
three literals and an overlapping match, and Python zlib decoded exactly
`abcabcabcabc`. Logs use `deflate-write-`. This confirms bit emission for
the tested tokens. The full compressor still needs a rebuilt producer with
the indexed-write repair and an independent `.spk` verification run.

The archive reader now has separate inspection and verified decode entrypoints.
Verified decode requires an independently trusted lowercase SHA-256 over exact
compressed bytes and checks the compressed-size limit before hashing. It
checks the digest before decoding. The external fixture passed raw inspection,
missing-digest refusal, and compressed-size refusal on rc.71. It reached the
SHA stream and stopped with an unknown operand at a bitwise operation. The
matching-digest and modified gzip header assertions have not passed. Logs use
`package-digest-`. The API still needs wiring into trusted registry metadata
and installation. PACK and REG acceptance remains pending.

The dedicated `abc` SHA-256 probe isolated two interpreter failures. The
streaming counter change passed the update and count check. Reading the first
message-block byte then returned `<unknown>`, confirming that the indexed
array write defect reaches SHA-256 before any compression round.

Package encode and decode now run destination preflight before returning
members for staging. The preflight rejects unsafe portable names, Windows
device components, ASCII case aliases and file/directory conflicts in both
entry orders. `package_archive_path_probe.spl` passed on rc.71, including a
shared directory, UTF-8 preservation across ASCII folding, and the `LPT²`
alias. Logs use `package-path-utf8-`. Full Unicode host normalization and
handle-relative staging still need verification. The preflight itself does
not create files or establish filesystem containment.

The verified archive staging API now creates a fresh private directory,
writes and rereads each validated member through the host's root-relative
no-follow binary operations, and records the requested file modes. It leaves
activation to a later step. `package_archive_stage_probe.spl` passed the
pre-I/O unsafe-path refusal case. The rc.71 provider first returned a nil
platform name. With the nil guard in place, it refused the known fixture
parent at the real-directory check, leaving valid writes unverified. Logs
use `package-stage-` and `package-stage-platform-`. Full Unicode host alias
handling and activation remain open. Staging now applies ordinary POSIX mode
bits on a root-relative no-follow file descriptor after verifying the bytes.
It rejects aliased regular files for mode mutation and verifies the stored
bits before admitting the staging receipt. Windows verifies the regular leaf
and records `WindowsNative`. The Windows native C translation unit passed
`clang-cl /Zs` with the MSVC SDK. Successful runtime staging and POSIX mode
verification still require execution of the rebuilt fixture.

Generation preparation now requires a stage directly under its owned parent,
the exact selected archive digest, and a still-valid policy. It writes a
canonical SDN receipt beside the payload using readback and a no-replace
publish. Identical retries reuse that receipt. The activation transaction
takes an exclusive package lock, requires the expected previous pointer digest
for an update, refuses registry rollback and same-generation substitution, and
publishes `active.sdn` with the prepared generation's receipt digest. First
activation uses no-replace publication. The result reports pointer directory
sync and lock release separately. Crash recovery and full directory durability
remain unqualified.
The rc.71 probe verified receipt fields, direct-child validation, expired
policy refusal, active pointer encoding, and rollback/equivocation refusals.
File-backed publication has yet to run on a qualified runtime.

The active-state reader now checks the pointer's package authority and managed
generation name, reads only the named receipt, requires its exact SHA-256, and
checks the receipt's identity and metadata inventory. A matching managed
generation can satisfy a no-op with current policy and a non-regressing
snapshot. This path checks the receipt and payload directory. Full payload
verification and CLI wiring remain open.
The rc.71 field probe passed matching receipt/no-op cases and refused a
different generation receipt and expired no-op policy.

The package transport now has an HTTPS-only binary GET over the existing
bounded response owner. Separate package helpers require exact advertised
sidecar and archive lengths and pass the bytes to their existing verifiers.
This finite path supports fixed-length SDN or binary responses up to 3 MiB.
Redirects, chunked transfer, streaming large artifacts, signed location
discovery, and live TLS qualification remain open.
The Windows rc.71 probe passed framing, media and bound checks, refused a
plaintext target, and preserved all three binary fixture bytes. It did not
open a network connection.

The registry install service now checks a verified plan against the current
clock, host, and policy before resolving the managed generation directory. It
returns an already-active generation before any archive transfer. A changed
install passes through bounded fetch, verified staging, and activation with
the prior pointer digest. The store slot binds authority, package, role,
profile, host and phase independently of the package version. The normal
`pkg install` CLI still needs registry discovery, host collection, and signed
location selection to supply this service. Policy refresh across a download
remains open.
The Windows rc.71 probe passed the application preflight and confirmed that
changing the package version retains the same host/phase generation slot.

Host evidence collection now reads the native target ABI and architecture
directly from the compiled runtime and obtains the running glibc version on
Linux GNU. It never guesses musl or a CPU feature tier. Compatibility epochs
and compiler/runtime/plugin ABIs still come from the installed toolchain's
authority. The Windows C syntax check and extracted MSVC host-evidence fixture
passed, as did decoded MSVC and GNU evidence in the rc.71 probe. The linked
Simple host collector and the installed-toolchain compatibility provider still
need qualification and CLI wiring.

Staging now requires the first member to be `metadata/package.sdn` and checks
its package schema, registry, name, version, kind, and archive profile against
the expected identity after digest verification and before writing files. The
Windows rc.71 probe passed member-order and decoded-field checks. The strict
SDN byte parser originally raised an interpreter array bounds error on a valid
descriptor. The explicit ASCII scan bound now passes on rc.71. The same probe
isolated a second failure to the interpreter's missing `rt_bytes_to_text`
binding. Validated conversion reports a typed error when that provider returns
nil. The HIR interpreter source now adapts this ABI for the SDN conversion
owners and has regression specs for exact multibyte output and an out-of-range
integer. Those cases and parser-backed success and duplicate-key refusal need
a rebuilt producer for execution evidence.

The descriptor boundary now binds the selected role, host triple, profile,
package epoch, declared CPU/libc baseline, optional compiler/runtime/plugin
ABIs, and compiler phase schema and number. A compiler variant needs an
explicit phase. The Windows rc.71 probe passed the decoded-field cases for
MSVC versus GNU, compiler ABI changes, and Phase 3 versus Phase 4. The byte
fixture still stops at the previously isolated UTF-8 conversion provider.
Staging now also checks the selected variant against supplied host evidence
before hashing or decoding. The host predicate requires the exact host triple
and package epoch, explicit supported CPU baseline and ABI evidence when
required, and a numeric libc version that meets the specified minimum.
`package_archive_host_probe.spl` passed on rc.71 for the version boundary,
malformed version, and missing CPU/ABI evidence. Actual host evidence
collection and installation are still open.

An exact release record can now be passed to the variant selector. It matches
the requested role, profile and phase, filters incompatible hosts, prefers the
host's highest available CPU baseline, and rejects a tie. Staging consumes the
selected release identity, variant, SHA-256 and byte length together. The rc.71
selection probe passed selection and wrong-length refusal before hashing.
The release sidecar decoder now binds the expected package identity and the
sidecar's exact length and SHA-256, then supplies typed artifact records to
selection. The rc.71 probe passed length and digest preflight, identity and
type refusal, and selection from decoded fields. Valid-byte digest/SDN round
trip, snapshot authentication, and dependency decoding remain open.

The release-shard reader now requires a delegated Ed25519 signature and the
digest bound by the parent snapshot before it returns a sidecar reference. The
rc.71 probe passed unsigned-input refusal and decoded-field cases for expiry,
metadata/policy rollback, same-generation byte changes, and duplicate release
references. The parent snapshot verifier now uses its own configured key and
binds the selected shard digest and the mandatory policy's digest and length.
The fixture passed the decoded parent-to-shard binding and mismatched policy
revision refusal. OpenSSL verified the independent signed-byte fixture. The
rc.71 Simple runner reported its Ed25519 provider unavailable through the
checked wrapper, leaving successful signed-byte execution, durable revision
state, and end-to-end moderation open. The registry now uses the shared pure
Simple Ed25519 verifier because the previously selected checked extern is
Rust-runtime-only. On rc.71 the independent fixture reached pure point decode.
Appending the masked final coordinate byte moved execution past the first
indexed-write failure. The changed run then hit an integer `merge` rewrite
in field reduction. The frontend now preserves ambiguous `+` assignments
for ordinary numeric or array lowering, while keeping singleton literal
append optimization. Signature verification remains unqualified until the
changed frontend is exercised by a rebuilt runtime.

The staging entrypoint now requires a fresh moderation projection from the
same snapshot as the publisher binding and selected sidecar. The Windows probe
accepted matching policy and rejected digests, publishers and expired contexts
before archive hashing. The parsed projection probe passed the policy revision
binding. Signed-byte verification, before-resolution moderation, durable offline
denials, and activation-time refresh remain open.

The registry install planner composes snapshot verification, bound policy and
shard parsing, release sidecar decoding, variant selection, and moderation
before a caller requests the archive. Its staging entrypoint checks the
clock again and applies the plan's still-valid policy before hashing bytes.
HTTP transport, activation, and successful signed execution remain open.

`simple pkg inspect --archive <path>` now dispatches to bounded local binary
inspection with SDN and optional JSON output. Its first Windows CLI run
exposed an unescaped Git `^{commit}` peel expression in the shared resolver.
Escaping the braces cleared HIR lowering. The next run stopped during
interpreter initialization because `rt_mutex_new` returned no handle.
The focused probe passed argument parsing and JSON rendering for an archive
generated by Python, reporting the actual member path, mode, and unchecked
trust state. Its separate full-digest test still hit the known SHA-256 failure.

The package CLI and manual fixtures now use the owning I/O modules directly.
This removes initialization of the broad application I/O facade from package
startup. The Windows rc.71 CLI then reached package help without the mutex
failure, exposing the source dispatch's dropped argument vector. The package
dispatch now requests the existing argument-aware interpreter in the source
fallback. The argument-aware command route now also carries the interpreter's
integer return value through to the shell exit status. Other interpreter
callers retain the existing compile-result contract. The rc.71 baseline
`pkg inspect --archive` printed help and exited 0. An authored SSpec manual
scenario expects a diagnostic and status 1 through the rebuilt route.
Argument delivery and exit status still require that rebuilt producer.
The direct file probe separately reached the bounded binary I/O owner, which
refused the existing fixture with `arm nil` on rc.71. Successful CLI file
inspection still requires a working binary-read provider on this route. The
interpreter source now routes bounded binary reads and no-follow directory
checks through the compiled filesystem owners. The added SSpec fixture checks
all three sample bytes, a refusal at the caller's size limit, and directory
versus regular-file results. It needs a rebuilt self-hosted producer. The Linux
provider harness could not start because WSL's Ubuntu VHD is missing.

The writer now generates `metadata/integrity.sdn` from the payload, and staging
requires the exact same member set and per-file SHA-256 digests before writing
files. The writer uses the SDN serializer's UTF-8 key ordering to sort payload
paths independently of input order. `package_archive_integrity_probe.spl`
passed metadata order, coverage, digest spelling, and canonical payload ordering
with preserved binary data and modes on rc.71. Canonical SDN round trip,
per-file hash verification, and full archive encoding still need producer
evidence.
PACK-01 through PACK-04 stay pending.

## Ordered packages and completion evidence

| Package | Deliverable | Dependencies and exit evidence |
|---|---|---|
| WP0 | CLI/import owner map, dotted/nested registry authority, format distinctions, concrete placeholder/frozen/cache/release defects | Production dispatch and regression fixtures; canonical contract; no fabricated success |
| WP1 | Shared typed manifest/SemVer, exact lock replay, binary USTAR/PAX, bounded typed incremental gzip and pure SHA, safe extraction | WP0; independent codec/archive oracles, all-byte vectors and malformed/bomb/path refusal; audited pure algorithm closure |
| WP2 | Verified blob/tree objects, receipts, per-digest leases, durable generation activation/rollback, no-op/delta and error propagation | WP1; actual installed files, old generation preserved on failure, GC durability and no-op counters |
| WP3 | Minimal compiled client, pooled binary HTTP, scoped caches/validators, streaming transport, budgets/single-flight/resume | WP0 interfaces; no compiler for basic commands; exact hit/miss bytes; concurrency/cancellation/range/retry fixtures |
| WP4 | Sparse authenticated sidecars, transitive SemVer/PubGrub, target locks, deterministic preferences, lazy sorted metadata, bounded prefetch | WP1 model and test providers; real conflict/prerelease/target graphs, stable results and no artifact transfer while solving |
| WP5 | Repository/submodule ownership, identity/repo proof, data-only submissions, admin policy, signing/freshness/snapshots/search | WP0 contracts, WP3/4 read path; public submission without write rights, cached/locked ban, monotonic publication/expiry recovery |
| WP6 | Product inventory, canonical packages, Windows receipt aggregation, exact-byte promotion, adapters/bootstrap installer | WP1/2/5 and existing release authority; required target/resource/protocol qualification; no overwrite/repack/retag; admitted download rows |
| WP7 | UV01–UV44 applicable mechanisms/adaptations, bounded queues/buffers and measured tuning | Correct real baseline WP1–6; reproducible cold/warm/no-op/concurrent/large/conflict distributions; no security regression |
| WP8 optional | Native OCI/alternate object stores, central service/identity/store, export/import/shadow comparison | Stable read/identity/policy contracts; same digests/locks/decisions and single-authority epoch handoff |

WP1 archive versus manifest/lock work can run in separate owned modules after
interfaces freeze. WP3 transport and WP4 resolver may use fixture providers while
WP2 progresses. All required packages remain release-blocking regardless of an
individual lane passing. Optional profiles cannot advertise capabilities before
conformance. WP8 is explicitly optional deployment scope, not a reason to omit
provider-independent IDs, exports or migration contracts from required foundations.

## Ownership and parallel integration

| Lane | Owns | Shared contract |
|---|---|---|
| Package core | Manifest, versions, resolver, lock, target and plan | `PackageResolver`, canonical `PackageManifest` |
| Archive/crypto | Tar/gzip/SHA, format/bounds/conformance | `PackageArchive` |
| Storage/install | Objects, trees, leases, generations, filesystem | `InstalledState`, `ActivationTransaction` |
| Registry/provider | HTTP/GitHub/OCI, proof/auth, sidecars/export | `RegistryReader`, `SubmissionProvider`, `PublisherIdentityProvider`, `ArtifactTransport` |
| Governance/trust | Namespace authority, admin policy, keys/freshness | `ModerationReader`, `SnapshotPublisher` |
| Release/tools | Existing candidate/support authority, closures/adapters | Existing release admission, exact artifact identity |
| Verification/performance | Counters, fixtures, faults/fuzz/models | Acceptance receipts bound to actual shipped paths |

Integration/merge owner: primary session agent. Final reviewer: normal/highest
available capable reviewer of exact merged diff and evidence. User authorized
parallel exploration on 2026-11-30. Lower-model sidecars: N/A unless explicitly
assigned later; no lower-model done marks are accepted without final review.
No lane creates a separate root resolver, parser, version authority, cache identity
or publish state machine. Interface changes require consumer compatibility tests.

Before executable SSpec parallel work, integration owner freezes manual step
names such as `step("Install an exact locked package")`, setup/checker interfaces,
and explicit fail-fast placeholders. This document creates no passing helper or
executable scaffold. Specs belong under `test/03_system/app/pkg/feature/`; generated
manuals mirror beneath `doc/06_spec/03_system/app/pkg/feature/` as Markdown only.
Manual quality, real assertions, exact REQ mapping and no stubs are verify gates.

## Acceptance obligations

Each row needs authoritative execution evidence for its entire scope, actual
binary/source identity and relevant fixtures. Independent tar/gzip/hash programs
are test oracles only. Filename/source-string/helper existence is insufficient.

| ID | Obligation and required evidence | State |
|---|---|---|
| PKG-01 | Every public alias selects common real manifest/resolve/install semantics, including ambiguous registry import dispatch | Partial. Windows native `pkg`, `install` and `snpm install` evidence. Full driver, updated manual and registry import-owner audit remain. |
| PKG-02 | Installed expected bytes exist; failed download/link/copy never writes successful activation receipt | Partial. Windows native Git/path/signed-payload checks passed. Cross-platform failure and activation matrix remains. |
| LOCK-01 | Warm/cold Git locks replay same commit after remote branch advances | Windows native cold and existing-view replay evidence. POSIX runtime evidence remains. |
| LOCK-02 | Frozen input mismatch refuses before solving; offline miss makes no network attempt | Partial. Native frozen input and signed cached-lock refusal cases passed. Full offline no-traffic evidence remains. |
| REG-01 | One identity/version/variant admits one digest; identical retry idempotent, different digest conflicts | Pending |
| REG-02 | Provider/registry cache isolation; private-source failure cannot select public substitute | Pending |
| META-01 | Metadata-only resolution; admission rejects malformed/incomplete/contradictory sidecars | Pending |
| SOLVE-01 | Correct transitive conflicts/cycles/prereleases/ranges/yanks/sources/target-conditioned graph | Pending |
| SOLVE-02 | Metadata response ordering cannot change version selection | Pending |
| PACK-01 | Independent standard tar/gzip reads Simple output; Simple reads independently generated admitted USTAR/PAX/gzip profile | Partial. Independent tar reader confirmed exact Simple output. Windows native fixed and independent dynamic gzip streaming passed. Optional gzip header and PAX qualification remain. |
| PACK-02 | All-byte binary, Unicode/long paths, empties, modes and admitted links roundtrip | Partial. Binary and Windows long-path fixture evidence. Admitted links and full platform coverage remain. |
| PACK-03 | Identical declared input/packer/settings emits identical archive bytes | Pending |
| PACK-04 | Truncation/header/overflow/bomb/path/link/Windows collisions refuse before activation | Pending |
| PURE-01 | Production pack/unpack/hash closure has no foreign/external codec/archive/hash algorithms | Pending |
| STORE-01 | Concurrent same-digest callers share verified publication; producer death/cancel recovers every waiter safely | Pending |
| STORE-02 | Active/rollback and preparation/build leases survive cache/GC pruning | Pending |
| INSTALL-01 | Staging invisible until commit; interrupt recovers complete old or new generation | Partial. Signed graph/leaf Windows activation and no-op evidence. Interruption recovery remains. |
| INSTALL-02 | Clean relocated runtime/library/resource closure and actual MCP/LSP/tool protocol operation | Pending |
| BAN-01 | Owner package/digest ban blocks fresh, locked and cached official installs | Partial. New signed offline policy blocked an exact cached lock in a native fixture. Live enforcement remains. |
| BAN-02 | Known denies persist offline; new-ban visibility follows honest signed lease/expiry contract | Pending |
| BAN-03 | Delayed jobs cannot roll back policy; restoration requires a new authorized event | Pending |
| AUTH-01 | Rename/transfer/PR impersonation/replayed proof cannot acquire namespace ownership | Partial. Native personal GitHub owner proof matched the admitted request. Transfer, impersonation and replay matrix remains. |
| AUTH-02 | Untrusted PR/archive cannot execute in privileged signer context or alter workflows/admin/trust | Pending |
| REL-01 | Version/channel/phase/attempt/host/target/ABI/manifest/asset agreement and real required Windows receipts | Partial. The native Windows product projection verified version/support inputs. Official multi-target candidate receipts remain. |
| REL-02 | Remote published bytes equal admitted bytes; final path never rebuilds/repacks/overwrites/retags | Partial. Mocked draft/tag and exact asset checks passed. Live promotion from admitted bytes remains. |
| MIG-01 | Static→central export/shadow/migration preserves IDs/objects/locks/policy and writer epochs | Pending; full central rollout optional |
| PERF-01 | Valid current generation/policy performs zero artifact/solve/extract/build/rewrite work | Partial. Windows signed repeat preserved `active.sdn` bytes and time. Stage work counters remain. |
| PERF-02 | Warm prepared install performs no download/decode and reports actual link/copy mode | Pending |
| PERF-03 | Queue/byte/memory/FD/retry/worker bounds hold for wide/conflict/large workloads | Pending |

UV01–UV44 are individually retained in the canonical design. Verification must
map each row to shipped implementation or the explicit adaptation/measurement
decision and evidence; “uv parity” or source presence does not discharge them.

## Static HTTPS install planning

The registry apply path derives its HTTPS hostname, port and request path from
an artifact location in the verified release shard. The provider supplies the
resolved IP address. The archive's digest and byte length are bound to the
release sidecar, so a newer authorized location can reuse the same archive
identity. The Windows RC.71 diagnostic executed selection and endpoint binding
and rejected a changed archive length and a missing location. This run used
constructed shard references. Full signed metadata, remote download and CLI
activation still require integrated execution.

The HTTPS planner now fetches a snapshot from the configured registry, verifies
it, and follows its policy and release shard digests. It verifies the shard
before fetching the release sidecar. The HTTPS and supplied-byte entrypoints
share variant selection and policy evaluation.
Windows RC.71 diagnostics passed metadata route construction, invalid digest
refusal, bounded binary framing and existing install selection and policy
cases. A live signed HTTPS registry remains an integration gate.

The HTTPS planner accepts an explicit operator binding for its origin and
separate Ed25519 role keys. It reads the last accepted generation and
policy revision from the managed package state for the requested registry.
An authenticated policy advances the floor before individual release selection.
Final activation checks the floor under the registry lock. The Windows RC.71 interpreter reached
the known validated-byte to text conversion failure when reading the SDN
binding. The field projection diagnostic passed with an SDN value, including
distinct role keys and rejection of a different registry, plaintext transport
and a relative binding path. Loading a binding file still needs a rebuilt
client.

The Windows snapshot floor diagnostic passed the advance, exact-match,
rollback, equivocation and unaccepted-generation cases. It exercised typed
records and install planning. Cross-process state persistence and crash
recovery still require an end-to-end filesystem test.

The scoped `pkg install` route accepts exact versions with explicit operator
registry bindings and an installed version manifest. It derives the host
variant, selects the shard, and calls the managed install path. It requires
an explicitly dependency-free sidecar until the graph solver is wired. The
SSpec manual now authors a shell-status check for a missing registry binding.
A Windows RC.71 diagnostic passed exact selector parsing, compiler phase
selection and rejection of an unsupported frozen flag. It called the command
parser directly.
A successful install against a signed HTTPS fixture and generated manual
evidence still require a rebuilt package client.

The publisher-side GitHub command prepares a review record for a public
personal repository. Authenticated GitHub reads returned consistent IDs
for the current account and the actual registry repository with administrator
permissions. The CLI checks those same fields in publisher responses before
writing a canonical SDN record. Its prepared status precedes a data-only PR
and independent registry validation. A Windows RC.71 diagnostic passed
provider identity binding and rejection of a mismatched actor, namespace,
repository URL and administrator permission. The diagnostic used constructed
provider responses. Shell preparation, independent PR review and admission
are separate verification paths.

GitHub intake is merged in the registry's
[workflow PR](https://github.com/ormastes/simple_registry/pull/1).
The public [greeting fixture](https://github.com/ormastes/simple-package-greeting)
is a separate publisher source repository. Its
[data-only registration request](https://github.com/ormastes/simple_registry/pull/2)
passed the [hosted read-only intake](https://github.com/ormastes/simple_registry/actions/runs/46397606157)
and merged into the request ledger. The fixture request was prepared using
GitHub API owner evidence and independently hashed bytes. The Windows
candidate diagnostic separately matched the Simple emitter's exact record
format. Shell preparation with a rebuilt client, namespace admission and a
signed installation remain open.

`pkg pack` now reads a bounded explicit pack plan and the declared regular
files under the payload root. It emits the existing pure Simple USTAR and
gzip format, computes the exact archive SHA-256 and publishes the archive
without replacement. The Windows RC.71 diagnostic passed the typed plan
and CLI argument cases. The real greeting payload is staged for an archive
smoke, and the SSpec manual now includes pack, duplicate output refusal and
inspection steps. The HTTPS install floor also handles a first run with no
state file before trying the bounded read.

A signed [loopback registry fixture](../../../test/fixtures/pkg/README.md)
now generates separate ephemeral snapshot and shard keys, content-addressed
metadata, artifact responses and a TLS client binding. The independent
self-check verified both detached signatures and exact bytes and media
types from all seven HTTPS routes. It used an oracle archive to check
the fixture, so the run does not establish a pure Simple pack or install.
The package entrypoint also printed the updated pack and logging help in
the RC.71 source diagnostic.

Windows bounded GET now reaches WinHTTP through the runtime ABI. The
standalone Windows provider checks passed for exact binary bytes, payload
caps, a pinned connection address, and rejection of an untrusted
certificate. The Simple response diagnostic passed on Windows RC.71.
The full package client build still needs a complete link closure for the
older TLS stream imports. A focused native pack probe is configured to call
the production pack command without those imports.

The full Windows preview later linked using the real TLS stream owner as
an explicit input to the older producer. The package executable SHA-256
was `8b4d6d127c538f7ef727424987f9a087254771d5d270456b1c3ac9b857cc3537`.
It created a 570-byte greeting archive from the staged publisher source
with SHA-256
`f73b6c6be0bb518719edf82bc689b3cca5b05c36a442ea868f2b93760f5254c1`.
Independent tar/gzip inspection verified its members, modes and payload
integrity. Repeated packing yielded the same bytes, and the CLI refused
to replace them. The new `--release-sidecar` output is covered by a
separate typed diagnostic and has yet to run in this native preview.

## Transitive metadata and hosted artifact gates

The isolated resolver work on `work/package-transitive-20261130` extends the
typed dependency and version readers with a reusable authenticated snapshot.
The RC.71 diagnostic passed two distinct shard bindings under one snapshot,
missing-shard refusal, duplicate version refusal and rollback/expiry field
checks. The same diagnostic stopped at a compiler interpreter error in the
pure Ed25519 field operation before completing its signed execution cases.
These results verify metadata projection. The pure graph resolver also
passed 17 RC.71 cases covering a diamond graph, conflict backtracking,
cycles, exact-root pinning, prereleases, host conditions and deterministic
selection. The installer reads one pinned signed snapshot, filters denied
candidates before solving, prepares all selected packages, and publishes
one graph receipt and activation pointer. Graph and legacy leaf installs
share the root's `active.sdn`; the prior receipt and path remain available
after a transition.

The native Windows client built from
`a677133da481b30be4f3a2cdc14153bcd2b556ad` had SHA-256
`2f2dd7d688558d870069cfa04d15c214bfa8b22056bd1fabcd6bfc55cb656508`.
The independent [graph fixture](../../../test/fixtures/pkg/verify_graph_install.py)
installed a signed diamond across four shards, shared the core dependency,
and ignored a dependency explicitly scoped to another host. A repeat
preserved the pointer bytes, timestamp and staged-generation set. A corrupt
new dependency failed archive SHA-256 verification and preserved the prior
pointer. A newer signed policy denied that version, and resolution selected
the older version. Both leaf-to-graph and graph-to-leaf transitions used the
same activation pointer. This qualifies the offline native install path.
Consumer lookup and live HTTPS publication remain separate gates.

Scoped registry installs accept `--registry-lock=FILE`. The lock records
the exact graph and install input digest. The CLI replays an existing lock
against one current signed snapshot and policy. `--frozen` requires the
lock before discovery. The native Windows client from
`ef186e22ae761d21d3d634740552fcf1f2410dcb` had executable SHA-256
`832d979b2a1692d196f147960e8829c31422850a5e02befbe043a3549d8586df`.
The independent graph fixture's `--frozen-contract` run created a lock,
replayed it in an empty store under a newer signed snapshot, and preserved
the active pointer on repeat. The newer unlocked release's sidecar was
absent. Mismatched inputs and edited but structurally valid graph edges
were rejected. A subsequent signed denial of the locked dependency
blocked replay and preserved both the lock and activation bytes.

The unsigned snapshot exporter produces canonical objects and separate
snapshot and shard signing requests. It rejects changes to the canonical
denial content under an unchanged policy revision. The detached
signer binds reviewed snapshot and denial digests, validates referenced
objects, checks both role keys, and verifies its generated signatures.
Protected key custody and durable publication compare-and-swap remain
separate work. Both focused export and signing specs reached HIR
completion under RC.71 and stopped in the interpreter with
`cannot cast unknown to an integer` before any passing assertion.

The exact registry-install path now parses and authenticates one shard
catalog for exact and version reads. The native Windows client built
from `10b4104001cc12a6894d2804990ccd01480d4109` had SHA-256
`ea8b08e4135d25fd110a002222a7f1d94f75268b43535a154c3369d6d2e9e59a`.
It selected version 1.0.0 from an independently signed two-version
fixture, installed its exact payload, and committed one activation
pointer. A separately signed shard with an invalid binding on version
1.1.0 was rejected before activation. The independent driver is
`D:/t/simple-pkg-preview-20261130/fixture/verify_native_catalog.py`.

The native Windows client completed TLS to the pinned GitHub raw-content
origin and refused the missing snapshot via `http_status_refused`. A fresh
package store stayed inactive. The earlier stalled-peer test independently
confirmed a TLS ClientHello and the 15-second timeout.

Online installation selects the disk-backed stream at signed artifact lengths
above 3 MiB, for both individual packages and dependency graphs. The initial
streaming profile allows up to 512 MiB compressed, 1 GiB expanded, and 8,194
entries per artifact. The transfer has a 60-second monotonic deadline and
must match the signed length and SHA-256 before extraction. The smaller
online branch keeps its 64 MiB buffered expansion cap. Offline install,
pack and inspect share the 16 MiB compressed buffered profile. The metadata
and signature transport keeps its existing limits.

The artifact reader now checks that four header bytes are available before
indexing the terminator. A fragmented GitHub header exposed an out-of-range
index in RC.71 with the compact compound guard. The existing artifact SSpec
covers byte-at-a-time input. The direct RC.71 check stopped at unresolved
`ArtifactHttpReadV1.feed` dispatch before its first assertion.

A native Windows preview activated a signed 4,209,088-byte offline archive
and matched the installed binary payload hash. GitHub lists the Windows
RC.71 bootstrap package at 281,339,578 bytes. End-to-end streaming
qualification requires a direct HTTPS fixture above the 3 MiB boundary and
a separate verification of the release asset provider.

GitHub's release asset API documents both a direct download and a redirect
response. Current bounded GET accepts status 200 only. Qualify the GitHub
release artifact adapter under the same authenticated digest and length,
with bounded HTTPS redirect handling and an independent response-header
and body limit. Validate the release host path without logging signed
transfer URLs.
[GitHub release asset API](https://docs.github.com/en/rest/releases/assets#get-a-release-asset)
? [RC.71 assets](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.71)

## Top-level install adapter evidence

Windows x64/MSVC built `src/app/install/main.spl` from `7bc535290ee`
with the self-hosted RC.71 compiler. The resulting native adapter had SHA-256
`3f520d4aa3eae169c003e580428f1ca6007b6374c0ed84ef1b69cb8be6863075`.
`test/fixtures/pkg/verify_legacy_install.py` records the independent fixture.
The adapter received a leading `install` argument as it does through CLI dispatch.
It returned the actual JSON result for a nested legacy SDN manifest, installed
regular and dev dependencies from Git, left `simple.lock` byte-for-byte intact,
and refused a frozen dry run without `package.lock.sdn`. A separate consumer with
a cold store replayed the old commit after the publisher advanced its branch.
Interface input failed before writing an install view or lock. A scoped request
activated a signed offline package and reported the exact archive digest.

The follow-up build at `18f4c7012a7` (SHA-256 `566481874133d343182643e0cf4f57cf3df80c85565423ae5c0da1420cd6fd6b`) also passed
switching the same machine and workspace from ordinary to frozen installation.
The fixture exercised a stable source-bound view and a simulated legacy view
whose original cache was still available. The previous native binary refused
both aliases when the frozen resolver selected a different cache location.
The fixed binary retained the original source and lock bytes. Legacy views
whose original cache has already been removed require separate migration.

This run exercised the compiled adapter directly on Windows. Full CLI dispatch,
POSIX view updates, and the generated SSpec runner require separate execution
coverage.

## Windows package CLI and long-path activation evidence

The native package client built from `515ecb333b3` had SHA-256
`822a11ca64c69f9a4e7e168583472760a952b6111394e3ae11bf880591946a54`.
`test/fixtures/pkg/verify_legacy_install.py --package-cli` verified JSON dry-run
counts, missing frozen lock and duplicate alias refusals before writes, and
actual installation of the regular and dev Git payloads. The signed-offline
scenario activated the package in its nested Windows store. A separate direct
repeat returned `already_active` and retained the exact publisher payload,
`active.sdn` bytes, and modification time on a 288-character pointer path.
The first scenario run had revealed rejection of the extended-length staging
path. Its subsequent run reached activation and then failed its recursive
receipt lookup. The updated manual uses an independently calculated slot and rooted reads.

## SNPM package compatibility evidence

The Windows native `snpm install`/`pack` entrypoint at `b931a4389f8` had
SHA-256 `b35f87f4dced6f1ddae31830eaf642f2bd6cab2f3e8b49a0e4c8b7dccd09cf56`.
`test/fixtures/pkg/verify_legacy_install.py --snpm-cli` verified canonical JSON
and dry-run behavior, rejection of missing frozen locks and duplicate aliases,
real Git source installation into `spl_modules/`, preservation of the legacy
lock, refusal of an unbound unscoped selector, and signed offline activation.
The same executable packed the declared payload. Python's independent tar
reader verified the exact source inside the resulting gzip/tar archive.

The native fixture invoked the focused entrypoint directly with `snpm` in its
argument vector. Source dispatch routes those commands there. The full host CLI
and the unrelated legacy `snpm` commands need separate execution evidence.
The standalone release packager shares the canonical pack API and still
requires execution qualification through its own entrypoint.

## Authenticated GitHub registration evidence

The `515ecb333b3` native Windows package client prepared the registration
for `@ormastes/greeting` from the authenticated personal account and its
public `ormastes/simple-package-greeting` repository. SHA-256 request ID
`358bb3b69c2439401a922e32663e212c43f89ef849b2f1368be040b717afa3d8`
matched the record byte for byte at registry pin `aa22b5951f3e8240a75cd938fc0c81e50a76d500`.
A retry returned the same record without modifying its timestamp. The
preparation ran against an isolated registry descriptor and performed
GitHub reads. The owner review admitted the namespace through registry PR
[#4](https://github.com/ormastes/simple_registry/pull/4). Release admission
and live signed publishing remain separate steps.

## Release product inventory evidence

The Windows native `release products` entrypoint built from `c5c62f6d79e`
(SHA-256 `e957035182a849308a2020024e4dac2968d7ee264146cfc79ff2ade32f21ccd3`) projected the 11 inventory records from the checkout in
both SDN and JSON. The compiler projected the existing version. SPipe retained
its independent version source, and an absent root returned a structured
rejection with a nonzero exit. The entrypoint performs no release mutations.
This was the focused executable with the normal release argument vector.
The full release executable hit an independent convergence-command MIR error
on the available producer. Inventory validation projects requirements only;
compiler and tool availability still depends on admitted receipts.

## Native Windows package view and publication preflight evidence

The `cf7241ea0d0` package CLI (SHA-256 `0b75ab60f7063eda8fd7b75252bb2454c85d1fa75fda82b00da43667aa424b3e`) created a live
path view from a Windows project whose path contained spaces. Frozen replay
preserved the lock bytes, the view reflected publisher edits, and updating and
removing the owned alias preserved both source directories. Installation over
a foreign directory refused and preserved its sentinel and manifest bytes.

The same executable validated the exact archive and canonical sidecar from
`pkg pack --release-sidecar` with an explicit `dependencies: []` for the
fixture. Its validated digest matched a separately calculated SHA-256. An
incorrect expected version and an invocation without `--dry-run` both refused.
The validation preserved the input files and their write times.
`test/fixtures/pkg/verify_windows_package_cli.py` records the fixture cases.
This Windows result covers `pkg publish --dry-run`; the compatibility publish
commands and POSIX view runtime remain separate qualification targets.

## Native streamed gzip and USTAR evidence

The Windows LLVM/MSVC diagnostic built the package stream composition and
`9fa78a93573` dynamic decoder. Its executable SHA-256 was `6eb053a21e3ebc16504cadc91a9d01bb4de1623e42cc26c893d3f90bbf603665`.
Using 11-byte input fragments, the native reader decoded both a canonical
Simple-packed fixed-Huffman `.spk` and independent zlib dynamic-Huffman gzip
carrying the same USTAR stream. Both reproduced all 40,017 publisher bytes
and reported the expected three entries. Removing three bytes from the
independent gzip footer caused a nonzero refusal before completion.

The retained spool and filesystem activation were outside this codec fixture.
Optional gzip headers, wider DEFLATE profile coverage, large-package staging,
and repeatable throughput/memory measurements remain separate gates.

## Publication alias and immutable draft evidence

The Windows top-level `publish` adapter built from `2491f8254aa`
(SHA-256 `7b73db122a1a1c2025c29bc32d8c2bd3ec1a8ab6b0173e356706e6118a2699ad`) validated the fixture archive and sidecar and refused an
invocation without `--dry-run` with a structured rejection. The native test
invoked the focused adapter with the public argument vector. The SNPM publish
alias and full host CLI dispatch still require runtime qualification.

The T32 and RC workflow changes stage drafts, keep a tag bound to the expected
commit, and compare exact asset bytes using private source snapshots. The
[local mock fixture](../../../test/fixtures/release/immutable_draft_assets_selfcheck.shs)
passed seven cases, including identical retries, changed bytes, a tag conflict,
and a draft that became published before a missing asset upload. These cases
exercised the local helper against mock Git and GitHub commands. Official
candidate admission, required platform receipts, and the protected publication
step remain to be integrated. No workflow was dispatched for the fixture run.

## Native verified disk spool evidence

The Windows disk-spool fixture linked and ran after adding the repository's
retained credential ABI owner to the diagnostic response file. The relinked
binary SHA-256 was `a989059a87660a0ca4d562ce4da9a42714ad9db366f397a427841e12fe1a5961`. It persisted all 256 byte values, exposed
retained ranges only after exact SHA-256 verification, and removed private
stages on success, digest mismatch, incorrect length, and overflow.

The initial diagnostic reproduced the six missing core-C owner symbols. The
native runtime source lists now include that owner. Automatic linking still
requires a producer rebuild with these lists.

The Windows [provisional-stage diagnostic](../../../test/diagnostic/package_archive_stream_stage_probe.spl)
built at `fcb89ecd6b6` with the TLS and retained credential owners linked
explicitly. The binary SHA-256 was
`a9c8dfdf8a66c052b5594ee0aed7c314051679ffd20ced55f007b699b9838555`.
It passed the verified-spool, fragmented codec, integrity and on-disk
roundtrip, plus path, length and mode rejection checks. This covers the local
stage components. The authenticated HTTP route and generation activation
require the separate native install fixture.

Four focused Windows Rust tests passed. They exercised refusal carriers,
generation-tagged token and read bounds, the interpreter read bridge, and
the registered integer unbox dispatch for a tagged handle. The qualification
found and corrected a private-module import and missing interpreter dispatch.
The signed native HTTPS install fixture remains the end-to-end evidence gate.

The full package CLI linked natively for `x86_64-pc-windows-msvc` from the
Windows streaming diagnostic overlay `75a245afa38`. The binary SHA-256 was
`36d43b25ec769c7f8d2d92cc3c5c7fddba66db3111d7fa6a15af7af6cc875f47`.
It activated a signed offline archive, matched the installed source bytes and
retained the active pointer bytes and write time on a repeat install. Online
qualification uses the signed 4.2 MB fixture and a trusted loopback certificate.

The regular-file USTAR writer now shares the same canonical header encoder
between its buffered and streaming paths. The existing buffered diagnostic
passed its header oracle, binary payload, padding and rejection checks. The
streaming writer has byte-limited input chunks and reserves each member's
padding and the terminal blocks before it accepts the member. A direct RC.71
byte-by-byte comparison verified a one-byte-chunk stream against the canonical
buffered output. The stored gzip encoder emitted identical bytes for 4 KiB and
8 KiB chunks of a 32 KiB payload. Independent Python gzip and zlib decoding
verified the exact payload, stored-block framing, CRC and length. The composed
package writer passed a native Windows format fixture from `af2155b9752`.
Independent gzip and tar readers verified the three members, executable mode
and binary payload. Independent SHA-256 matched the receipt for all 4,119 wire
bytes. The full SSpec and the on-disk packing command remain separate checks.

The native output-stage fixture from `6858b0e2dd8` passed a synced 65,549-byte
write and exact readback, refused digest and quota mismatches, and preserved a
conflicting output. The retained source owner uses root-relative no-follow
opens across every payload component. Two Windows Rust-owner tests passed
binary reads, path refusal and write/delete sharing. The Windows C source and
dual-runtime contract checks passed. Linux execution and the Simple owner
SSpec remain pending. `pkg pack --streaming-stored` connects both owners to
the two-pass archive pipeline. The native Windows client from `17d72264e8e`,
SHA-256 `e521de8c7592ffd87915ac0529e4f71f932569f211667fe8d054830bb9cc98d0`,
packed 17,825,821 input bytes into a 17,833,143-byte archive. Independent
gzip, tar and SHA-256 checks confirmed canonical order, executable mode, exact
payload and integrity metadata. A separate native `--release-sidecar` run bound
the exact stored greeting archive of 4,119 bytes.

Streamed metadata accepts canonical SDN with an optional single terminal LF.
The packer emits that LF in the embedded descriptor. The focused regression
covers both forms and refuses additional whitespace.

`pkg publish --prepare-submission` prepares a canonical release request from the
validated local archive and sidecar. The RC.71 source probe reached the command's
structured rejection when its no-follow binary-read ABI returned `nil`. Request
creation passed on the native Windows package CLI built from diagnostic overlay
`72f1f6b22de`, SHA-256
`09b40758a049812d90b929fb4fcdd5fa2bd9d12b0dd9e47e2bc46822415c03bb`.
The fixture confirmed identical request ID and output mtime on retry, rejected a
foreign repository URL, and preserved a conflicting output file.

The native client also packed the registered `@ormastes/greeting` source from
`d1efbfa0e95d15ac1bcf3e49cabf5017619006c1` for `simple.official`. An independent
tar reader verified the canonical member order and exact source bytes. The
local archive SHA-256 is
`31f971b44ecbff33dddfa7492dbf24a6060f3c7e25baf5f6cdf88d11badc39bf` and its
prepared request ID is
`1f50053791c28836eda11cb865b4b1e0e05efd830bf3d500ac88735cf84ed78d`.
The proposal points to the intended release URL, pending hosted asset evidence.

The release review reader accepts the proposal, the reviewed namespace ledger
and separately obtained GitHub owner and repository IDs. It reconstructs the
exact sidecar representation and returns every declared variant for further
review. The native Windows review CLI from overlay `21d3be52084`, SHA-256
`88ba7897e084e690582918cd3886f6de57e306bf53fdf867c59b717e6ab832ae`, fetched the
live GitHub repository binding and returned `review_inputs_valid` for the
official greeting request. A changed owner ID was rejected and the request
digest stayed fixed. Remote artifact verification, qualification, moderation,
admission and snapshot signing remain separate gates.

The native Windows CLI from diagnostic overlay `8e665a01fdc` (binary SHA-256
`ddaad60062c1a8ff9462a81e193b76bcdc5ce2fced31050fae16d1196f27ad4f`)
prepared a submission for the exact 17,833,143-byte streamed archive
`83b567f4b944e5a9f284daa7e43c635a42639961385149fb01be86fd9c931f7f`.
It verified the retained file and the packer's LF-terminated descriptor and
wrote request `0722f0046dc1735763cfa06cb3c168ba160ff5f340ec93f659c6bc4b89f04a41`.
A scoped Windows GitHub mock verified the immutable annotated-tag match, one
repository GET, and refusal of mutable releases, drafts, mismatched asset
digests, and moved tags. That fixture supplies provider metadata. Hosted
release bytes still require separate verification.

The native Windows offline installer from `d467f495a90`, SHA-256
`dfe2eba529a02a7c12da26a66134b55f7c8643790116cbb22bf1e2073a6a2eee`,
installed the same 17,833,143-byte archive from an independent signed snapshot.
The fixture compared the installed payload with an independent tar reader.
The warm run returned `already_active` with the archive absent and preserved
the active pointer contents and timestamp. A corrupted archive failed
`package-spool-sha256-mismatch` and left the fresh store without an active
generation or installed payload.

The native Windows fixture then packed and installed the exact published
RC.71 Phase 4 executable as a compiler variant from a signed local snapshot.
The canonical archive was 63,222,724 bytes, SHA-256
`55665aa207e6f23289f240c35a57de7b64a9939f24d87cc22c4ed53c3d44b6b7`.
The installed payload preserved its original SHA-256, reported
`Simple v1.0.0-rc.1`, and ran Hello from a clean Git project with no
`SIMPLE_LIB` override. This covers the compiler and notice payload. The
full runtime closure and independent release admission remain open.

Windows package client `78affe789cc` (binary SHA-256
`66e511d654940cd0467137e48cc91a806cb5ffd10d8c09f9d406a1c6bfaf502b`)
produced the same 550,728-byte fixed/stored gzip archive on two pack runs.
Independent gzip, tar and SHA-256 readers checked its exact bytes, payload
and canonical release-sidecar binding. The client installed that archive
from an independently signed local snapshot and verified the payload.
The archive SHA-256 is
`181aab1ba2195574ceab41ebbf0c71ee8f8aeb239809ccf98ec4926bffda7c7d`.
The same executable passed the scoped immutable GitHub metadata mock and
reported stable owner ID `2378857` and repository ID `1477678732` in the
live review of the `@ormastes/greeting` repository binding.

## SimpleOS credential compatibility

The legacy SimpleOS registry compares complete records from its existing
one-token-per-line credential file. Its add-token command checks the write
result and verifies the persisted bytes. Changes to binary archive storage,
concurrent credential updates and central-service deployment remain separate.

The RC.71 direct diagnostic passed exact matching, malformed-record rejection,
append idempotence and size-bound assertions. The same run stopped before the
write/readback cases because the interpreter failed to resolve a function
passed as a callback. An earlier run also exposed unresolved `Result.unwrap`
dispatch. The SSpec and actual SimpleOS filesystem cases require a runtime
that supports these paths.

## Rollout and bounded verification

1. Local controlled registry: real verified package install and pure algorithms.
2. Limited official compiler/tools: actual protocols/closure, rollback and denial.
3. GitHub registration preview: manual initial admission, scoped automated releases.
4. Public registry: trust/freshness/recovery/untrusted-PR/platform gates passed.
5. Expanded targets and tuning from production-like measurements.
6. Optional private/paid/central providers under the same contracts.

Formal diagnostic models cover immutable admission, monotonic snapshot/ban,
leader/waiter/GC/activation and migration epochs. Fault injection connects model
transitions to code; model success is not parser/codec/OS proof. Benchmark fixtures
and metrics follow design section 9; no benchmark result currently exists here.

Per session, run each acceptance check once after relevant changes, retain passing
evidence, and cap fix/verify cycles at six. No repeated unchanged failures or green
rescans. Record remaining failures honestly. Verification includes existing owner
audits, generated-manual quality and appropriate compiler/lib/MCP checks when those
owners change. New env/process access uses existing facades. Before commit ensure
zero executable `_spec.spl` files beneath `doc/06_spec`. Release requires verify
PASS and exact-head reviewed merged PR, while release tags/publication retain
their separate explicit permission boundary.

## Documentation update ledger

Canonical design plus this ledger replace competing direction in old package and
GHCR plans through precedence notes. Implementation must update packaging guide,
release architecture/detail/agent/system-test plans, Windows support guide,
compression streaming/parity claims, native SPK format docs, README generated
support/download rows, parent/child ownership and submodule inventory, actual
config/tools and config/registry consumers, import adapters and resolver-SFFI audit.
Do not duplicate this whole design into separately edited phase folders. Append
research with attribution rather than overwrite other sessions' work.

## WP6 Native SPK1 Executable & Self-Installer Verification (2026-12-07)

- Host: `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug  6 21:56:04 PDT 2026 aarch64 aarch64 aarch64 GNU/Linux`
- Rust↔Simple SPK1 parity: `cargo test ... -p simple-runtime --lib loader::package` -> `33 passed; 0 failed` (including `test_rle_254_non_repeating_prefix_roundtrip` and `test_bidirectional_golden_if_dir_set` with `SPK_GOLDEN_DIR`), paired with native `spk_verify --inspect-rust-fixture` (`PASS rust->simple golden fixture`).
- Executable SPK (`demo_app.spk`, `spk-executable/1`, 741,938 bytes, SHA-512 `55df8c71788e14b23ee3322578c66f7e1cb0cb75173071478885be452eab68d8d14f9e29a8147a1e17a895f0482c50be3a3032ee6db6301ab94fa6ec78a5a6c8`) packed via native `simple_pkg` and executed from `/tmp` with minimal environment `PATH=/usr/bin:/bin` under UTF-8/spaced path `/tmp/spk clean host 테스트/demo_app.spk`:
  - Cold launch (`hello world`): `DEMO_APP_OK args=hello,world`, exit `7`, `18.35 ms`, max RSS `10752 KiB`, zero install receipts, zero leftover temp scratch dirs.
  - Warm launch (`hello world`): `18.17 ms`, max RSS `10880 KiB`.
  - Lazy compressed resource read (`SPK_PRINT_RESOURCE=assets/greeting.txt`): `Hello from bundled SPK resource!`, exit `0`, `9.84 ms`, max RSS `11008 KiB`.
- Canonical Archive SPK (`demo-1.0.0.spk`, 575 bytes, SHA-512 `25c38a6a0d3a6292a5161b4ee6fe74ed3accefa08a5fce5deac270d42e8d110d2d7c2994e5414c433067867227a68638094e03330913933a1056dd1a28c39a25`) and WP6 Self-Installer (`simple_setup`, `spk-installer/1`, 633,027 bytes, SHA-512 `00265550b2cfb2ae80c60a6be32afbbf5ce9e41f9ce41c0b3a8950cd1de845b1293ce4d95855e7287f061723d170ef4a085ef47c685aa8dcfb3bb0ee38eafae7`) with ML-DSA-87 v2 detached release manifest:
  - `--inspect` read-only output (`rc=0`), unattended guard without `--yes`/`--unattended` (`rc=2`).
  - Clean offline install: `494.35 ms`, max RSS `69688 KiB`, inner SHA-512 matched `25c38a6a...`, installed `@demo/hello` executed `HELLO_FROM_INSTALLED_PKG` (`rc=0`).
  - Warm repeat install: `476.62 ms`, max RSS `69692 KiB`, `status: already_active`.
  - Direct `simple_pkg install --archive=demo-1.0.0.spk` parity: identical `gen-1.0.0-25c38a6a0d3a6292` and inner SHA-512; loose `--archive` without metadata refused (`unauthenticated_loose_archive`, `rc=1`).
  - Tampered SPK1 payload copy refused (`SPK resources section CRC-32 mismatch`, `rc=126`, no activation); `--uninstall` cleanly removed entrypoint wrapper and `active.sdn` (`rc=0`).
- Qualification boundary: natively qualified on `aarch64-unknown-linux-gnu`; off-host targets (`x86_64-unknown-linux-gnu`, `x86_64-pc-windows-msvc`, `x86_64-pc-windows-gnu`, `aarch64-apple-darwin`, `x86_64-unknown-freebsd`, and SimpleOS guest image) retain `pending` native execution status.
