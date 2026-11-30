# Package-manager execution and manual-generation blockers

Status: OPEN; candidate diagnostics only, 2026-11-30.

Candidate: `D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`.
Adjacent `PROVENANCE.sdn` declares Phase 4 full CLI, source `8d226d6a95b`.
Its verified SHA-256 is
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.
No separate admission receipt was established. These observations do not
qualify a release or prove SSpec assertions passed.

## Changed-source admission prevents focused tests

From `D:/dev/simple-package-registry-20261130`, with `SIMPLE_LIB` set to
the worktree's `src` and `SIMPLE_CACHE_DIR` to
`build/pkg-lock-diagnostic-cache`, one invocation of the candidate ran:

```text
test test/01_unit/app/pkg/lock_replay_spec.spl --mode=interpreter
```

After approximately 80 seconds and an observed 1.57 GB working set, it exited 1:
`SCV-E-ADMISSION: snapshot-index-drift:src/app/pkg/install.spl`.
No test assertion executed. Do not bypass the admission check or retry the
unchanged candidate. Supply a current-source admitted runtime or the documented
compatible diagnostic projection, then execute the focused changed-source tests.

## Docgen help performs broad source work

The same candidate's `spipe-docgen --help`, with a separate cache at
`build/package-manual-diagnostic/cache`, expanded a 2,069-file closure and loaded
2,844 sources. At 34,311 ms parsing had reached 328/2,069. The owning lane
stopped only its own process after this bounded observation; exit 1, no help,
manual, capture, or maintenance verdict. This is a startup-path defect, not a
measured installer result or an SSpec assertion failure.

CLI dispatch now handles standalone docgen help and argument errors through a
shared module before loading the generator. Direct docgen uses the same
policy. Mixed help arguments return 2, preserving the existing validation
contract. The rc.71 direct-script diagnostic
`test/diagnostic/spipe_docgen_early_help_probe.spl` exited 0, printed the usage
line, and checked missing arguments, both standalone flags, mixed help, and
ordinary generation arguments. Rebuilding the CLI remains necessary to time
the normal `simple spipe-docgen --help` entrypoint. Manual generation and
maintenance still need execution evidence.

## Fresh inventory still times out before assertions

A subsequent diagnostic used the documented current-source refresh route,
after freezing all `src/` and `test/` edits. A fresh process cleared inherited
SCV snapshot bindings, set `SIMPLE_SCV_INVENTORY_COLD_INIT=1` and
`SIMPLE_PACKAGE_INDEX_COLD_INIT=1`, and ran:

```text
test test/01_unit/app/pkg --mode=interpreter
```

The isolated evidence directory is `build/pkg-current-admission-diagnostic/`:
`execution.txt`, `source-files.sha256`, `stdout.log`, and `stderr.log`.
The starting HEAD was `ba2c0c1ef9c4740470646220904b542ec438eb39`; the nine
changed/untracked source/test files had combined manifest fingerprint
`3fd0c37c50beecfaabad44e9c8aa6676f8b91d710491630d76e9a1cc12c3d044`,
unchanged at termination. This refresh was supported by the candidate source;
it did not disable admission or substitute a seed.

The 103,878-path scan completed with 48,278 inventory events. Five full decode
pass starts were observed. After 180 seconds the owning process was stopped;
123.828 CPU seconds were recorded, with a sampled working set above 2.2 GB
(not a measured peak). The runner discovered five test files and routed the
first to its child interpreter, but emitted no spec verdict or executed-count
line. Parent and descendants were confirmed absent afterward.

Result: **TIMEOUT, no assertion evidence**. The interpreter also warned that
the inherited MC/DC mode was not instrumented and that the Windows resource
monitor was unsupported. No coverage result is claimed. Repair repeated
inventory decoding/startup or supply a qualified current-source execution route
before another run; do not repeat this unchanged command.

## Registration request hash diagnostic

Registration now feeds the exact canonical SDN bytes to the pure SHA-256
stream through `update_byte`. Its bounded request no longer needs the optional
text-to-byte-array provider that returned nil during the decoder diagnostic.
The existing registration spec pins the request ID against an independent
SHA-256 vector.

A direct-script probe called the production `registration_request_id` with
that fixture and compared it to the same independent vector. The hash-bound
rc.71 candidate completed HIR for 125 modules in about 30 seconds and exited
1 with `E-SFFI-MUTEX-001: rt_mutex_new returned no handle`. No request ID or
PASS was emitted. Logs are in `build/pkg-registration-hash-diagnostic/`.
This is a separate initialization failure from the earlier unlocated cast
error. It leaves registration execution and manual generation unverified.

Registration then switched from the aggregate app I/O module to the same
file and directory operations at their owning modules. The changed-source
probe loaded 85 HIR modules instead of 125 and completed HIR in 20.16 seconds.
It reached the canonical SDN encoder and exited 1 at `encode.spl:175`, where
the interpreter reported an unknown receiver for `byte_len` during key
ordering. The mutex panic did not recur on this route. No request ID or PASS
was emitted. The changed-source logs are `narrow-stdout.log` and
`narrow-stderr.log` in the same diagnostic directory. The failure does not
establish which dictionary iterator or interpreter lowering produced the
unknown value.

An independent two-key dictionary probe reproduced a failure in the same
encoder without importing registration, SHA, or package filesystem code.
The rc.71 interpreter returned two text keys of byte length one and preserved
them through an array copy. Canonical encoding then exited 1 with unknown
receiver at `encode.spl:114`, in the key formatting helper. One changed-source
trial with explicitly typed intermediate keys and values failed at the same
operation. The trial changes were discarded. These results rule out a general
failure of `Dict.keys()` or of copying the keys into an array in this fixture.
They do not identify the first incorrect value inside the encoder.

The checked diagnostic source is `test/diagnostic/sdn_canonical_key_probe.spl`.
It independently reproduced the same exit 1 at `encode.spl:114` after printing
`Dictionary key access passed`. Its logs use the prefix `checked-probe-`.
The original and intermediate-trial logs are `sdn-key-{stdout,stderr}.log`
and `sdn-key-staged-{stdout,stderr}.log` under
`build/pkg-registration-hash-diagnostic/`. Neither emitted a canonical
encoding PASS. The focused reproducer is the next interpreter boundary to
verify with a compatible producer or a change that fixes value propagation.

A subsequent trace observed `[z, a]` going into insertion sort and
`[<unknown>, <unknown>]` immediately after its indexed writes. The encoder
now merges ordered halves by appending to a fresh array and keeps the same
bytewise comparator. The two-key diagnostic exited 0 and emitted
`PASS canonical SDN dictionary bytes` with the new encoder on rc.71. The
trace and passing logs use the prefixes `trace-sort-` and `merge-key-`.

The production registration request-ID probe then got past SDN formatting
and exited 1 with `invalid operands for bitwise op=15: left=unknown right=i64`.
The interpreter gave no source location. The `merge-register-` logs retain
this result. No registration request ID was produced. This successful SDN
probe covers the two-key reproducer. Full encoder, core/MCP, package and
manual qualification are still pending.

## Lock wire diagnostic

The atomic lock writer and stricter reader have authored cases for duplicate
and malformed records, and for a Git URL containing spaces and `#`. A
direct-script probe invoked the production lock reader and writer's encoder
and compared the restored URL, commit and version. The rc.71 candidate first
failed at the parser's top-level delimiter scan and then at integer parsing
when the optional text-to-bytes provider returned nil. Both call sites now
use exact text byte indexing and preserve the existing offset and range
checks. The final changed-source attempt exited 1 with the unlocated error
`indexing requires an array`. The `lock-wire-*` logs live in
`build/pkg-registration-hash-diagnostic/`. No round-trip, duplicate-refusal,
or on-disk atomic-write PASS is claimed.

The independent `test/diagnostic/interpreter_indexed_array_write_probe.spl`
fixture reproduced numeric array corruption on rc.71. Starting from
`[11, 22, 33]`, a plain write of `255` to slot 1 produced three unknown values.
The script printed FAIL even though direct script dispatch returned exit 0.
The logs use `array-write-` in the registration diagnostic directory. This is
the same class of corruption observed during SDN sorting and a concrete
reproduction of a failure that can poison the SHA-256 working arrays. The
registration error had no source location, so its exact first failed write
remains unconfirmed.

The interpreter source now builds replacement arrays using explicit branches
and the existing `backend_value_array_v1` constructor used for array methods.
The fixture also covers compound assignment once plain assignment succeeds.
The rc.71 candidate embeds the old interpreter, so verifying this change
requires a rebuilt producer. Check the explicit PASS marker as well as the
exit code, then run the SHA and registration probes and compiler/core gates.

## Bounded source-path audit and unblock requirement

The follow-up audit found no demonstrated narrow test route for this candidate.
CLI `main_and_help.spl` hardcodes test admission to `src` and `test`; native-build
`--source` selectors do not narrow that test admission. Source-authority acquire
still refreshes the closed source/test families. Five large decode passes reach
`compile_source_inventory_decode_content_v1` through refresh, publication,
read-at-pointer and snapshot membership paths.

A possible repair is to carry one verified immutable inventory generation from
source-authority acquire through snapshot selection, while retaining final
pointer-byte verification. Reusing a mutable pointer or retaining a scoped
graph beyond its lifetime would weaken authority and is not an acceptable
shortcut. This is an identified repair seam, not an implemented or measured fix.

Executing that repair requires a producer rebuild. The known candidate's
provenance alone does not establish the explicit admission, supported command
set and source-bound compatibility receipts required by
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`.
Unblock with an admitted general native-build/test/docgen producer and its
receipts, or the canonical admitted bootstrap flow. No seed fallback, admission
bypass, speculative full bootstrap or repeated unchanged test was attempted.

The package feature and generated-manual gates remain blocked; draft PR #13037
must not be promoted or merged on static checks alone. Repository/submodule
setup and the consolidated design remain separately landed results.

## Decoder implementation follow-up

The source audit on the resumed implementation request found that the current
branch already contains acquisition/publication reuse fixes absent from the
older rc.71 producer. Preserve those fixes rather than adding a public decoded
inventory parameter or a global cache with unsafe transient lifetimes.

The additional decoder change slices canonical rows directly at the five
64-byte digest boundaries instead of allocating a seven-item split array per
row. Unexpected widths or embedded delimiters use the original split parser,
preserving malformed-row versus noncanonical-field error precedence. Entry
validation, ordered unique paths, canonical decimals, generation hashing and
final pointer-byte verification remain authoritative.

Seven focused unit cases cover distinct facet values, maximum size, Unicode
paths, malformed widths, invalid decimal/extra delimiters, invalid hex/duplicate
identities and late malformed-row precedence. A separate candidate-only direct
script checks four independent wire cases without the general test-runner
dispatch. Neither authored tests nor this allocation change establishes a
measured speedup, a rebuilt producer, general SSpec qualification or successful
package installation.

The first bounded direct-script attempt reached execution after loading 92 HIR
modules (HIR completion about 23.3 seconds), then failed at `sha256.spl` because
the optional `rt_tls13_sha256` provider returned nil and its wrapper called
`digest.len()` before checking that sentinel. No PASS marker appeared. Its
observation wrapper could not retain an exact exit code after process disposal;
the process tree was separately confirmed absent. Logs are under
`build/pkg-decoder-fix-diagnostic/`.

The SHA wrapper now checks nil before dereference: the normal API uses its
existing pure-Simple fallback, while the native-only cache API returns an empty
miss. A changed-source second attempt uses an independent .NET SHA-256 oracle
for the complete UTF-8 wire fixture and retains process exit state before
disposing its handle. This is a provider-boundary guard, not a replacement hash
algorithm or relaxation of archive/source integrity checks.

The second direct-script attempt exited 1 in 23.54 seconds: the nil accelerator
guard reached the existing pure fallback, but the text-to-byte provider had
also returned nil. The SHA text API now validates that provider's byte count
and, when unavailable, reads exact UTF-8 bytes using `byte_len`/`byte_at` before
calling the same hash implementation. Native-only text hashing returns a miss
without allocating that fallback.

The third changed-source attempt exited 1 in 22.42 seconds with the unlocated
interpreter error `cannot cast unknown to an integer`. No PASS marker appeared.
Logs and source hashes are under `build/pkg-decoder-fix-diagnostic-3/`.
A small independent primitive probe then observed correct byte length, byte
indexing, byte casts, repeated-array length/first value and integer cast, exit
0; this rules out those basic ASCII operations as demonstrated failures, but
does not locate or fix the hash-path interpreter error. No further whole smoke
attempt was made. The decoder's seven unit cases, general crypto parity,
required core/MCP checks and package manual generation remain unverified.

Expected repair: cached native help dispatch must avoid full analysis and
return useful help promptly; actual docgen must run the selected scenarios and
retain execution evidence. Reproduce once after a relevant implementation or
runtime change; record wall time, source work and peak RSS separately from test
outcomes. The authored package manual remains `AUTHORED_UNRUN`.

## Package descriptor byte parsing

The descriptor probe isolated the Windows rc.71 array bounds failure to the
shared UTF-8 validation loop. Separating the end check from byte access made
validation pass. The next operation revealed a nil return from the absent
HIR interpreter `rt_bytes_to_text` adapter. Validated conversion now reports
that provider failure explicitly. The change adds an owned HIR adapter that
unboxes checked byte values before calling the existing runtime converter.
The rc.71 diagnostic log `package-descriptor-conversion-error.log` shows the
UTF-8 validation pass and typed conversion failure. It uses the old binary,
so it does not exercise the new adapter or qualify descriptor parsing.

## Streaming SHA-256 from a literal byte vector

`test/diagnostic/package_sha256_stream_probe.spl` uses the `abc` SHA-256
vector. The Windows rc.71 source runner initially rewrote the streaming
counter assignment as the collection operation `merge` on an integer. The
counter expression now avoids that pre-typing rewrite. The changed source
accepted the vector and advanced both counters to three. The first assigned
message-block byte then read back as `<unknown>`. This locates the failure
before the compression rounds and ties it to the already reproduced indexed
array write defect. The logs are `package-sha256-vector.log`,
`package-sha256-counter.log`, and `package-sha256-block-state.log`. The last
log verifies the counters only. The digest and archive checks require a
producer with the interpreter indexed-write repair.

## Pure Ed25519 verification of a registry snapshot

The configured signature provider needs to run in the self-hosted CLI.
The earlier `rt_ed25519_verify_checked` path depended on a Rust-only symbol,
so the registry now calls the same pure verifier used by other Simple
authority readers. The independent OpenSSL fixture first failed on unknown
point-coordinate bytes after replacing the final array element. With that
byte appended in masked form, the next attempt reached field reduction
and hit `unresolved method call: merge (receiver kind i64)` at
`ed25519_field.spl:188`. The logs `package-registry-pure-signature.log`
and `package-registry-pure-point-load.log` capture both changed runs.
No passing signature verification or tamper-refusal marker was produced.

The compiler source now leaves `value = value + other` as ordinary assignment
when `other` is not a singleton array literal. HIR interpretation already
handles numeric addition and array concatenation. MIR already dispatches typed
array `+` to the runtime concatenator. The previous frontend rewrite could turn
any identifier addend into a method call before type resolution. Tests cover
unsigned carry, array order and the retained literal optimization. Array `+`
with a variable RHS now goes through regular concatenation, which may allocate.
Running the frontend test through the rc.71 source interpreter reached HIR
completion, then stopped at a nil SHA-256 input during full frontend setup.
The pared-down AST arena probe avoided that setup and reached HIR completion
in 36.5 seconds, then stopped on an unlocated `invalid operands for +`. See
`collection-identifier-addend.log` and `collection-identifier-addend-arena.log`.
Neither run executed the rewrite assertions under a rebuilt compiler.

## Package-only Windows native build

The RC.71 producer ran `native-build` for `src/app/pkg/main.spl` with an
entry closure on `x86_64-pc-windows-msvc`. LLVM rejected the pre-existing
`for line in log_options_help()` loop in `print_help`. The worker reported
`E-BACKEND-LLVM-CONST-TYPE` for the integer constant `1` lowered into a
void destination. The attempt is in
`D:/t/simple-pkg-preview-20261130/native.log`, with worker evidence under
the adjacent `cache/diagnostics` directory. The compact imported-call
iteration needs a compiler regression case. The package entrypoint now
materializes the typed list and uses indexed iteration to preserve help
order while avoiding that lowering path.

The retry completed MIR and native code generation and reached the link phase
with 167 objects. The default MSYS2 `clang-cl.exe` exited with Windows status
`0xc0000135` during compiler selection, and runtime symbol inspection failed.
`native-help-retry.log` retains that result. The official LLVM 23.1.1 binaries
recorded for RC.71 compiled a Windows SDK probe and inspected its symbol with
`llvm-nm`. The next package build selects those binaries explicitly through
`SIMPLE_CC`, `CC`, `SIMPLE_NM` and the process-local tool search path.
That build compiled all 45 runtime C objects. Windows linking then failed on
the TLS stream client and server symbols referenced by the shared
`tls_sffi` module. The selected runtime C inventory did not supply that
module's full ABI. The evidence is in `native-official-llvm.log`.

The current bounded registry transport calls the OpenSSL stream ABI.
`runtime_https_openssl_core.c` enables that implementation only for
non-Windows builds. Its Windows fallback fails the connection, independently
of archive or signature correctness. The registry now routes Windows GETs
through the WinHTTP provider in `runtime_native.c`. The request keeps its TLS
hostname and uses the configured IPv4 address as a resolution override.
The Windows C source passed syntax checking with LLVM 23.1.1. The extracted
provider passed loopback cases at exact and undersized byte limits, reached
the pinned address for an unresolvable name, and refused an untrusted
certificate. A Windows native client linked
against this change is still required to qualify the Simple-to-runtime path.

The package client's closure now takes DNS and the four bounded TLS stream
calls from narrow owners. Browser callers keep their existing wrappers.
MSVC runtime composition includes the existing C stream owner, whose
Windows stream calls report unavailable. Windows registry GETs use WinHTTP.
The standalone C object exported the four expected symbols when compiled
and inspected with LLVM 23.1.1.

The focused pack diagnostic failed before lowering because its entry was
absent from the RC.71 frozen SCV inventory. Opting into an unfrozen test
scan then hit `SOURCE_ROOT_SELECTORS_MISSING`. The full-client diagnostic
uses the tracked package entrypoint and supplies the newly listed runtime
owner explicitly so the older producer can link it.

That build linked and produced the Windows package client.
`native-tls-closure.log` records 171 linked objects. The subsequent signed
fixture attempt reached the normal `pkg install` command and reported
`Only compiler installs specify --phase, and compiler installs require it`
for a library with no phase. The candidate's native evaluation of the
combined optional-presence comparison did not match the required parser
behavior. The source now checks the numeric phase argument before
constructing the optional compiler phase. A rebuilt client must rerun
the signed install on this path.

Native replay of the public greeting registration also found that
`parse_manifest` ignored top-level metadata in `package.sdn`. It handed
registration an empty package name even though the manifest declared
`@ormastes/greeting`. The parser now reads both supported layouts
through the same SDN tree and rejects conflicting values.

For manual execution, setting `SIMPLE_BINARY` to the package-only binary
also selected it as the SSpec child runner. The run stopped before
scenarios because the spec lacked `@cover`. The spec now declares its
coverage target and selects shell package commands with
`SIMPLE_PACKAGE_CLI`, leaving `SIMPLE_BINARY` for the full compiler.
With an explicit 120-second budget the corrected runner reported child
exit status 1 after 84 seconds. Its separate result database lane also
failed in `test_db_lane_main.spl` with `invalid operands for <=`.
The explicit-budget run is recorded in `manual-sspec-120s-native-cli.log`.
The failure produced zero passing scenarios.

The candidate interpreter initially resolved the manifest's generic SDN
`parse` call to a SemVer method. Using the named SDN configuration parser
keeps the existing grammar and selects its owner explicitly. A separate
`parse_untrusted` experiment reached the SDN owner, then hit the
candidate's text-to-bytes failure in the depth scanner. The native
rebuild exercises the authored registration path through the real parser.


## Native signed offline install and Windows ABI

The retry that omitted the explicit target generated 171 objects and
compiled the runtime, then selected the Windows GNU linker. Its error
required a GNU clang driver. The retry with
`--target x86_64-pc-windows-msvc` linked 172 objects and published
`D:/t/simple-pkg-preview-20261130/simple-pkg-offline.exe`. The artifact SHA-256
was `407a09ecb8970ce7493a78068956ce792113cb7d0cf84fed086da74cd8bc707f`.

Native `pkg pack --release-sidecar` produced a 590-byte archive with
SHA-256 `35dc6bfd8da185fa55ddc230ff72bf0e321e0a61dcba541178a50d43c7974ddc`.
An independent tar/gzip reader checked the archive members and actual
payload, and the sidecar bound that exact digest and length. Native
`pkg register` rechecked the real public repository and reused the exact
reviewed submission bytes. The existing request ID was
`358bb3b69c2439401a922e32663e212c43f89ef849b2f1368be040b717afa3d8`.

The same native client verified and selected the signed offline fixture
before attempting to stage its manifest. It refused separately tampered
snapshot signatures and package archive bytes. Each refusal returned
status 1 and left the isolated store without an active pointer. The
positive attempt reached the mode check for `metadata/package.sdn` and
returned `Staged file mode could not be verified`. This compiler
producer does not split the declared text arguments for the rooted
mode primitive, whose native ABI expects pointer/length pairs.

The HTTPS fixture exited 1 with `http_status_refused`. That diagnostic
alone does not identify a certificate refusal. The WinHTTP boundary's
raw runtime tuple is currently consumed as a static tuple by the
candidate compiler. The protected native certificate check and the
short-lived fixtures used the existing Windows trust store.

The direct SSpec child printed the suite heading, then failed with
`invalid operands for <`. It did not report a passing scenario. This
failure occurred before the test-runner database lane, which independently
reported `invalid operands for <=` during the earlier runner invocation.


Additional native refusal cases verified the signed package denial
`fixture-quarantine`, a genuinely signed expired snapshot, and a missing
digest-addressed archive. Each returned status 1 and left its isolated
package store without an active pointer.

The refined SSpec probe entered the first case, returned the exact package
client path from the environment, and confirmed the executable exists.
The error occurred after entering the shared
`std.nogc_sync_mut.io.process_ops.process_run` path. The probe provides
no source span inside that owner, so the failing inner expression is
unconfirmed. The exact probe and log are retained at
`D:/t/simple-pkg-preview-20261130/package_manual_spec_process_probe.spl`
and `manual-process-boundary-probe-frozen.log`.

The targeted file-ops source audit exits at its first grep for the removed
`rt_file_mmap_read_text` declaration. The exact same declaration is
missing on the prior commit. The package mode and staged generation require
their separate native verification.


The following retry used the rooted staged-mode ABI adapter and the typed
WinHTTP response decoder. It linked 172 objects into
`D:/t/simple-pkg-preview-20261130/simple-pkg-offline-abi.exe` with SHA-256
`74a9629468831a091e82530632d4acde0e603e84129242922d852cc1b5d20de2`.
The package command activated the exact signed 570-byte archive with
SHA-256 `f73b6c6be0bb518719edf82bc689b3cca5b05c36a442ea868f2b93760f5254c1`
in a fresh Windows store. An independent script verified the installed
greeting source bytes and a single active pointer. The second command
returned `already_active` and preserved the pointer bytes and write time.
The loopback HTTPS fixture with an untrusted certificate returned
`http_windows_exchange_failed` and created no active package. The native
checks used a supplemental existing runtime object with the RC.71
producer and provide package-preview evidence on Windows.


A same-key policy transition used freshly generated signed generations 1
and 2. The generation-1 snapshot activated the greeting archive. The
generation-2 package denial refused the next install against the same
active payload. Replaying generation 1 then failed the recorded rollback
floor. Both attempts preserved the active pointer bytes and write time.
This exercised the package manager's existing active generation, with an
independent signed fixture and no live catalog changes.

## Release qualification with RC.71

The release check campaign identifies source commit
`6ac9c14c414bf8040d814efefe8124471e72902c` and records individual logs
under `D:/t/simple-pkg-preview-20261130/required-release-qualification-6ac9c14/`.
The compiler check exited 1 with 7 diagnostics and the library check
exited 1 with 61. Both had byte-for-byte identical diagnostic lines
on the unchanged release-pin comparison worktree. The MCP and LSP MCP
source checks also reported missing module surfaces. The MCP stdio
integration runner reported child exit 1 and no passing case evidence.

GitHub's structural gate for the same PR head identified four failing
rows covering dual runtime implementations, new public primitive
declarations, nil sentinels outside a representation boundary, and text
byte/code-point units. The repairs use a separate worktree so the
qualification campaign retains its original source identity.


The isolated transitive metadata worktree contains the strict version
model, signed-shard version enumeration, and typed dependency sidecar
codec. RC.71 executed all seven SemVer examples in the focused SSpec.
The shard probe passed version projection and duplicate checks before an
older Ed25519 interpreter method failed. The dependency probe reached the
typed/host checks, canonical sidecar encoding and real byte conversion.
RC.71 then reported `cannot cast unknown to an integer` while hashing
those input bytes, before structured sidecar decoding. The leaf sidecar
probe passed. These results leave signed nonempty graph qualification pending.

Microsoft's WinHTTP concurrency contract prohibits closing a synchronous
request from a watchdog thread while an operation uses its handle.
Source review found that race in both Windows transport owners. The
asynchronous owner repair is in the isolated structural-gate worktree.
The verified offline install and moderation receipts above use local
snapshot bytes and do not exercise that transport.

The native MCP build reached staged code generation and hit its 1500-second
diagnostic budget without producing a final executable. The independent
native LSP MCP build started afterward with its own budget and log.


The corrected WinHTTP owners initiate operations asynchronously and retain
callback storage until final handle-closing notification. Two native C
loopback cases passed, covering real send/receive/read bytes with normal
retirement and a pending read that canceled at its 1-second deadline.
Five Rust owner tests passed, including a stalled TLS peer, callback
retirement, and the flat caller header shape. The full C runtime source
also passed LLVM 23.1.1 MSVC syntax checking. The independent logs are
under `D:/t/simple-pkg-preview-20261130/winhttp-async-proof/`.


The Windows Rust runtime crate check completed successfully with the
full checked-out SDK sources. The original bounded qualification campaign
reported a timeout in both native tool rows after 1500 seconds each.
GitHub structural checks passed for the package PR at
`7381d8875bd099bdad6cc7e8df363d5e59489fce`.

The native preview built from this package source had SHA-256
`988c4a7305f42a3699b40137f6839984bdbd1f2656b81326473e559da8bcd5fa`.
It again installed the exact signed offline fixture and retained the
active pointer on repeat. Its integrated Windows HTTPS test refused
the request before sending a TLS ClientHello. A separate executable
using the exact revised C transfer function did send ClientHello and
timed out at 1203 milliseconds with a 1200-millisecond budget. This
isolated an additional caller-boundary issue. The RC.71 producer lacks
the newer bounded WinHTTP tagged-text entry, so the runtime wrapper
now accepts both of the existing registered string carrier forms and
reports the failed request-validation category through the client.

The integrated retry built source `2a2a7b4ec4aea3952f1ec75904827c611c434ec1`
with the same RC.71 Phase 4 producer and the C owner supplemental
object. The executable SHA-256 was
`2203d474a3c2c4aa3bc6b5c9a265bf8585d166fa5f03fd02c45db4d5d27e0197`.
A loopback TCP peer observed a TLS ClientHello from `pkg install` and
intentionally sent no TLS reply. The CLI exited 1 after 15.015 seconds
with `http_windows_exchange_failed: HTTP request timed out`. The peer
and client both terminated, and the fresh package store contained no
active pointer. This exercises the production CLI, the SFFI caller
boundary, and the request deadline during a pending TLS handshake.
A successful certificate-verified HTTPS package installation remains
unqualified.

The independent harness and exact build log are under
`D:/t/simple-pkg-preview-20261130/` as
`fixture/verify_native_windows_deadline.py` and
`native-pkg-async-carrier-2a2.log`. The
[GitHub structural gates](https://github.com/ormastes/simple/actions/runs/46420549825/job/141854283609)
passed on that source revision.

The same executable completed certificate-verified TLS to
`raw.githubusercontent.com` at the approved registry repository commit.
The requested snapshot was absent and reached the client's
`http_status_refused` path. The store held no active pointer. This test
covered the normal HTTPS status path with a public certificate.

The process-governor ABI SSpec attempt reached the direct native lane with
an explicitly pinned RC.71 producer. The candidate runner's
`--refresh-source-authority` option is unavailable in that producer. The
retained generated wrapper could not enter the producer's frozen source
inventory. A bounded direct-source diagnostic found its entry closure, then
stopped at `SOURCE_ROOT_SELECTORS_MISSING` during source loading. The six
diagnostic attempts yielded no executed governor examples. The authored
manual SSpec and generated manual evidence remain pending.

A signed offline archive above the network body's limit provided a regression
test for the local provider. The previous client rejected the 4,209,088-byte
archive and left the store inactive. The rebuilt client at
`0e67084215620596ca26f21820b6417a74b6f64b`, executable SHA-256
`7714d7b701bb3a05e56f645d168f6ee631123c7346887d4fe94df5a0ba16db79`,
returned `activated` with archive digest
`1fb21a0b2286f608d94959b6622562374286ea671b354a675b02c76aaeed009a`.
An independent SHA-256 of the installed 4 MiB binary payload matched
`a90d99d0451ecb21adb13e7ca94d8fa06702aeed5a4738fdbd24176bf4f42687`.
The empty test store contained exactly one committed activation pointer and
one installed copy of the payload. Offline install now shares the local
pack and inspect archive limits. The existing online bounded GET retains
its 3 MiB limit.

## Standalone project and exact Git replay

The earlier Windows preview refused a standalone project's package
storage because the ambient resolver required a Git worktree. The CLI
now uses the same storage policy with the current project directory as
the anchor when no Git worktree exists. The Windows build from
`815284d9c18c03c7c12cd3504e4de0f3d79088b8` had SHA-256
`54dc661f9c559df4686ac96a7d88f074aca527d53535e9bb2871d8862ea51f1b`.

The native CLI installed the signed offline greeting from a plain
directory into an isolated store and committed one active pointer. Its
installed source hash was
`9d4757dfcc230c0d7bc78d723f5a58f0ed06af93a37839675f83ae0c6d71c431`.
A separate local Git fixture generated a real lock for
`7a845ae59c5feec6effde579e514a84e8ef23b4e`, moved the publisher branch to
`dd2f44df3dee3bd5101b629ed0e91984d89619f4`, and ran `pkg install --frozen`
in two standalone consumers. Cold and warm both installed the original
source bytes, preserved the lock bytes, and used the same cached commit.

The frozen fixture exposed Git for Windows' POSIX tools on PATH to
qualify exact replay independently of package view creation. Without
those tools, the same client reaches the clone and fails while creating
the dependency view. The earlier exact-lock diagnostic also failed in a
deep fixture directory with Git's filename-length error. Portable view
materialization and bounded cache key paths remain required.

## Windows Git dependency views and bounded cache identity

Source `5941f332e312788c37d82fb7ce992962cf973e6b` built a native
Windows client with SHA-256
`f6916a41ff3a50afeabe3923dd244ee9d2390805e4e431684e2f3342a02faea0`.
The regression fixture used Git for Windows without its POSIX tools on
PATH. A publisher directory that would exceed the old expanded cache path
limit produced a 64-character cache key. The fixture independently
calculated its exact SHA-256 key from the source URL and locked reference.

A first standalone install generated a real lock. After the publisher
advanced its branch, both the cold and warm frozen installs used the old
commit, preserved the lock, and matched the expected source bytes.
Repeating installation into an unchanged view preserved file and Git
index modification times. An existing user directory was refused and
its contents remained intact. The installed clone could still read its
commit and payload after the shared cache was moved. A separate frozen
install reused an exact clean legacy cache while its publisher was
unavailable.

Windows Git view creation uses a private detached checkout followed by
no-replace publication. Replacing a changed view and materializing
Windows path dependencies remain open. Git submodules and symlinks
require their own view profiles. The independent regression driver is
`D:/t/simple-pkg-preview-20261130/fixture/verify_native_git_views.py`.
