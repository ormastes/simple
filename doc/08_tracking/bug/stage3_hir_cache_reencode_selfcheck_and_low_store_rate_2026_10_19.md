# Stage 3 HIR cache: reencode SELFCHECK failures and almost no stores

- Status: OPEN
- Date: 2026-10-19
- Platform: aarch64-unknown-linux-gnu
- Affects: Stage 3 resume from an admitted Stage 2 (r8, sha256
  `552150e7...15d8`); defeats "restart from the failed module via cache hits".

## Observation

During the 44 GiB-capped Stage 3 run (HIR 771/1315 reached) the log carried

```text
[hir-cache] SELFCHECK FAILED module=src/compiler/00.common/driver_core_types.spl
  path=src/compiler/00.common/driver_core_types.spl reason=reencode
  line=34858 field=1 expected=10 got=0; entry not stored
```

5 such lines by module 490. The Stage 2 matrix full-CLI builds (r1-r8) show
none of these; they refuse stores with `cache store refused (codec, not I/O)`
instead, so the reencode selfcheck is reached only on the Stage 3 lane.

After 771 lowered modules the Stage 3 HIR cache
(`stage3/<triple>/stage3-native-cache/hir/`) held only 25 `*.parser-v4.hir`
entries (6.1 MB); the frontend cache held 106 MB of `.fpc`. The next resume
with a changed compiler-ceiling env reported `cached=0` for both parse
(1315/1315) and HIR (231 modules) -- the ceiling env is part of the Stage 3
args digest, so the producer identity changed.

## Not yet established

Why `field=1` re-encodes as 0 (expected 10), and whether the silent non-store
of the other ~745 modules is the same refusal without a log line.

## Additional observation: Windows RC68 decode refusal, 2026-11-29

This is a new observation of the existing cache-store refusal symptom, not
proof that the earlier reencode failure and this decode failure share a cause.
No compiler fix or minimal reproducer has been established.

- GitHub run `46265956690`, job `141355859216`, standalone test runner build.
- Checkout source: `a2c858357cdd783ea37c156dc8de6b8175d62ddd`.
- Qualified RC68 MSVC-hosted P3 producer SHA256:
  `35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f`.
- Target: `x86_64-pc-windows-gnu`; separate target qualification recorded PASS.
- Actual module: `src/lib/common/traceability/schema.spl`, retained SCV snapshot
  `scv-revision-v2-f75c9ceed804f3e3072efee0f39662073ed2be044671f93a01fd327963b4e9ff`.

The actual `simple_test_runner.build.log` lines 102-103 report:

```text
[hir-cache-store] refused reason=decode detail=reader kind=malformed detail=truncated line=48359/48359 token= ...; entry not stored (further decode refusals are only counted)
[hir-shard] cache store refused (codec, not I/O); module will be lowered by the main build: .../src/lib/common/traceability/schema.spl
```

Lowering continued. Line 192 reports `hits=15 misses=17 stores=15 refused=2
io_failed=0 reason=decode`, with `selfcheck=off`. This establishes a refused
store and repeated-work risk, not measured slowdown, corrupted execution, or
the precise serializer/reader defect. The second refused module is not named
by this rate-limited diagnostic.

This was **not the blocking build failure**: line 104 separately reports a MIR
ledger claim publication failure for `lib.common.crypto.secure_memory`
(`publish-failed`, claim temporary write or rename failed). No causal link
between that filesystem publication failure and this codec refusal is proven.
Binary acceptance and runner calibration were never reached.

Retained evidence is under
`C:/dev/lanes/phase4-tools-20261129/build/phase4-terminal-wave3/runner/` in the
downloaded run artifact, including `simple_test_runner.build.log`, producer
identity, and GNU-target qualification receipt. Investigation should first
isolate the real schema-module encode/decode operation with this producer and
retain its exact bytes before proposing a compiler repair. No new build,
reproduction, test, cache-policy change, or seed fallback accompanied this note.
