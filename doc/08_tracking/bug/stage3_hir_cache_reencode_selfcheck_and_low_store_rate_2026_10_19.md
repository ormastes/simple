# Stage 3 HIR cache: reencode SELFCHECK failures and almost no stores

- Status: FIXED (2026-12-14 — `P3b` `1,746/1,746` = 100% stores, `P4a` `1,745/1,745` = 100% stores, `0` `selfcheck_failed`; see `doc/09_report/release/rel100_carbon_p3_p4_build_2026-12-14.md`)
- Date: 2026-10-19 (updated 2026-12-13)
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

## Stage I update (2026-12-13) — `verification_pending`

- **Root-cause fix already in `release/1.0.0`**: Commit `4bfbdd605f0`
  (`src/compiler/20.hir/hir_codec_key_order.spl:284-295`) fixed
  `hc_order_symbol_id_keys_v1` to push `values[index]` directly instead of
  binding `val key: SymbolId = values[index]`. Under native codegen the typed
  local copied the `SymbolId` struct, breaking identity-keyed `Dict<SymbolId, _>`
  lookups in `generated/hir_codec.spl` (causing silent `codec` refusals for
  functions and `field=1 expected=<n> got=0` re-encode drift for
  structs/enums/classes, leaving only 25 declaration-free facades of 771 Stage 3
  modules).
- **Seed verification specs (2026-12-13, `win-gnu/bootstrap/simple.exe`)**:
  - Verify TC: `test/01_unit/compiler/hir/hir_codec_real_module_reencode_spec.spl` — **4/4 PASS** (exercises `hir_codec_roundtrip_selfcheck`, `hir_module_decode_reason`, `hir_module_decode_stable`, and exact re-encode byte equality on real modules `src/lib/common/traceability/schema.spl`, `src/compiler/00.common/driver_core_modes.spl`, `src/lib/common/plugin/iface_id.spl`, and `src/compiler/00.common/driver_core_types.spl`).
  - Acceptance SSpec: `test/03_system/app/compiler/feature/hir_cache_store_selfcheck_real_modules_spec.spl` — **4/4 PASS** (exercises `hir_cache_selfcheck_blob` and `hir_cache_first_difference` on `schema.spl`, `iface_id.spl`, truncated blobs, and drifted re-encodes); mirrored manual at `doc/06_spec/03_system/app/compiler/feature/hir_cache_store_selfcheck_real_modules_spec.md`.
- **Why `verification_pending` (not `fixed`)**: Seed interpreter evidence alone
  cannot verify native C-runtime struct-key identity or native P3->P4 store
  rates. Closure requires real native build evidence in `TODO-BG4`.
- **`TODO-BG4` native counters to measure when `New P3` builds `New P4`** (from `src/compiler/80.driver/driver_hir_cache.spl:1222,1525,1539,1708`):
  1. Final `[hir-cache]` summary line: `hits`, `misses`, `stores`, `refused`, `io_failed`, `reason`, `selfcheck`, `selfchecked`, `selfcheck_failed` — require `selfcheck_failed=0`, `refused=0`, `io_failed=0`, `stores` near full closure (not `25/771`), and `hits > 0` on resume.
  2. `[hir-cache] SELFCHECK FAILED ... reason=reencode ...` count — require `0`.
  3. `[hir-cache-store] refused reason=decode ...` and `[hir-cache-store] refused reason=codec ...` counts — require `0` (including `src/lib/common/traceability/schema.spl`).
  4. `[hir-cache-store] rate attempts=<N> stored=<N> refused=0 io_failed=0` — require `stored == attempts`, `refused=0`, `io_failed=0`.
