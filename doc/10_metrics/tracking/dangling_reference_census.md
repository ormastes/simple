# Dangling reference census for TODO 1444

The Linux checkout at `d017eadac04e566d76bccb9adc565faa1d6126f9`
reported 89 findings across 21,420 tracked source files. With the restored
modules staged, `sh scripts/check/check-dangling-references.shs` reported
49 findings across 21,422 files and exited 1. All 14 checker fixtures passed.
Ten reports concerned bare enum variants. Ten more concerned tracked test
fixtures and helpers. These providers now resolve only under the named test
module. The other 20 findings were addressed in source and imports.

| Owner | Remaining | Follow-up |
| --- | ---: | --- |
| Compiler cache | 14 | Recover the native object identity codec and match the existing NOS1, NOA1 and NOR1 byte and digest vectors. |
| Compiler loader | 7 | Restore the parser SIMD execution capability owner and verify its affinity checks. |
| Compiler Rust standard library examples | 10 | Migrate UI examples to current providers or establish their supported package root. |
| Compiler Rust standard library and tools | 16 | Resolve legacy host, SDN, network and tooling imports under their actual module roots. |
| OS crypto | 1 | Resolve the missing bignat modular exponentiation function used by P-521. |
| OS package CLI | 1 | Restore the full-file reader used by package inspection without silently truncating input. |

## Verification limits

The compiler-library interpreter passed three milli-unit examples, two
capability rights examples, eight macro and resource generator examples,
four static leak-check examples and two package authority examples. The
package adapter shell contract passed. The loader integration spec passed
two of three examples. The third still requires the interpreter load
facade. No package publication or native runtime qualification was tested.

Five block backend and five FAT32 examples failed in both the original
and edited specs before reaching the changed assertions. The interpreter
could not resolve `_block_device_identity_owner_v1` inside the mutex call.
Recheck these ten cases on the deployed runner. Keep the overall issue
open until the outstanding owners and registration audit are resolved.

## SPK input and shared list mapping, 2026-12-15

The scan with these changes on e5f940a585aa found 46 references across
21,503 files and exited 1. Compared with the 49 findings above, only the
two list mapper imports and the package reader import disappeared. The
standard library and tools group now has 14 findings. The package CLI has
none. The other four groups are unchanged.

Two compiler-library interpreter examples reproduced the missing mapper
and passed after both consumers imported the sibling implementation.
Five SPK examples exercised the production read loop with injected file
operations, including short binary reads, EOF, an oversized package and
open, read and close failures. Guest verification of the actual descriptor
calls and CLI remains open. Prior wiring and registration checks reported
success with existing debt, including unregistered non-bare sites.

## Filesystem, network and prime inversion, 2026-12-15

The scan on 9379d8482a81 with this patch found 39 references across
21,503 files and exited 1. Four legacy filesystem imports now resolve to
fs_sffi. A shell regression checks the re-exports and every native call
name in the three common consumers. Two NetError examples passed for the
legacy provider. Live TCP and UDP tests still require core.result and
the legacy runtime. The remaining groups are cache (14), loader (7),
legacy UI examples (10) and legacy library and tools (8).

Both inversion adapters failed on the absent mod_exp before the change.
Three examples passed using fixed.mod_inv_ct with small prime moduli and
a two-limb boundary. These probes do not establish full-width P-521
correctness or timing properties. Keep full-size vectors outstanding.
The cache digest preimages remain unresolved. The parser capability
provider and companion AVX2 lowering module still require implementation.

## Legacy database, discovery and type inference, 2026-12-15

The scan on 3c5bfd168a97 with this patch found 33 references across
21,504 files and exited 1. Six reports disappeared and none were added.
The remaining groups are cache (14), parser capability (7), legacy UI
examples (10) and legacy deployment HTTP URL imports (2).

The legacy database never used the missing simple_sdn imports. Reading
an absent database could write the lock marker into the data path.
Three interpreter examples verified sidecar locking, updates and
two appended SDN rows. Four type inference cases exercised tuple order,
arity failure, successful unification and variable binding. The previous
success path evaluated an unbound Unit value.

Explicit path casts failed in the interpreter. The path aliases follow
the synchronous host text convention. A temporary directory and Unicode
filename exercised the aliases with host file operations. A wiring check
covers the legacy exports and callers. End-to-end async project discovery
was not exercised.

## Legacy HTTP URL imports, 2026-12-15

The scan on f26259faf0fe with the URL provider found 31 references
across 21,505 files and exited 1. Only the two missing HttpUrl findings
disappeared. A separate import probe rejected the unqualified units.url
path. The corrected std.units.url import passed under the legacy root,
and a scoped scan of the provider and all three consumers reported zero
findings. The five parser examples cover original query spelling, local
HTTP, missing authorities, unsupported schemes, ports, IPv6 framing and whitespace.
No network request was sent. The remaining groups are native object cache
(14), parser capability (7) and the legacy UI examples (10).

## Counter example, 2026-12-15

The scan on cdbf608bf42d with the counter migration reported 30 findings
in 21,505 files and exited 1. Only the old widget_renderer import dropped.
Nine findings remain in the other UI examples, 14 in the object cache
and seven in parser capability checks.

The original counter failed to parse at its first button closure. The
example now uses the current widget tree and synchronous terminal facade.
Two interpreter examples checked shortcuts, step selection, reset, mouse
hit regions and repeated rendering. A Linux PTY reproduced a lost mouse
sequence when mixing buffered and timed reads. After switching to a single
timed reader, it verified keyboard and click updates and terminal restoration.
A second PTY case verified a batched click, shortcut and Escape. Windows
and deployed native execution remain unverified.

## Legacy UI examples migration, 2026-12-16

Migrated the three remaining legacy UI examples (`ui_shared_backend_example.spl`,
`ui_cross_platform_complete.spl`, and `vulkan_gui_demo.spl`) off removed
`core.*`, `ui.*`, and `ui.renderer.*` modules onto live `common.ui.*`,
`common.io.window_event`, `nogc_sync_mut.ui.session`,
`nogc_async_mut.game2d.backend.trait`, `gc_async_mut.gpu.engine2d.backend_software`,
`gpu.engine2d.color`, and `app.ui.{none,web,electron,vscode}.backend` providers,
eliminating all nine remaining UI-example dangling references. Scoped
`check-dangling-references.shs --path src/compiler_rust/lib/std/examples` (with
selftests) passed (`43 file(s) checked, 0 dangling references`), a scoped
scan across all `21` modified/added `.spl` files passed (`21 file(s) checked, 0
dangling references`), and `check-spec-missing-path-vacuity.shs
test/01_unit/app/tooling/legacy_ui_examples_spec.spl` passed (`1 specs checked,
0 missing-path references`). The 21 compiler findings (`14` in
`native_object_publication_decision_v1.spl` and `7` in `parser_structural_*.spl`)
remain open; the full 21k-file corpus scan was not re-run.

On pure-Simple Stage-4 `rc.71` (`x86_64-pc-windows-msvc`, interpreter mode,
keeping `origin/release/1.0.0`'s `src/lib/common/text_bytes.spl` and
`src/lib/common/crypto/sha256.spl` plus its iterative `access_snapshot.spl`
tree traversal, with supporting fixes across `src/lib/common/ui/*`,
`src/lib/nogc_sync_mut/ui/session.spl`, `src/app/ui.{none,render,web,electron}/*`
including value-returning `UiNoneDequeueResult` and wraparound `render_history`
rebuild, `src/lib/common/io/window_event.spl`,
`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` with cached
`_sw_write_span_mode` probing and `.push(...)` pixel rebuild fallback, and
`src/lib/nogc_sync_mut/sffi/host_heap.spl`):

- `ui_shared_backend_example.spl` exited 0 (`Shared backend example complete: patches=1, todo_widgets=17`).
- `ui_cross_platform_complete.spl` exited 0 (`Cross-platform UI complete: settings_patches=1`).
- `vulkan_gui_demo.spl` exited 0 (`Vulkan GUI demo complete: backend=software, count=2, pixels=3072, non_zero=3072`).
- `test/01_unit/app/tooling/legacy_ui_examples_spec.spl` passed all three `it`
  blocks (`... ok`, exit 0) via `simple.exe run`; two production red/green
  mutations verified non-vacuity: mutating `apply_counter_action` `"increment"`
  in `ui_shared_backend_example.spl` failed Test 1 (`Expected 0, got -1; Expected
  0 to be greater than 0`), and mutating `sw_backend.clear(rgba(44, 62, 80,
  255))` to `rgba(0, 0, 0, 0)` in `vulkan_gui_demo.spl` failed Test 3 (`Expected
  0 to be greater than 0`), with reverting restoring `3/3 ... ok`.

Verification limits:
- `ui_shared_backend_example` and `ui_cross_platform_complete` exercise
  `render_html` / `snapshot_envelope_json` rather than CSS-loading
  `generate_full_page` / `generate_webview_html` / `electron_render_ipc_json`
  because `rt_tls13_sha256` inside `unsafe` returns `nil` on `rc.71` and falls
  back to the pure-Simple `_sha256_u8_hex_push` loop on theme assets.
- `vulkan_gui_demo` renders via `SoftwareBackend` without importing
  `sffi_vulkan` (`std.sffi.dynamic` -> `dynlib_snapshot_registry_v1`
  module-init `mutex_new_gate(0)` panics `E-SFFI-MUTEX-001` on `rc.71`).
- `simple.exe test` wrapper on Windows `rc.71` was blocked by pre-existing
  `test_db_lane_main.spl` (`invalid operands for <=`) earlier in the lane, so
  final verification executed via direct `simple.exe run`.
- Verified on Windows `rc.71` interpreter only; native AOT compilation and
  Linux/macOS runs were not executed.

## Compiler cache and parser SIMD capability owners, 2026-12-18

Resolved the remaining 21 `src/compiler/` dangling references (14 native object
cache identity codec findings in `native_object_publication_decision_v1.spl`
and 7 parser SIMD execution capability findings across
`parser_structural_guarded_call_v1.spl`, `parser_structural_guarded_scope_v1.spl`,
and `parser_structural_package_owner_v1.spl`) together with the companion
bare-imported `parser_byte_avx2_lowering` owner:

- Added `src/compiler/80.driver/cache/native_object_identity_codec_v1.spl`
  implementing canonical `NOS1` (383 B), `NOA1` (237 B), and `NOR1` (171 B)
  binary codecs, strict UTF-8/NUL/bounds validation, and domain-separated
  SHA-256 identities (`simple/native-object-scope/v1`,
  `simple/native-object-action/v1`, `simple/native-object-result/v1`) matching
  every pinned golden digest vector.
- Added `src/compiler/80.driver/parser_simd_execution_capability_v1.spl`
  implementing `ParserSimdExecutionCapabilityReceiptV1`,
  `parser_simd_execution_capability_issue_verified_v1`, and
  `parser_simd_execution_capability_validate_with_affinity_v1` bound to
  `LiveSimdVerifierOwnerV1`, `ExecutionDomainAffinityLeaseOwnerV1`,
  `EnvironmentSnapshotV1`, `ParserStructuralMappingAuthorizationV1`, and host
  AVX2 availability (with domain-separated receipt digests and fail-closed
  negative controls).
- Added `src/compiler/70.backend/backend/native/parser_byte_avx2_lowering.spl`
  implementing `parser_structural_mask_scalar_v1` and
  `parser_byte_avx2_callable_bytes_v1` (42-byte x86-64 SysV AVX2 two-delimiter
  32-byte block classifier).
- Fixed private `_same_digest` cross-module collision across
  `parser_structural_guarded_call_v1.spl`, `parser_structural_mask_mapper_v1.spl`,
  and `execution_domain_affinity_lease_v1.spl`, added the missing `retain_count > 0`
  `Busy` guard in `parser_structural_mapper_close_v1`, removed `@tag:in-development`
  from the four loader specs, and updated `src/compiler/source_inventory.lock`.

Verification on Linux x86_64 (`bootstrap/simple`, interpreter mode, `--no-session-daemon`):
- `sh scripts/check/check-dangling-references.shs`: `PASS -- 21596 file(s) checked, 0 dangling references` (21 -> 0; `--selftest`: `14/14` fixtures correct).
- `test/01_unit/compiler/cache/native_object_identity_publication_v1_spec.spl`: 6/6 passed.
- `test/01_unit/compiler/cache/native_object_publication_validation_v1_spec.spl`: 3/3 passed.
- `test/01_unit/compiler/cache/native_object_identity_codec_v1_spec.spl`: 2/2 passed.
- `test/01_unit/compiler/backend/parser_byte_avx2_lowering_spec.spl`: 2/2 passed.
- `test/01_unit/compiler/80.driver/parser_simd_execution_capability_v1_spec.spl`: 2/2 passed.
- `test/01_unit/compiler/loader/parser_structural_guarded_call_v1_spec.spl`: 1/1 passed.
- `test/01_unit/compiler/loader/parser_structural_mask_batch_v2_spec.spl`: 6/6 passed.
- `test/01_unit/compiler/loader/parser_structural_mask_mapping_authorization_v1_spec.spl`: 5/5 passed.
- `test/01_unit/compiler/loader/parser_structural_package_owner_v1_spec.spl`: 4/4 passed.
- Related loader specs (`frontend_lexical_advisory_adapter_v1_spec.spl` 1/1, `frontend_lexical_advisory_result_validation_v1_spec.spl` 3/3, `parser_structural_source_buffer_v1_spec.spl` 2/2): passed.
- Verification limits: host lacks native thread AVX2 affinity pinning hooks in `execution_domain_affinity_lease_v1.spl`, so affinity lease acquisition fails closed (`AffinityRejected` / `Unavailable`) and live native `rt_parser_mask_call_u8x32` execution in interpreter mode remains unexercised; `baselined_guard_orphans_584` remains open under `check-guard-wiring.shs`.

## Host triage 2026-12-20 (lane ls-c, work/ls-c-20261220, Windows Git Bash)

`.spl` execution is not possible on this host; triage is host tooling + static
evidence. The "30 findings" are the residual set recorded in the
2026-12-15 counter-example section: 9 legacy-UI-example references, 14 native
object cache references (all in `native_object_publication_decision_v1.spl`),
7 parser SIMD capability references (3 `parser_structural_*` files).
Resolutions capped at 10 per lane brief; everything else gets a disposition.

**Host tooling results (all run in this lane):**
- `check-dangling-references.shs --selftest` — PASS, 14/14 fixtures.
- Scoped `check-dangling-references.shs --path` over
  `src/compiler/80.driver/cache/native_object_publication_decision_v1.spl` +
  `native_object_identity_codec_v1.spl` — PASS, 2 files, 0 dangling.
- Scoped `--path` over the 3 `src/compiler/99.loader/parser_structural_*` files,
  `src/compiler/80.driver/parser_simd_execution_capability_v1.spl`,
  `src/compiler/70.backend/backend/native/parser_byte_avx2_lowering.spl`,
  `src/compiler_rust/lib/std/examples`, `src/os/tools/pkg`, `src/app/pkg` —
  PASS, 145 files, 0 dangling.
- `scripts/audit/spk-crypto-policy-guard.shs` — PASS (pkg-inspect host tooling).
- `check-extern-registration.shs` — PASS: 16524 declaration sites,
  1817 non-bare unregistered (existing debt), rc=0.
- `check-guard-wiring.shs` — **FAIL: 4 NEW unwired guards**
  (`check-freebsd-pkg-staging.shs`, `check-simpleos-arm64-gpu-scanout.shs`,
  `check-typed-queue.shs`, `check-watchdog-proc-stat-detached-zombie.shs`),
  551 baselined unchanged, 0 stale/bad baseline lines. New infra debt owned by
  those four scripts' authors — unrelated to the 30 findings.

**RESOLVED-MOVED (10, with demonstrated evidence):**
1-7. The 7 parser SIMD capability findings — RESOLVED-MOVED to
  `src/compiler/80.driver/parser_simd_execution_capability_v1.spl`
  (`ParserSimdExecutionCapabilityReceiptV1`, verified/validated entry points)
  plus the bare-imported companion
  `src/compiler/70.backend/backend/native/parser_byte_avx2_lowering.spl`;
  all three `parser_structural_*` consumer files clean under the scoped scan.
8-10. Three of the 14 cache findings — RESOLVED-MOVED to
  `src/compiler/80.driver/cache/native_object_identity_codec_v1.spl`
  (canonical NOS1/NOA1/NOR1 codecs, domain-separated SHA-256 identities);
  `native_object_publication_decision_v1.spl` + codec file clean under the
  scoped scan; golden-digest spec receipts stand from 2026-12-18
  (6/6, 3/3, 2/2).

**Dispositions (one line each):**
- Remaining 11 cache findings: same provider file and same PASS scan as items
  8-10; resolved per 2026-12-18 receipts; formal closure with compiler-cache
  owner. No dangling references remain at HEAD.
- 9 legacy-UI-example findings: resolved by the 2026-12-16 migration (3 examples
  onto live `common.ui.*`/`nogc_*`/`gc_*` providers, scoped scans 0 dangling,
  re-verified in this lane's 145-file scan); Windows-native and Linux/macOS
  runs NEEDS-RUNTIME.
- pkg inspect (SimpleOS, "restore the full-file reader"): the reader is
  `read_spk_file` in `src/os/tools/pkg/spk_file.spl` — reads to EOF via
  `_read_spk_stream` with loud errors on over-limit (`Err("SPK exceeds file size
  limit")`), no silent truncation; consumed by `src/os/tools/pkg/pkg_cli.spl`
  (line 124) and the bounded hosted `src/app/pkg/inspect_cli.spl`; host tooling
  (spk-crypto-policy-guard) PASS. Guest descriptor-call/CLI verification on a
  deployed SimpleOS NEEDS-RUNTIME.
- Legacy socket (TCP/UDP) + HTTP request integration: NEEDS-RUNTIME — live
  request/response paths require the legacy runtime; this host lane sends no
  network traffic (consistent with the 2026-12-15 record: no network request
  sent).
- Full-width P-521 inversion: NEEDS-RUNTIME — `mod_inv_ct` exists in
  `src/lib/common/math/bignum/fixed.spl` and both adapters in
  `src/os/crypto/ecdsa_p521.spl` (lines 149, 358) with a 3/3 spec receipt;
  full-size vectors and timing properties remain unproven by any lane.
- Native AVX2 execution + affinity pinning: NEEDS-RUNTIME — lease fails closed
  by design without native hooks; live `rt_parser_mask_call_u8x32` unexercised
  in interpreter mode.
- Guard orphans: 551 baselined unwired guards remain known debt per
  `check-guard-wiring.shs`; PLUS 4 new unwired scripts listed above — needs a
  wiring/baseline lane before this row can close.
