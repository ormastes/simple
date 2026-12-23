# Windows production dynamic backend providers are incomplete

Status: VERIFICATION_PENDING (P1). Simple-side admission/targets_wire wiring,
full-module portable MIR AOT request transport, and LLVM/Cranelift portable
object provider ABI/entrypoints/shared-link recipe are implemented and verified on
`linux_aarch64` (plus `x86_64-windows-gnu` clang syntax check); native Windows
DLL build and execution qualification remains pending on Windows (`todo:1292`).
Blocks the requested same-frontend, dynamically selected LLVM/Cranelift
full-bootstrap claim until qualified on Windows.

Audited source: `release_temp` base `cc05d7f451467657a6cf5fc464dfd09d8239ef9f`
plus unrelated ABI-receipt repair `79dbe072fc3`. Active frozen source `916be6`
and its bootstrap processes/caches were not modified. This is a production
backend-provider issue, not the hosted runtime's ordinary library primitives.

## Confirmed gaps

Update 2026-10-05: the Windows invocation gap in item 1 is repaired in the
existing runtime bridge through platform-specific open/symbol/close helpers.
Single and batch calls share the established session and buffer ownership path.
Borrowed admitted handles remain loaded until their external owner releases them;
legacy UTF-8 paths use Windows wide-character loading. No compiler logic moved
to C and no production provider export was added by this repair.

`backend_plugin_v1_windows_bridge_test.shs` passed 13 actual native fixture cases
with clang 23/MSVC: single/batch path and retained-handle calls, four provider
failure stages with release/close counts, bad descriptor ABI/size, malformed
request/MIR and missing DLL. Batch tests reject compile/finalize after finalization.
The first two setup attempts failed on Windows CRT deprecation warnings; the
third completed successfully. This is fixture lifecycle evidence, not full
provider qualification or a performance/RSS improvement measurement. POSIX suite
execution was not available in this Windows run. Items 2–5 remain open.

1. **Windows consumer invocation was unsupported (platform repair fixture-tested).**
   `src/runtime/runtime_backend_plugin.c:149` implements
   `spl_backend_plugin_run_v1`; its `_WIN32` branch at 161 returns status 102.
   Batch open at 192 returns -102 on Windows; batch compile at 224 and finalize
   at 247 likewise return 102. Loading a DLL and resolving its symbol cannot
   make these operations execute. The Rust interpreter extern at
   `src/compiler_rust/compiler/src/interpreter_extern/wsffi.rs:254` also returns
   status 102 on non-Unix; it is not an alternate Windows implementation.
   - **Update 2026-12-02 (`#13777` + `#13811` merged onto `release/1.0.0`):** `spl_backend_plugin_describe_v1` (`#13777`) and `spl_backend_plugin_run_v1` (`#13811`) in `wsffi.rs` are now enabled for `#[cfg(any(unix, windows))]` using `open_backend_library`/`lookup_backend_symbol`/`close_backend_library`, and `_dynlib_lifetime_gate_v1` in `src/lib/nogc_sync_mut/sffi/dynlib_lifetime_owner_v1.spl` was repaired (`#13811`). Rebuilt Windows seed (`845c6d58184`) passes `wsffi` 12/12 (clean `PATH` without `CC`), `dynamic_real_descriptor_spec.spl` 2/2, `dynamic_aot_admitted_parity_spec.spl` 3/3, and `dynamic_loader_spec.spl` 7/7 (with `SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1`). Production codegen providers (items 2–5) remain open.
2. **No production provider entry definition/build recipe was found.**
   Bounded searches of owned `src`, `test`, `scripts`, and `tools`, excluding
   vendor and target trees, found `simple_backend_plugin_v1(...)` definitions
   only in `test/fixtures/backend_plugin/dynamic_loader_provider_v1.c` and
   `test/01_unit/compiler/backend_plugin/fixtures/backend_plugin_v1_fixture.c`.
   The former returns integer 1 to test symbol presence; it is not a descriptor
   provider. The latter returns fixture text `module-ok`/`object-ok`, not real
   LLVM/Cranelift object code. Existing build scripts produce fixture `.so`
   files, not production backend DLLs. The header contains only a declaration.
3. **Request transport discards compilation configuration.**
   `src/compiler/70.backend/backend_plugin/transport.spl:127`,
   `backend_plugin_request_encode_v1`, emits only ABI u32, role u32 and capability
   mask u64. Runtime request construction at `runtime_backend_plugin.c:116`
   and 211 zero-initializes backend name, target, CPU, features, optimization,
   and MIR ABI digest. These fields exist in the C request but never arrive.
4. **Foreign descriptor semantic admission is incomplete.**
   `backend_plugin/loader.spl:40`, `load_dynamic_backend_v1`, constructs its
   local descriptor from the request and staged-file hash (line 54), then
   makes a receipt from that projection. Unlike the built-in path, it does not
   admit the actual foreign metadata through `admit_backend_plugin`.
   Runtime descriptor checks at lines 77 and 104 check ABI, structure sizes,
   and required function pointers, but not foreign provider version, MIR
   digest, role mask, target list or capabilities. A request-derived receipt
   does not prove the provider supports that request.
5. **MIR transport is not full-module semantics.**
   `src/compiler/50.mir/mir_serialization.spl:13`, `serialize_mir_module`,
   explicitly emits a functions-only compatibility JSON shape. The real
   `MirModule` at `mir_instruction_graph.spl:443` also has statics, constants,
   type definitions, and external layout traces. Dynamic transport uses this
   serializer at `transport.spl:196` and 208. A bounded named-decoder search
   found no matching production MIR module deserializer; absence of that
   search result is not a claim that every differently named decoder was
   exhaustively excluded. Full bootstrap cannot silently drop those fields.

## Existing callable ABI and ownership

Normative header: `src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h`.
Entry: exported `const simple_backend_descriptor_v1 *simple_backend_plugin_v1(void)`.
ABI and bridge versions are 1. Structures use fixed u32/u64 fields plus
pointer/length slices; foreign `struct_size` is a byte count checked against
native `sizeof`, distinct from the common Simple model's logical minimum 9.

- Request: ABI/size/role/reserved, backend/target/CPU/features/optimization/MIR
  digest slices, required-capability u64 mask.
- Descriptor: ABI/size, provider identity/version/build/MIR digest slices,
  role/capability masks, target wire slice, borrowed immutable vtable pointer.
- Vtable: `open_session(request*, session*)`, `compile_module(session, MIR,
  result*)`, `finalize_object(session,result*)`, `diagnostics(session,buffer*)`,
  `close_session(session)`, `release_buffer(session,buffer)`.
- Provider output `(data,size,owner_token)` remains provider-owned until copied
  and released exactly once. Final object result kind is 2. Adapter validates
  object magic and publishes through private same-parent staging.
- Transport envelope SBP1 is 32 bytes plus payload and diagnostic; admitted
  provider handle packet SBH1 is 16 bytes. The lease pins one loaded mapping,
  hashes private staged bytes before/after loading, and must outlive operations,
  buffers and sessions. Do not replace it with repeated path loads.

The C vtable has no execute slot although the higher-level model includes JIT
execution. The requested AOT bootstrap can be implemented first with honest
CompilerAot/ObjectEmit capabilities; claiming JIT support needs another ABI step.

`bootstrap_main.spl:235`, 396, 543 and
`bootstrap_native_output_args.spl:20` expose/project `--backend-plugin`.
`load_backend` chooses dynamic only when `has_plugin_path` is true. CLI
`--mode dynload` controls artifact/aspect packaging and is not evidence that a
backend provider was selected or called (`compile_targets.spl:262` documents
its separate incomplete automatic aspect-pack path).

## Smallest truthful integration scope

This cannot be completed by adding a DLL filename or enabling a flag.

1. Implement the Windows typed transport in its existing runtime owner using
   the already-admitted handle and Windows symbol APIs; preserve pinning,
   copied-buffer ownership, failure cleanup and diagnostics for single/batch.
2. Version a complete bounded request/MIR wire contract and a corresponding
   provider decoder. Preserve all backend-relevant module fields and numeric,
   layout, target, CPU/features and optimization semantics. Reject unsupported
   schema/version explicitly instead of truncating to functions.
3. Read and admit the real provider descriptor before session open; derive
   receipts from admitted actual metadata plus immutable binary identity.
   Require ABI/MIR/version/role/target/capability rejection before provider work.
4. Build real LLVM and Cranelift DLLs exporting the header contract. Reuse
   existing Pure-Simple backend logic via an explicit owned adapter, with only
   necessary FFI glue: LLVM `backend/llvm_codegen_adapter.spl` and Cranelift
   `backend/cranelift_codegen_adapter.spl`; preserve target context from
   `backend_plugin/builtin_adapter.spl`. Do not move compiler implementation to
   C/Rust or pass Simple heap graphs across the foreign allocator boundary.
5. Add immutable build manifests and bootstrap option propagation: one exact
   frontend hash must compile with either exact provider DLL, carrying their
   identity through Phase 2/3/4. Qualify the selected provider and fail if absent;
   no built-in fallback or static-symbol proof substitutes for this.

## Existing requirements and tests

Existing requirements are not new hypothetical scope:
`doc/02_requirements/feature/versioned_codegen_backend_plugin.md`, especially
REQ-001/002/006/007/008/009, already require common static/dynamic contract,
actual descriptor admission, no substitution and provenance. NFR-002 allows
20 ms warm dynamic admission; NFR-003 forbids scans/subprocesses in selection;
NFR-004 requires one retained provider session. Architecture/detail design at
the same stem already describes the ABI and ownership. Their status text is
partly stale relative to current consumer adapter implementation and must be
updated from actual evidence, not treated as completed implementation.

Existing coverage (not run by this audit):

- `test/01_unit/compiler/backend_plugin/backend_plugin_v1_abi_contract_test.shs`
  and `backend_plugin_v1_native_bridge_test.shs`: Unix C fixture lifecycle,
  malformed ABI/size, operation failures and release counts.
- `dynamic_loader_spec.spl`, `dynamic_provider_content_identity_spec.spl`,
  `dynamic_object_path_transport_spec.spl`: lease, identity and publication.
- `test/01_unit/compiler/driver/backend_plugin_cli_propagation_contract_test.shs`.
- `test/03_system/app/compiler/feature/versioned_codegen_backend_plugin_spec.spl`
  identifies itself as a source-contract spec, not real codegen-provider proof.

Required added evidence: Windows real provider load/export/descriptor rejection,
configuration and complete MIR roundtrip parity (statics/constants/types/layout),
actual linked and executed arithmetic/branch/call/array/layout/float programs,
wrong-provider/no-fallback tests, single/batch failure diagnostics, exactly-once
buffer/session/library cleanup, changed-provider cache miss and unchanged hit,
and full bootstrap with the same frontend and both provider identities. Pair
startup/request latency with peak and steady RSS; distinguish diagnostic runs
from canonical Phase 4 admission. Existing fixture PASS cannot close these gaps.

**Revalidated 2026-11-02: still plausible because OPEN (P1). Windows bridge invocation repaired and fixture-tested below;; no merged fix commit with a passing regression is cited in this doc.**

**Triage 2026-11-03 (grp03):** items 2-5 still open on origin/release/1.0.0 (no production provider DLL, request transport still drops config, foreign descriptor not admitted). They need real LLVM/Cranelift provider exports plus native Windows validation; not attempted in this triage pass.

## Update 2026-11-03 (fixlane): semantic descriptor admission in the C bridge

Item 3 (request transport) was already fixed: `backend_plugin_request_encode_v1` and
`bridge_request_decode` carry backend/target/CPU/features/optimization/MIR digest.
Item 4 is now implemented at the runtime bridge (`runtime_backend_plugin.c`,
`bridge_descriptor_admits`, status 110, checked in both the single-call and batch
open paths BEFORE `open_session`): the provider descriptor must advertise the requested
role bit (role n = bit n-1), a capability superset of `required_capabilities`, and
a `mir_abi_digest` equal to the request's. The provider `targets_wire` list is still
NOT matched (provider-defined wire format) and the Simple-side `load_dynamic_backend_v1`
still derives its receipt from the request (admission.spl not wired) -- remaining.
Items 2 (real LLVM/Cranelift provider DLLs) and 5 (full-module MIR transport) are NOT
addressed here and remain open under this id.

Fixture: `backend_plugin_v1_fixture.c` now advertises caps=10, digest `mir-config-v1`
and takes `-DSBP_DESCRIPTOR_{ROLES,CAPS,DIGEST}` overrides; both bridge scripts gained
three negative cases expecting status 110.

Verify (no MSVC, llvm-mingw clang):
```
CC=~/.simple/toolchains/llvm-mingw-*-ucrt-x86_64/bin/x86_64-w64-mingw32-clang.exe
$CC -std=c11 -shared -DSBP_REQUIRE_CONFIG=1 -I<abi> fixtures/backend_plugin_v1_fixture.c -o provider.dll
$CC -std=c11 -Isrc/runtime -I<abi> src/runtime/runtime_backend_plugin.c fixtures/backend_plugin_v1_bridge_host.c -o bridge.exe
bridge.exe provider.dll 0                      # PASS
# -DSBP_DESCRIPTOR_ROLES=1 | CAPS=2 | DIGEST='"mir-other"' -> bridge.exe <dll> 110   # PASS each
```
Executed 2026-11-03: all four plus the batch host PASS; `clang -fsyntax-only -Wall -Wextra -Werror` clean.

## Update 2026-12-01 (DSL plugin M6 slice): `targets_wire` matching in the C bridge

`bridge_descriptor_admits` now also matches the provider's `targets_wire` against
`request->target` (status 110 on no match). Canonical encoding, documented next to the
field in `simple_backend_plugin_v1.h` (struct layout unchanged): concatenated
`<decimal length>:<bytes>` entries (length 1..4096, no leading zero, no separators), as
published by the fixture (`4:host`) and `dynamic_aot_admitted_parity_spec.spl` (`6:x86_64`).
Entries: `*` any, `host` (only a request for `host`, mirroring
`backend_port.spl`; review of #13449 rejected matching the runtime build arch, which ignores the OS), an arch name (matches any triple of that arch, mirroring
`backend_target_list_supports_v1`), or a full triple (case-insensitive equality). Empty or
malformed lists fail closed. Divergence from the Simple predicate, stated not hidden: only
`amd64/x64 -> x86_64` and `arm64 -> aarch64` arch aliases are folded; other aliases
(`i386`, `riscv*`, macOS short names, `simpleos`) require an exact entry.

Producer census: `provider_portable_source_entry_v1.c` publishes the bare byte `*`
(not netstring); the bridge accepts exactly that one-byte form as a wildcard so portable
providers keep admitting. `provider_entry_v1.c` publishes an empty list but advertises no
roles, so it was already rejected by the role check (110) and is unchanged.

Tests: fixture takes `-DSBP_DESCRIPTOR_TARGETS=`; both bridge scripts gained unlisted /
empty / malformed (-> 110) and listed (-> admitted) cases. Items 2 (real provider DLLs) and
5 (full MIR transport) and the Simple-side descriptor transport remain open.

## Update 2026-12-02

- `load_dynamic_backend_v1` no longer synthesises a descriptor from the request.
  New runtime op `spl_backend_plugin_describe_v1` (`runtime_backend_plugin.c`;
  SBH1 handle or path, envelope result_kind 5) returns the provider's real id,
  version, build, MIR ABI digest, roles, capabilities and raw `targets_wire`.
  `transport.spl` decodes it (`backend_plugin_describe_decode_v1`, target rules
  mirroring C `bridge_targets_admit`) and `loader.spl` runs the common
  `admit_backend_plugin_descriptor` before any session exists; attestation stays
  bridge-projected. Wrong-target requests now fail with `BACKEND_PLUGIN_TARGET`.
- Specs `dynamic_loader_spec` / `dynamic_aot_admitted_parity_spec` no longer use
  `gcc` or a hardcoded `C:/msys64` shell (`test_kind_c_compiler`,
  `resolve_shell_argv`); the stale `begin_admitted_call()` count oracle is fixed.
- Real-descriptor probing is now enabled by default (`SIMPLE_BACKEND_PLUGIN_DESCRIBE=0`
  opts out to the bridge-projected descriptor), following seed registration of
  `spl_backend_plugin_describe_v1`; `dynamic_real_descriptor_spec.spl` is active
  (no longer `@tag:in-development`).
- Resolved 2026-12-02 in `#13811`: `spl_backend_plugin_run_v1` (`wsffi.rs`) now supports Windows (`#[cfg(any(unix, windows))]`) and `_dynlib_lifetime_gate_v1` (`dynlib_lifetime_owner_v1.spl`) was repaired. On the rebuilt Windows seed (`845c6d58184`), `wsffi` (12/12 on clean `PATH`), `dynamic_real_descriptor_spec.spl` (2/2), `dynamic_aot_admitted_parity_spec.spl` (3/3), and `dynamic_loader_spec.spl` (7/7 with `SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1`) all pass. Production codegen providers (items 2–5 above) remain open.

## Update 2026-12-18 (lane A6): Simple-side admission wiring, full-MIR AOT transport, and LLVM/Cranelift portable object providers

Implemented in commit `0862213b7b07abd3691cb3831125e684af0be15a` (verified on `linux_aarch64` + `x86_64-windows-gnu` clang syntax check; native Windows DLL execution remains pending under `todo:1292`):

1. **Simple-side `targets_wire` & descriptor admission (`admission.spl`, `loader.spl`, `__init__.spl`):**
   - Added `admit_dynamic_backend_descriptor_wire_v1` in `src/compiler/70.backend/backend_plugin/admission.spl` using `backend_plugin_targets_admit_v1` and `admit_backend_plugin`.
   - Routed `dynamic_backend_descriptor_v1` and `load_dynamic_backend_v1` in `src/compiler/70.backend/backend_plugin/loader.spl` through `admission.spl` so both built-in and dynamic providers share the single 70.backend admission boundary.
2. **Full MIR transport for dynamic AOT requests (`driver_backend_plugin_selection.spl`, `transport.spl`):**
   - Updated `driver_aot_backend_plugin_request_v1` to select `PORTABLE_MIR_ABI_DIGEST_V1` (`simple-portable-mir-sdn-v1`) whenever `plugin_path != ""` (while preserving `BUILTIN_MIR_ABI_DIGEST_V1` for built-in requests), so dynamic `--backend-plugin` invocations transmit full `MirModule` semantics (functions, statics, constants, types, layout traces, attr sites, initializer plan, xray flag) via `portable_mir_module_encode_v1`.
   - Updated `backend_plugin_mir_wire_payload_v1` to fail closed on an empty `mir_abi_digest`.
3. **Production LLVM/Cranelift portable object provider ABI, entrypoints, and shared-link recipe:**
   - Added `src/compiler/70.backend/backend_plugin/abi/provider_portable_object_entry_v1.c` (plus `SIMPLE_BACKEND_RESULT_OBJECT_V1` and `SIMPLE_BACKEND_OBJECT_RESULT_MAX_BYTES_V1` in `simple_backend_plugin_v1.h`), exporting `simple_backend_plugin_v1` for `CompilerAot` + `ObjectEmit` + `simple-portable-mir-sdn-v1` + `targets_wire` admission + SBQ1 session config forwarding.
   - Added `src/compiler/70.backend/backend_plugin/portable_object_callback_v1.spl` and `LlvmCodegenAdapter.retained_config` in `src/compiler/70.backend/backend/llvm_codegen_adapter.spl`.
   - Added `src/plugins/backend_llvm/provider_entry.spl` and `src/plugins/backend_cranelift/provider_entry.spl` exporting `simple_portable_object_emit_v1`.
   - Updated `src/compiler/80.driver/driver_source_provider_shared_link_v1.spl` (`driver_object_provider_backend_v1`) so `--emit-shared --entry src/plugins/backend_{llvm,cranelift}/provider_entry.spl` compiles and links `provider_portable_object_entry_v1.c`.

Linux verification (`linux_aarch64`, `0862213b7b07abd3691cb3831125e684af0be15a`):
- `clang -fsyntax-only -std=c11 -Wall -Wextra -Werror` on Linux host AND `--target=x86_64-windows-gnu` (llvm-mingw sysroot): PASS for `runtime_backend_plugin.c`, `provider_entry_v1.c`, `provider_portable_source_entry_v1.c`, `provider_portable_object_entry_v1.c`.
- `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_abi_contract_test.shs`: PASS.
- `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_native_bridge_test.shs`: PASS.
- `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_portable_object_abi_test.shs`: PASS.
- `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl`: 5/5 PASS.
- `test/01_unit/compiler/driver/versioned_backend_plugin_selection_spec.spl`: 15/15 PASS.
- `test/01_unit/app/build/provider_shim_spec.spl`: 4/4 PASS.
- `test/01_unit/compiler/backend_plugin/`: 23/25 files PASS (138/140; 2 pre-existing unrelated failures in `collection_run_context_spec.spl` and `kpf_worker/worker_placement_parity_spec.spl`).

Remaining Windows acceptance (`todo:1292`):
- Native Windows build of `libbackend_llvm-<triple>-v1.dll` and `libbackend_cranelift-<triple>-v1.dll` via `--emit-shared` and Windows execution of same-frontend LLVM vs Cranelift compilation + `backend_plugin_v1_windows_bridge_test.shs` / provider DLL object verification without fallback.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `backend_plugin_v1_windows_bridge_test.shs` PASS (`rc=0`); `dynamic_real_descriptor_spec.spl` and `portable_object_provider_wiring_spec.spl` time out at 150s under `rc.71`. Remains `verification_pending` (`todo:1292`).


## 2026-12-19 Windows x86_64 Verification & Fixes (lane-w1, `e144ee68c263`)

- Fixed Windows MSVC `clang-cl` flags (`/TC /std:c11 /O2 /c ... /Fo...`), `byte_len()`/`slice(...)` non-ASCII basename classification (`driver_c_compiler_kind_v1` failing closed on `cl.exe`), and stdout+stderr error diagnostics in `src/compiler/80.driver/driver_source_provider_shared_link_v1.spl`, plus Windows `CreateProcessW` quote-safe `-DSIMPLE_PORTABLE_PROVIDER_BACKEND_NAME` stringification (`SBP_STR_V1`) in `provider_portable_{object,source}_entry_v1.c` (direct `clang-cl.exe` + `clang.exe` compile clean, 0 warnings).
- Enabled Windows `.dll` testing in `test/01_unit/compiler/backend_plugin/backend_plugin_v1_portable_object_abi_test.shs` (`PASS`, `rc=0`) and `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl` (`6/6 PASS` on fresh W0 seed `ffa048e1...`).
- Re-verified on Windows `x86_64`: `backend_plugin_v1_windows_bridge_test.shs` (`PASS`, `rc=0`), `dynamic_aot_admitted_parity_spec.spl` (`3/3 PASS`), `versioned_backend_plugin_selection_spec.spl` (`15/15 PASS`), `provider_shim_spec.spl` (`4/4 PASS`), `dynamic_real_descriptor_spec.spl` (`2/2 PASS`), and `dynamic_loader_spec.spl` (`7/7 PASS`).
- Remains `verification_pending` per `blk_w2_prod_dll_todo1292` (`todo:1292`): rebuilt pure-Simple `simple.exe` (`--emit-shared`) is not yet available from W0 to build and execute production `backend_llvm.dll` / `backend_cranelift.dll` on Windows.

## 2026-12-19 — Windows Goal W3a Re-verification & ARMv7 Guard (`8ad84d0dfc6`)

- Hardened `portable_object_llvm_config_v1` in `src/compiler/70.backend/backend_plugin/portable_object_callback_v1.spl` to include `+thumb-mode` for Windows ARMv7 COFF.
- Re-verified on Windows `x86_64`: `backend_plugin_v1_windows_bridge_test.shs` (`PASS`, `rc=0`), `backend_plugin_v1_portable_object_abi_test.shs` (`PASS`, `rc=0`), `clang-cl /TC /std:c11 /O2` on `provider_portable_object_entry_v1.c` (`rc=0`), `versioned_backend_plugin_selection_spec.spl` (`15/15 PASS`), `dynamic_real_descriptor_spec.spl` (`2/2 PASS`), `dynamic_aot_admitted_parity_spec.spl` (`3/3 PASS`), `dynamic_loader_spec.spl` (`7/7 PASS` with `SIMPLE_LLVM_MINGW_ROOT`), and `provider_shim_spec.spl` (`4/4 PASS`). `portable_object_provider_wiring_spec.spl` passed `5/6` (`loads and runs a compiled portable object provider library with full MIR transport` returned status `105` on the older Dec 10 Rust seed `3643a5c531ad` predating `226d692de3e` SBQ1 decoding).
- Remains `verification_pending` under `blk_w2_prod_dll_todo1292` awaiting a rebuilt pure-Simple `simple.exe` (`--emit-shared` with 2026-12-18/19 wiring). Evidence: `doc/08_tracking/evidence/goal_win_w3a_cross_plugins_2026-12-19.md`.

## 2026-12-23 — Wave 5A Lane 5A-2 Pre-Verification (`dff7a290964297e951e5981a53177bb9a0c3ef4c`)

- Re-verified `backend_plugin_v1_windows_bridge_test.shs` (`PASS`, `rc=0`) and `backend_plugin_v1_portable_object_abi_test.shs` (`PASS`, `rc=0`).
- Ran interpreter specs on `SEED` (`f9e2a738...`, `--mode=interpreter`, `stage=seed`, since slim-core `P3A` lacks `simple_test_runner.exe`): `dynamic_aot_admitted_parity_spec.spl` `3/3 PASS`, `portable_object_provider_wiring_spec.spl` `5/6 PASS` (`status 105` on Dec 10 Rust seed predating `226d692de3e` SBQ1 decoding).
- Normalized all 6 `route_ref` groups (`win_native_c`, `win_interp`, `linux_native_c`, `linux_interp`). Kept `verification_pending` for Wave `5C-2` `P4` DLL build (`todo:1292`). Evidence: `doc/08_tracking/evidence/wave5a_lane2_2026-12-23.md`.
