# MCPGDB detail design

Status: source-backed native acquisition and bounded offline acceptance
contract. Native bundle, producer/runtime admission, persistent debugger and
clangd qualification remain separate; authored/checker evidence is not a
native product verdict.

## Frontend and platform owners

`src/app/mcpgdb/main.spl` is the canonical application entry. Normal native
server startup validates its invocation-scoped bundle before serving MCP;
help/readiness output returns earlier and cannot prove that gate.

The server owns lightweight registry/workspace/session routing. Its strict
manifest also requires family runner executables and their original entry
files. POSIX retains its existing process-based runner paths. Windows debugger
operations use the resident native pipe owner described in the
[resident GDB architecture](../../../04_architecture/mcpgdb_windows_resident_gdb_v1.md).
Windows resident clangd is explicitly unsupported; a bundled clangd runner is
not evidence that this capability works.

POSIX state serialization has an open private-root inconsistency:
`state.spl` writes under `MCPGDB_PRIVATE_ROOT`, while `state_loader.spl` reads a
cwd-derived `/tmp` path. Preserve that limitation and do not replace a real
state roundtrip with fresh-empty-state assertions.

## Six-entry acquisition boundary

`scripts/check/build-phase4-mcpgdb-bundle.py` builds these actual entries under
`src/app/mcpgdb/` with one explicitly pinned qualified P3+ producer:

| Role | Entry |
|---|---|
| server | main.spl |
| runner_debug | debug_runner.spl |
| runner_exec | debug_exec_runner.spl |
| runner_session | debug_session_runner.spl |
| runner_state | debug_state_runner.spl |
| runner_clangd | clangd_runner.spl |

Each role has independent native/frontend/HIR/runtime-object cache roots and
temporary outputs. Builds preserve their failures independently; the manifest
is emitted only after every required role succeeds. Producer, target compiler,
consumed source/materialization, source entry and output identities are checked
before/after. No source exclusion, ambient compiler selection or seed fallback
supplies a missing entry.

The `mcpgdb_native_bundle_v1` SDN table binds role,path,sha256,target,abi,root
with14..128 rows and unique roles/paths. Required records include server, all
five runners and original runner sources, producer, runtime_input, GDB and
required dependencies. Actual running server/runner image identity and target,
ABI and private-root consistency remain the runtime manifest owner's checks.

`runtime-input.sdn` records the bounded consumed tracked/physical SPL inputs,
owned runtime source pool/selection owner, target C compiler, actual build argv
and observed runtime-cache files. This is provisional runtime-input provenance,
not final selected-runtime-archive admission or complete external-header proof.

## GDB dependency and protocol boundary

The separate provider capture freezes signed native UCRT GDB18.1 dependencies
and the complete private prefix, including required Python/GDB data. Acquisition
requires exact successful provider run, immutable artifact ID/name, source,
provider manifest SHA256 and full-tree SHA256. Reuse verifies both Actions
lineage and actual extracted content. No differently named artifact or system
GDB can substitute for missing pins.

Pinned readobj inspects the static Windows GDB import closure. Explicitly
classified Windows System32/API-set dependencies remain OS contracts; this is
not proof of every dynamically loaded module. Native children use the private
provider environment rather than ambient Python/GDB configuration.

Offline acceptance talks to the actual bundled server: initialize/tools-list,
the required catalogue, fresh workspace/session outcomes, an explicit backend
probe and EOF. The backend probe must execute the existing GDB MI owner and
retain token replies1^done,2^done,3^exit, GNU GDB version console output
before the first result and configuration console output before the second,
actual native exit0 and owned-process cleanup. Delivery, drain and exit share
a nondecreasing monotonic five-second deadline with a bounded poll count.
The fixed ASCII commands use bounded partial stdin writes, and transcript
limits apply to bytes, not Unicode character counts. It does not attach or start an inferior. Ordinary errors,
timeouts and unknown status are distinct failures, not substitute success.

This scope does not qualify persistent debugging, POSIX state roundtrips,
Windows clangd, TRACE32/serial hardware, general tests or release. The existing
`test/03_system/app/compiler/feature/mcpgdb_spec.spl` and its manual cover
catalogue/rule functions; they are not a six-binary native MI lifecycle receipt.
See [NFRs](../../../02_requirements/nfr/mcpgdb.md) and the
[Phase4 inventory plan](../../../03_plan/phase4_missing_native_inventory_2026-11-30.md).
