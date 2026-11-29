# Missing Phase4 inventory: source-backed proposal

Source revision inspected: additional lane plus dedicated producer base77c2. No native checks performed for this proposal.

## Distinct TRACE32 application wrapper

Entry: src/app/t32_mcp_server/main.spl. Its actual main is a finite readiness/version/options CLI; it does not instantiate MCP transport or call mcp_serve. It must remain distinct from examples/10_tooling/trace32_tools/t32_mcp/main.spl.

Proposed selector: t32_mcp_server. Build with the same admitted producer, source roots, explicit target, core-c-bootstrap runtime, isolated absolute cache, resource gates, native-exit receipts and post-build SHA guard as existing additional tool rows.

Acceptance profile: readiness-wrapper only. Execute --log-mode=json and check command=t32-mcp-server,status=ready,server=TRACE32 MCP Server,version=0.1.0,frontend=full; execute --frontend cold with JSON and require cold; execute --log-mode=json --version and require actual version. Negative cases --unknown and --log-mode=noisy require ordinary exit1 and actual error; crashes/timeouts do not count. Existing authority: test/02_integration/app/t32_mcp_server_log_modes_spec.spl. No MCP protocol/session/hardware claim is justified by this entry's source.

## MCPGDB real native bundle

Entry: src/app/mcpgdb/main.spl; calls mcp_serve only after mcpgdb_bundle_validate_v1(false). Ready JSON/help return before this gate, so cannot serve as bundle acceptance.

Manifest owner: src/app/mcpgdb/native_runners_v1.spl mcpgdb_bundle_prepare_v1 / mcpgdb_bundle_validate_v1. One strict SDN table mcpgdb_native_bundle_v1, exact columns role,path,sha256,target,abi,root;14..128 rows, unique roles/paths. All required roles below are real pinned artifacts, not placeholders. Target/ABI/root must match context, private root is mandatory; server and runner EXEs must bind actual running image descriptor identity. Original files and manifest are revalidated; declaration-only manifest success is insufficient.

| Required role | Actual artifact/source |
|---|---|
| server | native src/app/mcpgdb/main.spl executable |
| producer | exact qualified self-hosted P3+ executable used for six builds |
| runtime_input | actual matched runtime authority input used by those builds |
| gdb | real native pinned GDB executable, with required dependent DLLs |
| runner_debug | native src/app/mcpgdb/debug_runner.spl executable |
| runner_exec | native src/app/mcpgdb/debug_exec_runner.spl executable |
| runner_session | native src/app/mcpgdb/debug_session_runner.spl executable |
| runner_state | native src/app/mcpgdb/debug_state_runner.spl executable |
| runner_clangd | native src/app/mcpgdb/clangd_runner.spl executable |
| entry_debug | original debug_runner.spl file |
| entry_exec | original debug_exec_runner.spl file |
| entry_session | original debug_session_runner.spl file |
| entry_state | original debug_state_runner.spl file |
| entry_clangd | original clangd_runner.spl file |

Optional required dependencies are added as unique dll_* roles. Existing LLVM-MinGW installation must not be assumed to include GDB. GDB provider installation/source+hash needs its own authority; no provider stand-in or seed.

Proposed new orchestration owner: scripts/check/build-phase4-mcpgdb-bundle.shs (not currently implemented/found by scoped search). It should accept explicit qualified compiler/target/private root/runtime input/GDB path, compile all six entries using the workflow's existing normal native-build argv and independent absolute caches, record actual producer/runtime/entry/executable/DLL hashes, emit manifest only after all succeed, then invoke a Python wire checker against actual bundled server. Workflow selector mcpgdb routes to this bundle owner, not ordinary one-executable acceptance.

Required environment: MCPGDB_NATIVE_MANIFEST, MCPGDB_NATIVE_MANIFEST_SHA256, MCPGDB_PRIVATE_ROOT, MCPGDB_NATIVE_TARGET, MCPGDB_NATIVE_ABI, MCPGDB_NATIVE_ROOT. Values point to actual immutable artifact paths and private request/state directory.

Offline acceptance: actual MCP initialize and tools/list with required tool catalogue; workspace_status and debug_session_list require successful structured outcomes; debug_backend_probe must run real admitted GDB MI2 and require token replies1^done,2^done,3^exit, GNU GDB version text, EOF, observed native exit0 and successful cleanup. Owner gdb_mi_probe_v1.spl bounds200x25ms and1MiB, never attaches/starts an inferior. Validate missing/corrupt manifest and changed pinned bytes fail closed as separate negative checks. Preserve real stdout/stderr/exits; no help-only verdict.

Windows limitation: main.spl run_runner_content explicitly rejects resident clangd_* provider as unimplemented. Windows debugger workspace/session operations use windows_gdb_v1 resident owner; external native runner entries are still mandatory manifest members. Profile can admit the tested offline protocol/GDB scope only; full debugger/clangd/hardware coverage stays separate. There is no basis to claim full MCPGDB PASS from backend probe alone.

## Candidate implementation and gates

The isolated candidate adds a build-phase4-mcpgdb-bundle.py owner and two explicit checker profiles. GDB and each supplied DLL require exact SHA pins; no GDB discovery/download is implemented. The builder uses the existing bounded Windows Job/POSIX process-group collectors, separate per-entry native and runtime object caches, and snapshots the actual emitted runtime-cache files. Runtime evidence is deliberately provisional: bounded owned source pool, selection owner, target CC identity, actual argv and unchanged pre/post source bytes; external headers and final selected archive admission are not implied. Formal P3+ producer qualification remains the caller prerequisite, and full CLI gates remain separate.

Source review is clean. Sixteen new pure checker/bundle-boundary fixtures passed once (0.057 seconds), and all four owned Python files passed AST syntax checks. No native compiler/GDB execution or product acceptance is implied. Workflow wiring/provisioning is not yet implemented. The existing backend probe already routes through runner_exec to the real MI owner after strict bundle validation; no routing source change is required. Windows clangd provider is explicitly unsupported.

## New concrete source defects and review status

The recipe base is28f09071a16c2151a689966b5db8858bef30fd4a. The backend probe is already wired: main.spl199 chooses DEBUG_EXEC_RUNNER_SOURCE; debug_exec_runner.spl135 calls the existing MI owner before the Windows unsupported branch140. The proposed main shortcut was withdrawn and main is unchanged. Central claim mcpgdb_native_backend_probe_unwired_2026_11_30 was based on an incomplete call-chain trace and was canonically released and marked invalid with history preserved; no routing fix or native PASS is claimed.

A distinct private-state inconsistency remains unfixed: state.spl155 writes under MCPGDB_PRIVATE_ROOT, while state_loader.spl23 reads /tmp/mcpgdb_state_<cwd>.txt. Linux runners may read stale shared state and cannot roundtrip their private writes. The fresh-workspace/session assertions must not be weakened to conceal this. Windows resident clangd remains explicitly unsupported.

Independent source review findings are being resolved before tests: bind both CC selectors to the actual target executable; bind complete consumed compiler/app/lib/selected-composition tracked source inputs plus owned runtime pool before/after; force no-stub, target ABI and checkout SIMPLE_LIB; inspect static Windows GDB import closure with a pinned readobj and explicit dependency pins, accepting only System32/API-set OS contracts otherwise. GDB/runtime acceptance uses private-GDB plus System32 PATH only on Windows. This proves the bounded static import and executed MI scope, not arbitrary dynamically loaded modules or full debugger coverage. Explicit GDB inputs remain required; the official pinned MSYS2 GDB18.1-3 package SHA is8c8616dd4dbb2573d598b5bd6ec68387c15fd6e729ea44556bb20e60d3712461, and no dependency installer has been implemented here.

Focused checker command: `python -m unittest discover -s scripts/check -p test_phase4_missing_inventory_acceptance.py -v`. The fixtures use explicit in-memory wire/process doubles and temporary input bytes; none runs a compiler, GDB, source wrapper, or product executable. All actual native bundle/producer/dependency and runtime archive admission remains UNRUN. The source-backed declared catalogue was compared statically once:38required names match38registrations.
