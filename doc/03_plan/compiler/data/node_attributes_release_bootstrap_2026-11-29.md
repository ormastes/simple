# Node attributes, async immutable views, and P3/P4 release work

Date: 2026-11-29. Status: in progress; no compiler or bootstrap admission claimed.
<!-- codex-architecture -->

## Scope and source authority

User-selected scope: complete the node-attribute and async-immutable design from
[the consolidated specification](../../../05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md),
update existing documents, and complete P3 through P4 using SHS orchestration,
host-backend static linkage, other backends as dynamic libraries, and P3 debug/XRay.
The full specification's REQ-001–023, NFR-001–019 and acceptance inventory remain
obligations; importing this document does not satisfy implementation or execution.

Fetched release baseline: `71130c5e088` on `origin/release/1.0.0`.
Owned branch: `work/node-attrs-p3-p4-20261129` in
`C:/dev/wt/node-attrs-p3-p4-20261129`. Preserve the shared checkout's unrelated
changes, active worktrees, live producers and caches. Land reviewed changes by PR
against `release/1.0.0`; do not publish tags as part of this authorization.

## Evidence and required reconciliation

- The existing architecture and V2 design identify `compiler.common.data` as
  the canonical schema owner. Extend its V2 contracts rather than implementing
  a second NodeSchema resolver. Preserve frozen V1 identities and codecs.
- The supplied file's tree-wide canonical-name rule agrees with V2's documented
  V1 reconciliation. Preserve that selected rule; incompatible fields require
  distinct canonical names or separate schemas, not silent per-view overloading.
- Resolve retry semantics explicitly: a failed attempt remains terminal for its
  attached waiters; a new attempt requires owner authority and a fresh identity.
  Later live reads resolve the current owner-selected attempt as specified in §24.1.
- Implement the exported callable readiness contract in §24.1 across module, generic and trait boundaries.
- Numerical performance budgets remain unapproved; structural fast-path checks
  and measured baselines are required, with no invented performance PASS.

## Bootstrap findings

Recent release commits `d6a60ad2d8e` and `d5072254212` add the unified
`scripts/bootstrap/build-phase3-phase4.shs`. It exposes P3a/P3b and P4a/P4b,
host-static P3, debug spy policy, P4 debug-before-release gating, dynamic backend
selection and a dynload option. Windows x86_64 with LLVM is listed as spy-capable;
this is dispatch policy, not proof of actual instrumentation/capture.

At inspection, PID 52296 was compiling CLI MIR shard 9/10 from
`C:/dev/p3_goal_20261116/stage3_from_s2/simple_stage3_srfix5.exe`, with writable
cache under `phase4_from_p3/groups_cli/cache`. Do not restart or write that cache.
Revalidate process identity before any continuation. Existing component status
reports compiler/std archives and provider/SIMD/C backend DLLs; these are not
full CLI, Hello, XRay, test-suite, or final linkage admission receipts.

## Execution plan and completion evidence

| Step | Work | Required evidence |
|---|---|---|
| 1 | Import design, reconcile V2 ownership, update existing requirement/design/test-plan links | Consistent authoritative docs; concrete readiness/retry contracts; no overwritten history |
| 2 | Audit current managed-place/init/readonly source and tests against every requirement | Exact implementation/test mapping, missing cases explicitly recorded |
| 3 | Inspect unified SHS changes and run bounded orchestration checks | Real command flags, host-static/nonhost-dynamic split, P4a failure blocks P4b |
| 4 | Identify highest eligible immutable P3 producer | Binary/source/runtime/toolchain identities and successful Hello compile/run receipt |
| 5 | Complete P3 debug/XRay and P4 debug then release using isolated outputs | Actual trace capture; full CLI; dynamic loader and link/import evidence; Hello output |
| 6 | Complete selected implementation and documentation gaps | Executed source-matched tests, failure/lifetime cases, required compiler/MCP checks and performance evidence |
| 7 | Review and merge owned changes | Exact-head review, addressed findings, passing applicable gates, merged release-target PR |

Use the existing build policy and memory admission; do not start a competing
heavy build while the live campaign's ownership/resource needs are unresolved.
Preserve compatible stopped caches and bind reuse to exact inputs. Fixture tests
and dry runs cannot admit native P3/P4, and artifact existence is not execution.

Merge owner and final reviewer: primary Codex session. Sidecar lanes: N/A initially;
delegate independent diagnosed failures only with private source/cache ownership.

## Current source inventory follow-up

The source inspection also finds `data_schema_contracts_v3.spl`,
`data_schema_resolver_v3.spl` and `data_schema_sdn_v3.spl` in the same common data
owner. V3 binds `DataSemanticTypeIdentityV1` and reuses V2 property/view contracts;
new rich-type work must preserve both frozen V1 and V2, and reuse V3 rather than
limiting new exact-type semantics to the historical V2 nominal representation.

`async_init_registry_v1.spl` already supplies epoch fencing and phase-cell
transitions. Its public producer/declared types and published values are text,
and its key is formatted text. This is useful existing contract code, not proof
of exact typed runtime values, cross-boundary readiness, pending-only native
allocation, or numeric-ID hot access. Audit its consumers before replacing or
extending it; do not duplicate its lifecycle state machine.

The HIR pass `required_field_init_v1.spl` already checks constructor omissions,
unsupported async bindings and direct reads from locally constructed values.
It counts imported constructors as unjudged because the imported layout does
not preserve default information. Complete the interface contract through the
existing import surface. Preserve the effective export, default presence,
requiredness and async eligibility for each managed field, along with exact
schema and field identity. A consumer of a legacy interface without these
facts must require an updated interface or an owner-provided checked
constructor. Never infer proof from the missing metadata. Extend
`required_field_init_v1_spec.spl` with an imported type that has a valid
default and a separate imported type with a missing required field. Cover a
consumer loaded from the cached interface as well.

## Native bootstrap qualification

The release SHS runner runs Hello with P4a. Its P4b success marker follows
build and signing. Run the Hello fixture with the finished P4b release CLI as
an additional qualification step. Record the input fixture, producer and
emitted executable hashes, both exit statuses, and stdout. Use the final
release DLLs to exercise at least one selected provider through the loader,
with a missing-provider negative case. Save the link inputs and PE imports
to establish that the host backend is linked into the CLI and that selected
non-host backends are supplied by their DLLs.

The initial Windows C backend DLL loaded through the OS but lacked the compiler
loader's `simple_backend_plugin_v1` export. The generic ABI shim supplied the
symbol without compile roles. The release now has provider entry sources for C,
CUDA, HIP, Lean, Lua, OpenCL, VHDL, Vulkan and Wasm. Phase 4 still needs to build
those DLLs with the qualified Phase 3b compiler and exercise each backend through
the native loader. Keep the legacy DLL as a negative case for the missing ABI
entry. [Provider wiring](https://github.com/ormastes/simple/pull/12781)

For P3, require capture from the actual debug compiler on a known compilation
path. Record the executable hash, capture provider and a nonzero set of
expected events. The Windows DLL trace fixture can separately qualify a
provider DLL. The follow-up at
[PR #12576](https://github.com/ormastes/simple/pull/12576) changes the Windows
EXE/DLL XRay ABI, so record whether the selected build contains its reviewed
revision before interpreting capture failures.

## Windows x64 bootstrap evidence

The provisional RC.68 host-static build selected 1,675 sources, including the
hosted provider loader. The selection excluded plugin implementation files and
bare-metal port I/O. Source revision
`8a8454583e83b087ed84d6bbc24cc708b86cc27b` was paired with producer SHA-256
`35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f`.
The MIR worker exited with `0xC0000005` before claiming a module. The log
recorded 409 parsed or cached files and a measured worker peak commit of
11,737,668 KiB. The build emitted no executable for XRay or Hello qualification.
The saved log SHA-256 is
`29050aeb00ae6493ceb37f8b8fdf763e8076d8e8053b400319fff7c867c8e5e3`.

An earlier RC.68 worker minidump reports `0xC0000374` in the Windows heap
allocator during `calloc(1, 32)`. The available dump belongs to that earlier
process. The last source reported by the later worker,
`src/compiler/80.driver/perf/compiler_work_counters.spl`, reached SMF
packaging when compiled by itself. Packaging then rejected the host COFF
object because the SMF route requires ELF. The standalone result leaves the
multi-file worker failure open.

The final local retry selected streaming surfaces and an enforced 16 GiB
process-tree cap. Compiler startup reported 17,772 MiB of headroom against its
24,576 MiB reserve and exited with status 3 before compiling. The reserve and
earlier cache were preserved. The hosted run supplies the remaining evidence
for the Windows producer route.

The hosted Windows rung-1 job from the loader-fix branch reached native
linking and reported only the missing `data_read_le_v1` symbol. The release
already includes the decoder fix in `f05771221e9`. The Windows rung-1 run
on `0aa0b74577bfd51f17b0a0787c80e0fda8b4880b` passed native linking and
Hello execution, then uploaded artifact `15316750124` with publishing disabled.
The downloaded Phase 1 executable SHA-256 is
`4c91e82714c0c54676303f288e54849d98bd45db69085d23f7914947e00808db`.
The current release has compiler changes after this revision. Use the matching
checkout for the Phase 2 handoff. Phase 3 XRay and the Phase 4 DLL layout remain
qualification requirements.
[Loader-fix job](https://github.com/ormastes/simple/actions/runs/46266219247/job/141356671281)
[Release verification run](https://github.com/ormastes/simple/actions/runs/46271894625)

For the local Phase 2 handoff, the matching checkout required four tracked
Trace32 source aliases to be materialized as Windows directory symlinks. The
resolver reached its Hello probe after that repair. The probe's file worker
reported one claimed unit and blocked linking because it could not be reaped.
The retry uses the ladder's whole-program setting for that one-file probe.
Native compilation then reported the missing tracked Counterpart SDK header.
Restoring that header in the pinned sparse checkout let the probe link and
execute. The resolver admitted the parent for the full Phase 2 build. Phase 2
qualification requires a linked successor and its own Hello execution receipt.

The Windows provider validation run uses commit
`f87df1da9dac6d10ad4f20ede3fa160275ba2dfc`, which includes the HIP provider.
The subsequent VHDL change `6949ca75cc7` adds full-catalog DLL compilation and
returns the strict HWIR provenance for host verification. The public API guard
passed for the VHDL change. Both provider changes still require runtime DLL
admission evidence from the native Phase 4 build.
[Provider validation run](https://github.com/ormastes/simple/actions/runs/46281577734)

### Windows Phase 2 failure evidence

The provider branch at `6949ca75cc7167afdaf8e1bcab40a3ce3b0df1d6`
passed the hosted Windows Phase 1 job. Its Phase 2 attempt failed on the LLVM
IR file for `lib.common.io.types` and reported that a file worker could not
be reaped. Diagnostic artifact `15323477373` records `admission: none`.
Its `evidence/step.log` SHA-256 is
`75a69f27558046e99a5b06a9bec65fbb6214590010c798d7f12cb1894c1323b4`.
[Provider rung 2 job](https://github.com/ormastes/simple/actions/runs/46286169703/job/141444194648)

The writer diagnostic branch at `3cc3ec73691f12b56aafcb878774a048f3a1132a`
reached the same module. The positional write returned the expected 26,651
bytes and the next file-size lookup returned `-1` on the reused IR path.
Diagnostic artifact `15322944065` contains the failure, with
`evidence/step.log` SHA-256
`916850655c76c6e0c9ce44c239e9187074163a4c56bed8c93f8ac028b4ebf8cb`.
[Writer diagnostic job](https://github.com/ormastes/simple/actions/runs/46289828399/job/141439819163)

A local native Windows probe reproduced reuse of a process handle after a
terminal wait had closed it. A subsequent liveness check treated the reused
handle as running. The combined candidate at `be1cd6769a070cd8fa3a829849aadd3ae14ca7ae`
uses the terminal wait result before reclaiming the worker's MIR export.
The private LLVM staging candidate at `7e83f12d1fc63abe8c518eb9e93ab797d6770769`
also gives each Windows bootstrap compilation a fresh IR and object path.
[Combined validation](https://github.com/ormastes/simple/actions/runs/46291539280)
[Private staging validation](https://github.com/ormastes/simple/actions/runs/46297490793)

Both runs were cancelled at their Windows job time limit. The combined
candidate still reported size `-1` on reused LLVM IR paths after writing
71,283 bytes for `compiler.frontend.core.interpreter.env` and 96,218 bytes for
`compiler.frontend.core.interpreter.eval_units`. Diagnostic artifact
`15335613966` contains `evidence/step.log` with SHA-256
`d71577ec28e5fdbb7e4dab19256fdbac1af619a3e5ca9f49a46297dfb0f78f09`.
[Combined Windows rung 2 job](https://github.com/ormastes/simple/actions/runs/46291539280/job/141449066051)

The private staging job admitted one serial file worker on the hosted
runner. Diagnostic artifact `15338488881` retained 595 passing HIR receipts,
595 passing MIR receipts, 536 object files, and zero failed terminal receipts.
Its `evidence/step.log` SHA-256 is
`e98970113cc2616417436f3f5e915e2de12dc605d0051ba5e2e7f8d23cedfcba`.
The job ended before linking a Phase 2 executable. The object worker
environment cleared `SIMPLE_BOOTSTRAP`. The Windows private staging route
requires that flag, so the receipts cover the existing staging path. Fable blocked the private-staging candidate after
finding a release-base conflict and a regression in the retained object
contract. [Private staging Windows rung 2 job](https://github.com/ormastes/simple/actions/runs/46297490793/job/141466042941) · [Fable review on PR #12963](https://github.com/ormastes/simple/pull/12963)

A local C provider probe used the Phase 1 artifact from the provider branch
at `f87df1da9dac6d10ad4f20ede3fa160275ba2dfc`. The compiler SHA-256 was
`21fda6f0a840e680066383af4026a7f17cd923e78157f4270aab2587d18ac4f7`.
With a 12 GiB process-tree RSS cap, the worker profile rejected the inherited
environment and lowering continued serially. The build hit its 1,200-second
timeout with exit `124` before linking a DLL. The build log SHA-256 is
`912e2bd833e7f5bf888a227874615f73fc10440efcb96f7cadab66139a9132e3`.

### LLVM writer repair and qualification

The checked writer landed in `59bac116281`. That change removed the local
`bootstrap_io` declaration from `compile_ir_to_object_path`, leaving three
uses in argument and optimization selection. Both the native Windows rung 1
and the MinGW Stage 2 build failed to compile that function. [Native Windows rung 1](https://github.com/ormastes/simple/actions/runs/46353262997/job/141631392146) · [MinGW Stage 2](https://github.com/ormastes/simple/actions/runs/46340784884/job/141605597351)

PR #12995 restores the binding and merged as
`93128620c5a688a96375f83261450888183cf201`. The focused Windows Cranelift reproduction
compiled the patched module and emitted a COFF archive. The post-merge
MinGW run at `11975518236cd7a284e83dbfdc26397ca1fff815` was dispatched
for end-to-end verification of that route. [Merged LLVM fix](https://github.com/ormastes/simple/pull/12995) · [Post-merge build](https://github.com/ormastes/simple/actions/runs/46362532252)

The worker wait patch reached `release/1.0.0` through PR #12963, merged as
`b1e6501e2bcff0a9c00afb6b73dbcdf206f03d79`. Its three worker files match the
Fable-reviewed patch in the superseded PR #12990. The follow-up for the merged
LLVM staging path has an exact-head Fable review and still requires runtime
verification. [Worker wait merge](https://github.com/ormastes/simple/pull/12963)
[Superseded worker wait PR](https://github.com/ormastes/simple/pull/12990)
[LLVM staging follow-up](https://github.com/ormastes/simple/pull/13098)

### Qualified MinGW Phase 2 producer

The post-merge Windows MinGW and Linux x86-64 Stage 2 jobs passed at
`11975518236cd7a284e83dbfdc26397ca1fff815`. The Linux Stage 2 smoke job also
passed. The Windows x64 compiler from artifact `15355865697` has SHA-256
`06b5b69aa36923a66e7d27f4ce7a2a9d8783c763f432d0da94dd2130039698b6`.
The compiler linked a native Windows x64 Hello executable from the matching
checkout. A Windows Job Object captured exit `0` and stdout `phase-ladder-2-ok`.
The Hello executable SHA-256 is
`b64ea62f1aeaa95b7daa9aa296e926c596fd2c15f914b6499cb23593f1ae053b` and the
captured output SHA-256 is
`8c1d9064c7f6812fdc1c07a1a26451cd42bfe9665018017b9658663782446055`.
[Windows MinGW Stage 2](https://github.com/ormastes/simple/actions/runs/46362532252/job/141671297673)
[Linux Stage 2 smoke](https://github.com/ormastes/simple/actions/runs/46362532252/job/141695997354)

The host-only Windows MSVC Phase 3a debug invocation admitted this producer and
selected 1,709 source files. Under a 16 GiB process-tree cap, memory admission
could not fit a MIR worker alongside the coordinator. Both Phase 3 images still
need native Hello and XRay proof before Phase 3b can build Phase 4.
For any replacement producer, record its immutable lineage and native Hello
receipt. The canonical `--p2-bin` input also accepts a compatible later
phase.
Phase 4 qualification also requires the provider DLL inventory and native
loader admission for each backend.
