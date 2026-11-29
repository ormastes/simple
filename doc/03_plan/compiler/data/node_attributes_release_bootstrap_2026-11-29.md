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

The release tree currently has no `src/plugins/backend_*/provider_entry.spl`
entries, which are the inputs the unified SHS runner discovers. The existing
Windows C backend DLL loads through the OS but lacks the compiler loader's
`simple_backend_plugin_v1` export. The generic ABI shim exports that symbol
and advertises no compile roles. Wire each selected backend to its actual
compile operations through the existing plugin ABI and build owner, then
require DLL production during Phase 4. Qualify a supported compile request
through the resulting provider, as well as rejection of the legacy DLL
without the ABI entry.

For P3, require capture from the actual debug compiler on a known compilation
path. Record the executable hash, capture provider and a nonzero set of
expected events. The Windows DLL trace fixture can separately qualify a
provider DLL. The follow-up at
[PR #12576](https://github.com/ormastes/simple/pull/12576) changes the Windows
EXE/DLL XRay ABI, so record whether the selected build contains its reviewed
revision before interpreting capture failures.
