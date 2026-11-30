# P3a MIR: E-RTI-004 on a nominal type imported through an unbraced `pub use` re-export

- **Date:** 2026-11-30
- **Status:** open. Worked around in the orchestrator P3a evidence lane only; no fix and no workaround on `release/1.0.0`.
- **Severity:** P1. It blocks a self-hosted (P3a-compiled) build of `app.orchestrator`, so a P3b built from release hits it too.
- **Found:** orchestrator P3a evidence lane, `/home/yoon/dev/orch-p3a-evidence-20261130`. The P3a has sha256 `480241e1…` and was built from the frozen `be698e8279c` tree plus the p3p3 patch. It was compiling tree `8e07e1ed363`.
- **Area:** `src/compiler/20.hir/return_type_interface_v1.spl:289` (E-RTI-004) and `src/compiler/50.mir/_MirLowering/named_call_arguments_v1.spl:104`.

## Observation

`peer7-failures.txt` in the evidence directory records both lines:

```
[go-to-end] failed stage=mir module=app.orchestrator.host_identity_profile_template_v2: MIR lowering error: E-RTI-004: symbol 'HostIdentitySshPathsV1' is not a nominal type with a defining module at s…
[go-to-end] failed stage=mir module=app.orchestrator.host_identity_profile_template_v2: MIR lowering error: named call lacks bootstrap parameter metadata: HostIdentitySshPathsV1 at src/app/orchestrato…
```

The two lines are truncated by the go-to-end recorder. The same failure appears in
`build3-attempt-inproc-oom16g.log`.

The importer is `src/app/orchestrator/host_identity_profile_template_v2.spl:12`:

```
use std.nogc_sync_mut.io.host_identity_ssh_projection_v1.HostIdentitySshPathsV1
```

`HostIdentitySshPathsV1` is defined in `host_identity_ssh_projection_types_v1`.
The facade `src/lib/nogc_sync_mut/io/host_identity_ssh_projection_v1.spl:5`
re-exports it with an **unbraced** `pub use`:

```
pub use std.nogc_sync_mut.io.host_identity_ssh_projection_types_v1.HostIdentitySshPathsV1
```

The P3a's return-type interface cannot resolve the symbol to its defining module.
Named-call lowering then finds no parameter metadata for the struct
constructor.

## Workaround (lane only)

`/home/yoon/dev/orch-p3a-evidence-20261130/workarounds.patch` imports the
type from its defining module, `host_identity_ssh_projection_types_v1`. That
tag is written `@workaround(P3a 2026-11-30)` rather than the canonical
`bug=<id>` form. Re-tag it with
`bug=p3a_rti_004_nominal_type_through_unbraced_pub_use_reexport_2026-11-30` if
it is ever carried onto a branch.

## Likely related (not confirmed)

`hir_import_resolution_unbraced_reexport_and_module_alias_leak_2026-11-13.md`
§1 reports that an unbraced *renamed* re-export publishes no export origin, so
`facade_surface.export_origins[...]` is nil, while the braced spelling works.
This facade is also unbraced. A missing export origin would explain why the
type has no defining module. Confirm this before merging the two records.

## Next steps

1. Add a failing spec. Use a facade with an unbraced `pub use <mod>.<Struct>`, and an
   importer that constructs `<Struct>(field: …)` through the facade. Compile
   it natively with a P3a-class compiler. Use the braced spelling as the control.
2. Fix export-origin registration for unbraced `pub use` in `20.hir`.
3. Do not drop the lane workaround or re-root the orchestrator lane on release
   until a rebuilt P3a passes the spec. See the "Workaround inventory —
   2026-11-30" section of `doc/03_plan/agent_tasks/simple_orchestrator_status_20261126.md`
   (row L6).

## Investigation 2026-11-30 (not reproduced, still open)

Rust seed interpreter, diagnostic tier. None of these is a native result.

- `test/01_unit/compiler/mir/rti_reexported_ctor_nominal_spec.spl` (the shape
  of the importer, `486c1d241db`) is green.
- A one-line facade `pub use <mod>.Paths` with an importer that constructs
  `Paths(a: .., b: ..)` both directly and inside `Some(...)`, and names it in a
  parameter and return type, lowers through HIR and MIR with no error. The
  importer binds `Paths` as a `Struct` with the defining module set. The braced
  control behaves the same.
- So the unbraced spelling alone does not lose the defining module when the
  facade is parsed and its surface built in the same process. The second
  recorded line, "named call lacks bootstrap parameter metadata", means the
  importer did not hold the name as a struct at all, which points at how the
  facade's surface reached that worker (entry-closure route,
  `SIMPLE_FILE_WORKERS=0`) or at the Phase 3a binary itself, not at
  `rti_type_decl_ref`.

Correction to the status line: release does carry the source workaround.
`src/app/orchestrator/host_identity_profile_template_v2.spl:12` imports the
type from `host_identity_ssh_projection_types_v1` since `486c1d241db`
(2026-11-18).

Next step is unchanged and needs a native tier: build the three-module fixture
with a Phase 3a-class compiler on the entry-closure route.

