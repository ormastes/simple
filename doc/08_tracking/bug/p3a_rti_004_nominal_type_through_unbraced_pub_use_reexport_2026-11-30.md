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

## Status update 2026-11-30

Still open. Not reproduced on the Rust seed interpreter (diagnostic tier): the
unbraced facade lowers cleanly there, so the next step above needs a native
tier. Release does carry the source workaround since `486c1d241db`
(`host_identity_profile_template_v2.spl:12` imports from the types module).
