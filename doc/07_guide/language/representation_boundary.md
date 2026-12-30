# Representation boundary manifests

Source implementation candidate; executable qualification is **UNRUN**.

`@representation_boundary` records the exact declaration's reason, reviewers,
and audited capability upper bound. The attribute uses existing named literal
arguments and arrays:

```simple:skip
@representation_boundary(kind: "layout", reason: "Encode a device word", reviewers: ["layout-owner"], capabilities: [])
struct DeviceWord:
    bits: u32
```

Kinds are `ffi`, `layout`, `hardware`, and `intrinsics`. Reason and reviewer
entries must be nonempty. Capabilities use the existing `raw_ptr`, `ffi`,
`mmio`, `inline_asm`, and `type_erasure` vocabulary. Duplicate attributes,
keys, reviewer/capability entries, unknown fields, and malformed literal
shapes reject admission.

Supported owners are named functions, methods, extern functions, structs,
classes, and enums. An admitted callable exempts only its own internal
primitive bindings from MC011. A type covers its storage fields; its methods
and nested declarations have separate identities. Module/file wildcard scope
is rejected. Compatibility lint calls without an explicit project/source
context remain unexempt.
Named nested functions currently lower through the existing lambda-binding
route. They form exclusion barriers for the outer exemption; their own
annotation admission is unsupported until that route supplies exact callable
identity. A nested annotation therefore reports a diagnostic instead of
inheriting or manufacturing authority.
Methods declared under an `impl` reference without a lexical type owner also
remain unadmitted until that owner identity is resolved; no owner ID is guessed.

The live lint dispatcher binds the explicitly declared namespace from its
selected `simple.sdn` configuration. The explicit compiler API
`compile_file_with_representation_project_v1` supplies that selected project's
context for its exact input. Imported sources require their own resolved
owner; they do not inherit the root namespace. Missing/malformed authority
reports `E-MC-REP-002` when a declaration requests admission.
Normal CLI commands currently do not supply this selected-project compiler
context; their positive admission integration remains a follow-up. The live
lint dispatcher and explicit compiler API are the implemented entry surfaces.

Metadata diagnostics use baseline warning and critical denial. MC011 retains
its existing noncritical allow and critical warning policy. A manifest does
not grant unsafe capabilities. Each unsafe region still needs its explicit
caps, which must fit the owning manifest's audited upper bound. Raw extern
signatures keep MC001/public-type checking: reviewer text and an `ffi` kind
are not generated checked-wrapper evidence.

The HIR codec transports `RepresentationDeclarationV1` using a bounded
canonical tag-`0` wire format (`spl-hircodec-v32-representation-declarations-...`
/ `spl-hircodec-canonical-v22-representation-declarations-...`) and puts each
`Span.file` on its own line for `hir_cache_snapshot_root_rebind_v1` rebasing.
`RepresentationAdmissionV1` is never serialized: callers must re-bind decoded
declarations against the current invocation's project and source context via
`representation_bind_hir_v1` (missing or stale contexts fail closed with
`E-MC-REP-002` / `E-MC-REP-004`). Flat-AST pool snapshots
(`flat_pools_dump_all()`) continue to refuse source-authored representation
metadata. Ordinary unannotated unsafe modules retain their existing body-cache
eligibility. Missing reviewer metadata is observed from actual unsafe HIR
nodes on both cold and warm paths. ABI signature projection remains available
and conveys no exemption. Older codec versions (`v31` and earlier) are
rejected instead of reusing stale headers. No automatic annotation insertion
or invented reviewer/reason is provided.

## Owners and reviewers (owner decision 2026-11-03)

Reason, owner and reviewer values for unsafe-region annotations come from
`config/policy/unsafe_region_owners.sdn`. Each area there is a path prefix,
and the longest matching prefix wins. Tools that insert annotations must read
that table. They must not make up reviewers. The `reason` comes from the
region's actual purpose (ffi, layout, hardware or intrinsics), and the per-area
Opus review is recorded in `review_ref`.
