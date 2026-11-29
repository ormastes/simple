# COFF capsule ownership

- Root: scope, shared API, workflow, qualified execution and final review/merge.
- coff_writer: writer/selection/metadata modules, fixture probe and checker.
- coff_backfill: independent checker and toolchain review.
- Lower-model sidecars: N/A; no lower-model findings are used for admission.

Shared API: `CoffCapsuleObjectV1(origin: text, bytes: [u8])` and
`coff_capsule_merge_v1(objects, public_symbols) -> Result<[u8], text>`.
Parent inputs are frozen; output bytes are newly created. Native case names,
tool identities and expected result values belong to the checker contract.

The lane is isolated in `work/phase4-coff-capsule-20261129`. Its provisional
code is excluded from the other tool lane until native evidence is reviewed.
No agent may enable Windows capsule admission, merge, tag or publish based
on synthetic fixtures or an unexecuted spec. Root is the final reviewer.
