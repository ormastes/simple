# COFF relocatable capsule boundary

Status: provisional implementation; native and full-archive admission pending.

This backend transform implements the missing object-composition operation;
it does not change the supported-host policy in
`src/compiler/70.backend/backend/stage4_symbol_closure.spl`.

The linker parent selects an admitted archive closure and supplies immutable
`CoffCapsuleObjectV1(origin, bytes)` inputs plus the exact public manifest.
`coff_capsule_merge_v1` returns newly created COFF bytes or an explicit error.
It performs no filesystem, process, environment, loader or publication work.
The existing COFF reader remains the shared structural model. Selection and
metadata helpers are private to this transform; consumers use the writer API.

Section and symbol-slot maps preserve relocation and auxiliary identities.
Cross-object resolution precedes true STATIC localization. Public definitions
remain external, and unsupported semantics fail closed. Debug/IR/directive
metadata must not provide an alternate external-definition envelope.

Wire layout is pinned COFF data, independent of logical array storage.
Input memory must remain unchanged. The native probe owns file I/O; its
parent checker owns fresh outputs, tool identities, final linking and results.
There is no production capsule-dispatch integration in this change.

Fixture success is insufficient for admission: the real retained backfill
closure must also pass exact symbol/privacy, startup-section, ABI, link,
execution, bounded-time and RSS checks. See the detail design and test plan.
