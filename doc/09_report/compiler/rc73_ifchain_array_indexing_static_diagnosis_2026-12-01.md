# RC73 IfChain array-indexing static diagnosis

Reviewed source: `3fc25d810fa` (`release/1.0.0`). Artifact: RC73 Windows
MinGW full CLI, SHA-256
`151be9efe0a710455a1a557d9e482ef512294981f8829fb2e231050ecc5b19cb`.
This is static diagnosis, not a validated source fix or native qualification.

## Retained artifact evidence

The existing Windows crash event identifies RVA `0x1a981af`, preferred VA
`0x141a981af`, inside `HirLowering.lower_hir_expr` at offset `0x249f`.
No new execution was performed for this diagnosis.

Aligned full-function disassembly traces the failing value:

1. `0x141a96fb6`: `rt_enum_payload` returns the variant payload.
2. `0x141a96fc3`: `rt_tuple_get` reads payload slot zero; its result is saved
   to stack slot `0x1e0` at `0x141a96fc8`.
3. The same value is passed to `cfg_when_chain_is_marker`, establishing the
   `ExprKind.IfChain(arms, else_)` source correspondence.
4. The ordinary arm loop calls `rt_array_len` on this handle at
   `0x141a9813d` (the argument load is at `0x141a98135`), then loads `handle[index * 8]` directly at `0x141a98160`.
5. That word is treated as an `IfArm` pointer; the recorded fault is the
   dereference at `0x141a981af`.

The runtime contract differs: `RtCoreArray` has its header in the first word,
length at offset eight, capacity at sixteen and data pointer at twenty-four.
`rt_array_get` resolves that data pointer before reading an element. Thus the
emitted loop appears to mix runtime-array length with raw-base indexing.
Without registers or a dump, the exact invalid loaded value remains unknown.

Retained scratch disassembly (not a committed artifact):
`C:/dev/lanes/jit-loader-optimization-sparse-20261201/build/jit-loader-evidence/parallel-static-diagnosis/lower_hir_expr.disassembly.txt`.
Binary and original event remain in that lane's
`build/jit-loader-evidence/rc73-distribution-audit/` directory.

## Existing source prevents a justified decoder patch

In `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`,
`lower_enum_match_flat` (line 4748) calls `decode_enum_tuple_payload_slot_v1` at line 5923 for declared
multi-field payload slots. That helper delegates Array/Slice slots to
`decode_declared_enum_payload_slot` in `enum_constructor_payload.spl`.
The latter (line 758; array registration at line 778) already sets `runtime_array_locals`, marks the runtime value,
records the element MIR type and remembers the exact HIR type. These array
registrations also exist at the published `cfee5deb62f144289837451fbbd45c94454af84e`
baseline; their history includes `604872eeb05`.

`expr_dispatch.spl` uses `local_is_runtime_array` (line 745; query at line 5783 and routing gate at line 5825) to choose runtime indexing
and can recover named element ownership from the retained Array/Slice HIR
type. The inspected concrete binding path therefore already contains the
expected admission. Static evidence does not identify where RC73 bypassed or
lost it. Its published delta/WA object lineage does not establish one exact
clean producer source. No decoder or global index-routing patch is justified
by this audit alone; tuples and raw pointers require their distinct layouts.

## Minimal falsification still required

Identify the exact source/object producer of RC73's `lower_hir_expr` and
inspect the MIR provenance decision for its first IfChain payload slot.
Then use a fresh identified compiler to compile and execute a non-generic
enum whose multi-field payload includes `[Record]`, binding and indexing it
in a while loop. Assert actual field values and emitted runtime-array access;
compare a direct typed-array parameter and preserve tuple/raw-pointer negative
controls. Add nonrecursive if/elif and canonical fib20 with output `6765`.
Compilation alone is insufficient; retain executable identity, output and
actual executor evidence. No build, test or runtime rerun accompanies this
note, and the earlier native-build budget remains exhausted.

## Follow-up source inventory, 2026-12-02

Read-only inspection of remote-tracking release `3d65bbd567d` found commit
`8810d0de866` (typed HirType/text index accessors in
`switch_operators_calls.spl`). It repairs selected metadata reads but does not
replace the array decoder registrations described above. Its presence is not
proof that a rebuilt RC73-equivalent compiler executes the failing path.
The exact RC73 producer source/object/MIR decision remains unidentified.

Prepared native falsification input:
`test/fixtures/compiler/enum_array_payload/enum_array_payload_record_loop.spl`.
It uses a two-field enum carrying `[PayloadRow]`, indexes its bound array in a
while loop and reads record fields. Direct-array and raw native tuple field
controls distinguish collection handling from tuple layout. Empty-array and
payloadless-variant cases retain observable expected results. Expected stdout
is `enum_array_payload=171`; five value assertions precede it.

This is an unexecuted compiler input, not a passing spec or MIR/IR assertion.
After a separately authorized build budget and admitted producer are available,
compile the fixture through the real native-build entry with isolated output,
execute that output and retain all five assertions plus stdout. Inspect emitted
MIR/IR or disassembly for runtime-array access in `enum_rows` and direct tuple
field access in `tuple_rows`. Retain a separate raw-pointer layout control;
the tuple case alone does not qualify pointers. Repeat the original fib20 only
on that new identified artifact. No build or runtime rerun was performed in
this follow-up, and no compiler source change is proposed.
