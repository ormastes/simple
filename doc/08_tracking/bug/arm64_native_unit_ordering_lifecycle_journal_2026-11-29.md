# ARM64 native unit ordering in the container lifecycle journal

The admitted Phase 2 compiler reported an unresolved operator overload for
`ContainerJournalGenerationV1` while lowering the Caret Suite closure.
The journal generation is an integer-backed unit. Comparing two values with
`<` reaches ordinary struct operator lookup on the affected producer.

A focused native executable imported the production journal encoder and
decoder. On source `9daeb15d0b1`, the same compiler failed during MIR lowering
with exit 1. Its SHA-256 was
`c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`.

The journal now compares the integer projection to zero at both validation
sites. The public types and SDN field stay the same. The updated eight-module
LLVM build linked and ran on Linux ARM64 with exit 0. A negative generation
was refused by the encoder and strict decoder. Zero was accepted and a
positive generation round-tripped.

The compiler behavior can be investigated through the original
`journal.generation < ContainerJournalGenerationV1(0)` comparison. The
journal's native fixture verifies the local workaround. Full Caret Suite
qualification still requires a completed product build.

## Compiler fix (2026-11-30)

Status: fixed in source on `work/p3-selfhost-compiler-bugs-20261130`. Verified
on the Rust seed interpreter only (diagnostic tier), as emitted MIR shape; not
on a rebuilt native compiler, and seed-interpreter evidence cannot prove native
codegen. The journal's `.value < 0` workaround stays until a rebuilt Phase 3
compiler passes the original spelling. The frozen Phase 3 tree still has
`journal.generation < ContainerJournalGenerationV1(0)`, which is why its
Phase 3a MIR fails on this module.

Root cause: a `unit` lowers to a one-field struct, so `binary_struct_owner`
classifies its operands as records and binary lowering goes to struct operator
dispatch. A plain `unit` declares no `__lt__`, and `<=` / `>=` have no dunder
at all, so every ordering ended in "operator overload for struct". The unit
operator matrix (`30.types/units/unit_ops.spl`) allows comparisons for every
unit role; only division had a unit path in MIR.

Fix (`50.mir/_MirLoweringExpr/expr_dispatch.spl`): when no dunder dispatched
and the operator is `<`, `<=`, `>` or `>=`, and both operands have the same
declared i64-backed unit type, compare the payload words
(`unit_div_payload_word`, the helper the division path uses). A user-declared
dunder still wins.

Spec: `test/01_unit/compiler/mir/unit_same_unit_ordering_compare_spec.spl`:
1 of 5 failed before, 6 of 6 pass after. The added example pins what the
comparison reads: `field0 lt load(aggregate)` for `j.generation < Gen(0)` (the
field read is already unwrapped to its payload, the constructed unit is a
one-field record whose payload is loaded) and `param lt param` for unit-typed
parameters. Neither side is ever the record pointer. Still refused, by design: two
different units, a unit against a raw integer, and a plain struct.

Two values are the same unit when their declared types resolve to the same
canonical type symbol, not merely the same name. A unit that declares its own
`__lt__` or `__gt__` never takes the payload path: `<` / `>` dispatch to it,
and `<=` / `>=` stay refused rather than bypass the user's ordering.

Not covered: units over other widths or `f64` are still refused in MIR
(the spec pins the `f64` refusal), although the matrix allows them. Tracked in
`mir_unit_ordering_non_i64_units_2026-11-30.md`.
