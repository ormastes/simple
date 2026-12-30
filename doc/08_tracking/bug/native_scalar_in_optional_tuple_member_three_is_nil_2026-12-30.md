# A plain 3 in an optional member of a tuple is nil in native code

- Status: open, P1: a wrong value without an error. Date: 2026-12-30.
- Affected: rc.87 and rc.90 (native, Linux), and the source state 8738bfd472f. Not caused by the tuple boxing of ed314b9d209.

## Symptom

```
fn of() -> (i64?, text?):
    (3, "t")
fn main() -> i64:
    val a: (i64?, i64?, text?) = (nil, 3, "t")
    print("{a.0 ?? -1} {a.1 ?? -1} {a.2 ?? "none"}")    # want -1 3 t, got -1 -1 t
    val b: (i64?, i64?) = (3, 5)
    print("{b.0 ?? -1} {b.1 ?? -1}")                    # want 3 5, got -1 5
    val c = of()
    print("{c.0 ?? -1} {c.1 ?? "none"}")                # want 3 t, got -1 t
    val d: (i64?, i64?) = (Some(3), None)
    print("{d.0 ?? -1} {d.1 ?? -1}")                    # want 3 -1, right
    0
```

Only the number 3 is hit: it is the word of nil. A written `Some(3)` is right.

## Cause (read in the source, not proven by a fix)

`tuple_needs_slot_types_v1` (`_MirLoweringStmts/typed_slots_v1.spl`) is false for a tuple type whose members are
optional, so `lower_tuple_lit` gets no slot types and stores the plain word 3. The reader takes that word for nil.
Where slot types are given, `lower_tuple_lit` has no branch that makes an option of a scalar for a `T?` member either.

Spec for the fix: the program above as a native case. None exists yet.

Related: `native_arm_of_unknown_type_beside_nil_reads_three_as_nil_2026-12-24`.
