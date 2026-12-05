# Typed collection query brackets

The [executable specification](../../../../../../test/03_system/app/compiler/feature/typed_collection_query_bracket_spec.spl) covers DF-01 and DF-03 for declaration-bound fields on ordered record arrays. Run it with the qualified Simple compiler in interpreter and native modes. Separate compiler fixtures inspect HIR field identities and logical CollectionPlan admission.

## Scenarios

### filters typed records with a captured value and preserves order

A captured age threshold retains row IDs 11 and 14 in order. The input still has four records.

### extracts a nested typed column and keeps its sequence behavior

The nested region field produces [9, 4, 5, 4] with ordinary array indexing.

### returns an empty column for no matching records

An unsatisfied predicate produces an empty typed column.

### keeps indexing and slicing an ordinary array

Ordinary array indexing and slicing keep their existing values.

### projects a declared array field and flattens in source order

The declared array field flattens to [2, 1, 1, 3]. Empty children contribute zero values.

### keeps optional U32 values in named projections after a coalesced filter

A zero default retains both an absent value and a present zero. The named projection preserves the original optional values.

### keeps absent, zero and non-ASCII character values distinct

Absent, present zero and present non-ASCII characters remain distinct after filtering and projection.
