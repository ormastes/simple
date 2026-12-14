# Array membership

The builtin array membership query `values.contains(candidate)` returns a
Boolean. It is true if at least one element compares equal to the candidate
under the array element's equality semantics, and false if no element does.
The query does not mutate the array. Candidate ownership for affine or
move-only element types is a separate type-system contract and is not
qualified by this membership review.

A missing value is false for an empty array and for an array of any supported
length. The return contract does not depend on the storage representation,
growth history, or the machine return register width. In particular, a
polymorphic receiver and a runtime-backed literal must agree on true and false.

The existing [array query specification source](../../../test/03_system/feature/usage/array_types_spec.spl)
contains a positive membership example. The following additional conformance
matrix is required before claiming complete engine support:

| Fixture | Required result |
|---|---|
| Empty array, missing candidate | false |
| Array of lengths 255, 256, 257 and 1024; distinct keys | false for an absent key; true for first, middle and last key |
| Same contents after array growth, through a generic/polymorphic receiver | identical Boolean outcomes |
| Array containing duplicates | true; original contents and order unchanged |

The native return-width defect reported in [the retained bug evidence](../../08_tracking/bug/native_rt_contains_predicate_width_2026-12-09.md)
violates the absent-value rule: the 257th unique A2UI row was rejected when a
narrow false return was interpreted as an entire machine word. This is an
implementation defect, not a permitted alternative language behavior. The
expanded standalone conformance matrix and corrected compiler execution
remain open; the earlier positive-example status is not an installed-engine
qualification.
