# Native: a T? as a range bound, under a minus, in a list beside a number or as a receiver is not its number

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-24

With `x: i64?` (a join with nil, a declared local, a parameter): `for i in 0..x` counted to about 2e14, `[x, 1]` read as an address, `-x` ended in a clang error, `x.to_string()` was an unresolved method. The interpreter refused all but the list.

Repaired with review 197: number_of_option_v1 and option_element_of_v1 (array_accessor_plain_v1.spl), interp_open_number. Specs: option_number_places_native_spec, interpreter_option_number_places_spec.
