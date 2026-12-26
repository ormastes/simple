# A measurement program pushes an accessor value directly into an untyped list

**Status:** FIXED
**Severity:** P3
**Found:** 2026-12-24
**Fixed:** 2026-12-26

Line 83 pushes `values.get(index)` into a list without an element type. By decision 21, addition 2, an element of such a list accepts no absence: bind the value first or give the list its type. Found by reading; the program was not run.

The same shape is in src/os 86 times by a text search. That directory is frozen, so it is only counted.

**Resolution (2026-12-26, rel100-lane-c22):** Updated `_copy_list` in `src/app/test/x25519mlkem768_candidate_batch_measurement.spl:83` to index `val item = values[index]` before `out.push(item)`. Verified with `test/01_unit/app/test/x25519mlkem768_copy_list_repro_spec.spl` (2/2 PASS), `test/01_unit/app/test/x25519mlkem768_copy_list_prevention_spec.spl` (2/2 PASS), and `test/01_unit/app/test/x25519mlkem768_candidate_batch_measurement_spec.spl` (12/12 PASS).
