# A measurement program pushes an accessor value directly into an untyped list

**Status:** open
**Severity:** P3
**Found:** 2026-12-24

Line 83 pushes `values.get(index)` into a list without an element type. By decision 21, addition 2, an element of such a list accepts no absence: bind the value first or give the list its type. Found by reading; the program was not run.

The same shape is in src/os 86 times by a text search. That directory is frozen, so it is only counted.
