# No warning for while val w = xs.pop() over a list of optionals, which stops at the first None with elements left

**Status:** CLOSED (P3, 2026-12-26)

Ruling on decision 38, second point, item 6: a built-in read of a container of optionals returns the flat T?, so while val w = xs.pop() (and first, last, get(i), d.get in a loop condition) over [i64?] ends at the first None element although elements are left. This is decided and is what native code does today; the drain loop for such a list is while not xs.is_empty(). Wanted: a HIR warning at a while val whose read is one of the eight built-in reads (last, first, pop, get(i), d.get(k), find, min, max) and whose element type is optional. Count first, no change of behaviour. A user function or a next() is not such a read and gets no warning.

## Evidence

2026-12-24: review 150: var xs: [i64?] with three elements, one None, drained with while val pop(): native takes 1; the interpreter takes 3 before its repair of the reads and 1 after it.

The file named is where the if val / while val binder is lowered; no warning exists there today.
