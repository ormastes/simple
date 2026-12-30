# Native: xs.last().map(f) gives f a wrong value; the interpreter refuses it

**Status:** fixed
**Severity:** P1
**Found:** 2026-12-24

`xs.last().map(\s: s.len())` on a filled `[text]` gives 0 natively. The self-hosted interpreter refuses the program. Expected: the length, as a `T?`.

The same on base ef8753b3616 and on 0688554290c. `map` is a method of the option, so the accessor stays a `T?` there.
