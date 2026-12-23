# The self-hosted interpreter does not reverse an array in place

**Status:** OPEN (P2)
**Date:** 2026-12-23

```
var a = [3, 1, 2]
val r = a.reverse()
print "{a}"
```

| Lane | Prints |
| --- | --- |
| rc.78 `run` | `[3, 1, 2]` |
| rc.78 `native-build` (LLVM) | `[2, 1, 3]` |
| seed 471f3e4839dc, interpreter and JIT | `[2, 1, 3]` |

`sort` changes the array in every lane. In `src/compiler/70.backend/backend/interpreter_control.spl` the case
`"reverse"` returns the new array without `write_back`; the case `"sort"` next to it writes back. Not repaired.

`a.fill(0)` differs as well: the seed interpreter changes the array, rc.78 `run` does not, and native code and the
seed JIT do not have the method.
