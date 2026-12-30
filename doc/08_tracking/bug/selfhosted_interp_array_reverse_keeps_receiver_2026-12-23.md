# The self-hosted interpreter does not reverse an array in place

**Status:** CLOSED (P2), 2026-12-25: right in `run` of the Stage 2 of `52511d7e419`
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

## Resolution (2026-12-23, source fix pending rebuilt Stage 2 verification)

In `src/compiler/70.backend/backend/interpreter_control.spl`, `case "reverse":`
now writes the reversed array back via `self.write_back(receiver, out, ctx, span)?`
(matching `case "sort":`), while `case "reversed":` remains non-mutating.
Added unit spec `test/01_unit/compiler/backend/interpreter_array_reverse_spec.spl`.
The rebuilt Stage 2 `run` was still missing then; see the status line. (`a.fill(0)`
is out of scope for this change.)
2026-12-23 (lane-b26): extended `interpreter_array_reverse_spec.spl` with
even-length and parameter-copy cases and verified 6/6 PASS on tip seed.
