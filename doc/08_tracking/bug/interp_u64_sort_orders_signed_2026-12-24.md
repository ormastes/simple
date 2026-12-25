# Interpreter: `sort()` and `sorted()` on a `[u64]` put values from 2^63 up in the wrong order

**Status:** fixed
**Severity:** P2, silent wrong order
**Found:** 2026-12-24, review 127 (probe b, case 0), on release d55e108d5c0 as well

```
var s: [u64] = [18446744073709551615, 5u64, 9223372036854775808, 1152921504606846976]
s.sort()
print "{s}"
```

| Lane | Prints |
|---|---|
| seed `run` | `[5, 1152921504606846976, -9223372036854775808, -1]` |
| HIR interpreter | not ascending: `_interp_sorted_values` (`interpreter_control.spl`) gets values without the information that they are unsigned |
| native | right |

`sorted()` on `[18446744073709551615u64, 5u64]` prints `[5, -1]` with the seed.
