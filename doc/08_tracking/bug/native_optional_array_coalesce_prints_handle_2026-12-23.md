# Native: `o[i] ?? 9` on an `[i64?]` gives the address of the option

**Status:** CLOSED (2026-12-23, fixed)
**Date:** 2026-12-23

```
var o: [i64?] = [None, Some(3), None, Some(0)]
print "{o[1] ?? 9}"      # seed 3, native 204823545057953
print "{o[0] ?? 9}"      # 9 in both
```

Measured with rc.78 `native-build` and with the lowering of this tree and of release 82861d236f7. `is_none`, `is_some`, `first` and
`insert(0, None)` on the same array are right: only the payload is not taken out of the option. Text and other payload types were not measured.
