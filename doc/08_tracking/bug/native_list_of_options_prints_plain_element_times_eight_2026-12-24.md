# Native: printing an [i64?] shows a plain element 1 as Some(8)

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

`val m: [i64?] = [Some(3), 1]`: `print m` shows `[Option::Some(3), Option::Some(8)]`. `m[1]`, `m.last()` and `m.contains(1)` are right. The interpreter shows `[Option::Some(3), 1]`.

```simple
val m: [i64?] = [Some(4), None, 2]
print "{m}"
```

```text
native: [Option::Some(4), Option::None, Option::Some(16)]
interpreter: [Option::Some(4), Option::None, 2]
```

Seen on the tip of the option-operand lane in a list with a declared type, a path that lane did not change. Probably the same cause as native_dict_of_optional_i64_index_reads_wrong_2026-12-24 (also times 8). Not traced.
