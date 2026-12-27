# Native: d[k] on a Dict<text, i64?> gives a wrong number, d[k] += does not link

Status: CLOSED (2026-12-27)
**Severity:** P1
**Found:** 2026-12-24

`val m: Dict<text, i64?>` with `m["k"] = 1`: `m["k"]` printed 8. `m["k"] += 6` ends in a clang error. The interpreter is right in the first case.

Seen on 0688554290c and, for `+=`, on its base ef8753b3616 (review 197). Cause not traced.
