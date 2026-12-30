# HIR: an untested `pop`, `first`, `last` of a call result is typed as the element

**Status:** fixed 2026-12-26 (repaired 2026-12-24 in 4c6b27ab75; HIR lowering + interpreter receipts recorded in lane C17)
**Severity:** P2, an abort in a right program

```
fn or7(x: i32?) -> i32: x ?? 7
fn mk(n: i32) -> [i32]: if n > 0: [n] else: []
val f = mk(0).first()
print or7(f)            # 7; aborted with ".unwrap() called on None"
```

i32, u8 and u64 with `pop`, `first` and `last` of a call, a method call and `rows(0)[0]`; i64 was right. Since 0ab62b24024.

`xs.first()` has a guard before it that stops on an empty list. A call result has none, but the binding carries the
same mark, and the mark gave it the element's type. The type is now given only when the receiver is a plain place.

Alone, this gives back the state before 0ab62b24024 for `f + 1` on an absent `f`: a wrong number. The native half of
decision 21 makes that binding stop, so the two belong together.

Test: `accessor_of_call_result_native_spec.spl`. The compiler, the library and the applications have no such binding.
