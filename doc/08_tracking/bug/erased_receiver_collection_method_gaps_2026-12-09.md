# Erased receiver: collection methods still wrong on compiled lanes

Status: OPEN, P1 (db row `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209`).
Found 2026-12-09 next to the fixes in
`erased_receiver_class_get_routed_to_rt_get_2026-12-09.md` and
`compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09.md`. All three
cases are wrong at base `5cb28930357` and after that fix; none is a regression.

1. Summing an erased array `get` (interpreter 72, JIT/Cranelift garbage that
   changes run to run; with no class in the module too):

```simple
fn sum_get(b, n: i64) -> i64:
    var s = 0
    var i = 0
    while i < n:
        s = s + b.get(i % 8)
        i = i + 1
    s

fn main():
    print "arr={sum_get([1, 2, 3, 4, 5, 6, 7, 8], 16)}"
```

   A lone `b.get(8)` on the same erased array is right (`e8`), so the
   suspect is the computed index or the tagged sum, not the call itself.

2. `contains` / `find` on an erased receiver holding a class that declares
   them: the JIT answers the collection runtime (`false`) where the
   interpreter calls the class method (`true`). The owner-test dispatch
   added for `get` is not applied to other method names.

3. With a trait declaring `get` in the module, an erased ARRAY receiver
   takes the trait vtable call instead of `rt_get`.

4. With a trait declaring `get -> i64` in the module, an untyped receiver
   holding a class whose own `get` returns another type (`-> text`,
   `-> f64`) still takes the vtable call and crashes (JIT vtable error,
   native SIGBUS/SIGSEGV), as before the get fix: HIR types the call with
   the trait's return type, so that owner is left out of the dispatch
   chain rather than have its result reinterpreted (Fable probe `p2c`).

5. The erased-receiver dispatch tests each owner with its own
   `rt_struct_check_type` call, so every MISS (an untyped array `.get`) pays
   one runtime call per owner in the unit, closure-only owners included:
   linear, see the cost table in
   `erased_receiver_class_get_routed_to_rt_get_2026-12-09.md`. Bounding it
   needs a one-read `rt_struct_type_id` entry, which waits on an owner
   decision under the rt dual-implementation ratchet.

Fix direction: decide in MIR from HIR types, as for `get`; extend the owner
chain to every builtin-collection method name a user type also declares,
and give the trait-virtual path a builtin-collection fallback.
