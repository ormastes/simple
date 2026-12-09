# Compiled lanes: trait `get` plus a class's own `get`, untyped receiver, crashes

Status: FIXED 2026-12-09, P1 (db row `BUG-ERASED-RECEIVER-TRAIT-AND-CLASS-METHOD-VTABLE-CRASH-20261209`).
Found 2026-12-09 by the Fable review of #15721 (probe `ph.spl`).

```simple
trait Getter:
    fn get(i: i64) -> i64

struct TG:
    base: i64

impl Getter for TG:
    fn get(i: i64) -> i64:
        self.base + i * 2

class Bag:
    base: i64
    fn get(i: i64) -> i64:
        self.base + i

fn ug(b, i: i64) -> i64:
    b.get(i)
# ug(TG(base: 300), 3): 306 on every lane
# ug(Bag(base: 100), 3): interpreter 103; Cranelift and LLVM native SIGSEGV;
# JIT "Method 'vtable slot 0 in ug' not found on type '<receiver without a trait vtable>'"
```

## Root cause

For a receiver of unknown type, `find_trait_for_method_on_receiver` picks the
trait that declares `get` by name, and the call is lowered as a vtable call
(`MethodCallVirtual`, slot 0). A `Bag` object implements no trait and carries
no vtable word, so native code jumps through field data and the JIT's
receiver guard reports a missing vtable.

## Fix

`mir/lower/lowering_expr_method.rs`: on that path (no static receiver type,
no declared trait dispatch), MIR first tests the receiver
(`rt_struct_check_type`) against each class or struct that declares an
instance `get` of the same arity, does NOT implement the trait, and returns
exactly the trait signature's return type; a hit is called directly. Only a miss takes the vtable call, so `TG` still dispatches
through its vtable. The
native type-id qualification described in
`erased_receiver_class_get_routed_to_rt_get_2026-12-09.md` applies here too,
and so do the limits listed there (an object allocated in a module with no
type test still reaches the vtable call).

## Remaining (open, tracked in `erased_receiver_collection_method_gaps_2026-12-09.md`)

HIR types the erased call with the TRAIT's return type
(`agreed_trait_method_return_type`), so a non-implementing class whose `get`
returns another type (`-> text`, `-> f64`) cannot answer there: converting
its result to the trait's type printed `-> text` as an integer and `-> f64`
as 0 or its bits (Fable review of 92b000ef279, probe `p2c`). Such owners are
left out of the chain and still reach the vtable call, i.e. the pre-fix
crash (JIT vtable error, native SIGBUS/SIGSEGV), never a wrong value. The
real fix needs HIR to type the call `any` when the receiver is an
unannotated parameter rather than a trait-typed one.

Regression tests: `mir/lower/tests/erased_receiver_owner_dispatch.rs`,
`tests/seed_jit_untyped_assign_class_get.rs`,
`test/01_unit/bugs/untyped_assign_class_get_spec.spl`,
`test/01_unit/bugs/untyped_assign_class_get_repro_spec.spl`.
