# A function that only reads its struct parameter still copies it in common forms

- **Id:** struct_param_still_copied_in_common_readers_2026-12-31
- **Severity:** P2: speed and memory, values are right
- **Status:** verification_pending
- **Found:** 2026-12-31, while testing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

A by-value struct parameter is not copied when the function is proven to write nothing that the caller can reach
(`rsf_param_is_container_read_only_v1`). The proof refuses the forms below, so every call copies all lists and
dictionaries of the argument.

## Measured, 3986cfd56af1, linux_aarch64, native, busy host

3,000 entries (the timed `Item` also had a text field), 40 calls. An accepted form takes about 0.02 ms.

| Form in the body | Time |
|---|---|
| pushes a call's result: `stack.push(sum(a, a))` | 32 ms (one run) |
| passes an entry on: `number(names.values[i])` | 44 ms (one run) |
| calls a helper that calls itself | 35 to 244 ms (three runs) |
| calls itself with the whole parameter | 137 ms (one run) |
| calls a method of a struct: `stack[0].value()` | 50 to 138 ms (three runs) |

## What a repair has to prove

- **Call result:** the callee returns a fresh struct. A function can return an entry of its parameter without a copy
  (form (a) of `struct_read_from_list_shares_with_its_place_2026-12-31`), so a call result is not fresh by itself.
- **Recursion:** a function met again while it is audited is refused. It can be accepted when the whole group passes.
- **Method:** the body of the method that is called, which must be the only one that the call can reach.

How often these forms occur in real programs was not counted.

```simple
struct Item:
    num: i64
    den: i64
struct Names:
    at: Dict<text, i64>
    values: [Item]

impl Item:
    fn value() -> i64: self.num

fn sum(a: Item, b: Item) -> Item: Item(num: a.num + b.num, den: a.den)
fn count_down(k: i64) -> i64:
    if k <= 0: return 0
    1 + count_down(k - 1)

fn pushes_call(names: Names, key: text) -> i64:
    var stack: [Item] = []
    val a = Item(num: 1, den: 1)
    stack.push(sum(a, a))
    stack.push(names.values[names.at[key]])
    stack[0].num + stack[1].num
fn recursion(names: Names, key: text) -> i64:
    var stack: [Item] = []
    stack.push(names.values[names.at[key]])
    stack[0].num + count_down(3)
fn method(names: Names, key: text) -> i64:
    var stack: [Item] = []
    stack.push(names.values[names.at[key]])
    stack[0].value()
```

## Fix and Verification (Wave B Lane 2, 2026-12-31, linux-x86_64)

- Extended `src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl` and `src/compiler/50.mir/_MirLowering/function_lowering.spl`:
  1. Added coinductive closed-group call/method analysis (`rsf_harmless_callees_for_fn_v1`), accepting self-recursion (`self_rec(names, key, k - 1)`) and mutually recursive helper groups (`count_down`, `ping`/`pong`) whenever every member is eligible and passes the disjoint-frame read-only audit; caches results in `rsf_harmless_fns` (`0` = refused, `1` = harmless, `2` = harmless + fresh isolated value-struct return) only when independent of an unaudited root cycle.
  2. Added `rsf_fn_returns_isolated_struct_v1` so pushing a call/method result (`stack.push(sum(a, a))`, `stack.push(sum(names.values[i], a))`, `stack.push(names.values[i].doubled())`) is accepted when every return leaf of the callee constructs a fresh value struct whose reachable mutable graph cannot alias any parameter or caller memory.
  3. Allowed passing a parameter container entry or whole parameter (`number(names.values[i])`, `self_rec(names, key, k - 1)`) to a proven-harmless user function/method while tracking `bare_mentions == allowed_bare_mentions` and preserving alias tracking on non-fresh return values.
  4. Added unique non-mutating struct method resolution (`rsf_resolve_struct_method_sym_v1`) over `struct_method_syms` (rejecting `me` methods, trait/dynamic dispatch, ambiguous impls, class/enum/generic receivers, and fn-field shadowing).
- Measured natively via LLVM (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, 3,000 entries x 40 calls):
  - `pushes_call`: **0.111 ms** (111 us) vs 32 ms before
  - `passes_entry`: **0.024 ms** (24 us) vs 44 ms before
  - `recursion`: **0.026 ms** (26 us) vs 35–244 ms before
  - `self_rec`: **0.048 ms** (48 us) vs 137 ms before
  - `method`: **0.029 ms** (29 us) vs 50–138 ms before
- Specs: `test/01_unit/compiler/mir/struct_param_common_readers_repro_spec.spl` (2/2 PASS) and `test/01_unit/compiler/mir/struct_param_common_readers_prevention_spec.spl` (2/2 PASS).
- Evidence: `doc/08_tracking/evidence/wB_lane2_struct_param_mir_2026-12-31.md`. Status moved `open -> verification_pending` awaiting rebuilt Stage-2 binary verification.
