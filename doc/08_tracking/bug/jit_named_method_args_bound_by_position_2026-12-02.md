# Seed JIT: named arguments on METHOD calls bound by position

- Date: 2026-12-02
- Found: reviewing PR #13492
- Seed: `bin/local/simple` sha256 `eca223acbab18f43` (`.seed-rev` 4cfb0b18038), cranelift-jit
- Status: fixed in the Rust seed (HIR lowering). PR branch `work/jit-named-method-args-20261202`

## Symptom

With `fn m(a: i64, b: i64)` on a struct, `q.m(b: 2, a: 1)` ran `m(a=2, b=1)` on the JIT.
The interpreter binds by name and gives `m(a=1, b=2)`.

Minimal repro: `test/fixtures/jit_named_method_args/main.spl`. Each line prints `a*10+b`.
The expected value is 12 unless noted.

| case | JIT (baseline) | interpreter |
|---|---|---|
| `f(b: 2, a: 1)`, free function | 12 | 12 |
| `q.m(b: 2, a: 1)`, instance | 21 | 12 |
| `Q.s(b: 2, a: 1)`, static | 21 | 12 |
| `q.mm(b: 2, a: 1)`, `me` | 21 | 12 |
| `q.g(b: 2, a: 1)`, generic `g<U>` (prints b) | 1 | 2 |
| `q.tm(...)` / `via_trait<X: T>(q)`, trait | 21 / 21 | 12 / 12 |
| class body, `self.m(...)`, chained receiver, enum method | 21 | 12 |
| imported owner (`use qmod.{XQ}`) | 21 | 12 |
| `q.m(2, a: 1)`, positional before named | 21 | 12 |
| `q.d(a: 1)` with `b = 7` omitted | 13 (unfilled slot) | 17 |
| `q.d(b: 3, a: 1)` | 31 | 13 |
| `f(2, a: 1)`, free function | module demoted to the interpreter | 12 |
| `q.m(a: 1, c: 2)`, unknown name | `r=12` (silently bound) | `unknown argument 'c'` |
| `q.m(a: 1, a: 2)`, duplicated name | `r=12` | `function expects argument for parameter 'b', but none was provided` |

None of the method rows produced `[engine-demotion]`. The wrong values ran on
cranelift-jit (`SIMPLE_ENGINE_RECEIPT=1` showed `engine=cranelift-jit demoted=no`).

## Root cause

`src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`, `bind_named_call_args`,
maps named arguments onto declared slots. It was called only from `lower_call`,
and only for a directly named free function, whose names come from
`fn_param_names`. The two method-call paths never reordered:

- `lower_method_call_with_generics` (`expr/mod.rs`, the generic instance-method tail)
- `lower_static_method_call` (`expr/simd.rs`)

They passed `args_hir` in SOURCE order. They also filled defaults only for
all-positional calls, so a named call that omitted a defaulted slot left it unfilled.

There was no table of method parameter NAMES at all. `method_param_type_names`
holds types only, and enum and trait methods were not recorded anywhere.

`bind_named_call_args` was also single-pass. In `f(2, a: 1)` the positional `2`
took slot 0, then `a:` collided ("more than once or beyond its arity"). That was
a hard lowering error, so the whole module dropped to the interpreter. The
interpreter binds named arguments first and then fills the lowest unfilled
slots with the positional ones.

## Fix

- **Names table.** `Lowerer::method_param_names` is keyed `Owner.method`, with
  `self` excluded. It is filled by `record_method_param_names` for local
  impl/class/struct methods (via `record_method_param_type_names`), local enum
  and trait methods, and imported class/struct/impl methods
  (`record_imported_method_defaults`), enums and traits
  (`record_imported_method_names`). The collision rule matches
  `method_param_type_names`: a disagreeing second row empties the entry.
  Enum methods now also record their defaults, so a POSITIONAL enum-method call that omits
  a defaulted argument is now filled (`E.One.dm(1)` gives 17). Before, that slot was left
  unfilled. A non-constant enum default omitted at a call site is now a lowering error
  (the same rule free functions follow).
- **Method binder.** `bind_named_method_args` (`calls.rs`) is used by both method
  paths whenever any argument is named. It looks up names by the receiver's owner.
  If the owner has no row (for example a receiver typed only by a trait bound),
  it tries the bare owner (module path and generic arguments stripped). It then delegates to
  `bind_named_call_args`, which also fills omitted constant defaults. Another owner's row is adopted
  only when nothing at all is recorded for the receiver's owner (a trait-bound type parameter or an
  erased receiver), every `*.method` row agrees, and the call fills every slot, so no candidate's
  defaults are read. A known owner with no row for the method (for example a trait default method
  that is not overridden) never adopts a namesake's order; it gets the source-order-or-error rule below.
- **Unresolvable names.**
  - No declaration of `.method` is visible at all: source order is kept, as before.
  - Candidate declarations disagree, but source order equals declared order for
    every candidate: source order is kept, which is the by-name binding whichever
    method runs.
  - Otherwise: a lowering error. On the JIT that runs the module interpreted,
    which binds by name and prints its own error text. Under `native-build` it
    is a build error that asks for positional arguments. (measured: `native-build unknown_name.spl` gives rc=1 with
    `names unknown parameter `c``).

  This was chosen over a silent wrong bind.
- **Two-pass binder.** `bind_named_call_args` now binds all named arguments
  first and then fills positional ones, matching the interpreter. `f(2, a: 1)`
  now stays on the JIT.
- **`[u8]` checks after binding.** Once arguments are in slot order, the
  method-path `[u8]` checks are given `None` source arguments, so they do not
  re-map them through the names.

Unknown and duplicated names remain HIR lowering errors (`names unknown parameter`
and `passes parameter `x` more than once`). On the JIT the module is demoted and
the interpreter reports `unknown argument 'c'`, or `function expects argument for
parameter 'b', but none was provided`. So the user-visible text is the
interpreter's.

## Known remaining divergence (not fixed here)

**Evaluation order.** The interpreter evaluates arguments in SOURCE order. The
JIT evaluates them in DECLARED slot order once they are re-bound. Measured on the
baseline: `f(b: next(), a: next())` gave 34 on the JIT and 43 on the interpreter.
That free-function behaviour predates this change, and method calls now share it.

Fixing it means hoisting side-effecting arguments into `LetIn` temporaries in
source order. That changes the temporaries' release points, and the todo 611
lane (`mir/lower/object_borrow.rs`) is reworking those now, so it was not done
here.

## Evidence

- Red: `test/01_unit/compiler/driver/jit_named_method_args_spec.spl` on the
  baseline seed gave `passed=1 failed=3`.
- Green: staged seed `/home/yoon/.cache/seed-stage-namedargs/simple`, sha256 `9e7b499c4bd9573d`
  (`.seed-rev` 95b9744ed76, `vulkan,cuda`) gave `passed=4 failed=0`. The fixture runs on
  `engine=cranelift-jit demoted=no`, and every line matches the interpreter.
- Sweep: 205 specs (74 `jit_*_spec.spl` plus 131 specs that use named method args),
  run before (`eca223acbab18f43`) and after.
  - `bin/simple test` lane (mostly interpreted): 160 to 161 OK, with identical demotion counts.
    The one change is `jit_factory_object_release_spec` (12/3 to 15/0). That comes from the
    todo 611 seed commits between the baseline rev and this base, not from this fix (`b142bc15e76`, the only change to that spec in range).
- Native: `native-build main.spl --target aarch64-unknown-linux-gnu` with the staged seed prints
  every fixture line correctly. The baseline fails the same build on the HIR error.
- Re-sweep on the final seed: same verdicts. One exception, `test/03_system/feature/app/easy_fix_spec.spl`,
  hit SIGSEGV (rc=139) once under the 4-way parallel sweep. Run alone 3 times on each seed, it gives
  66/1 on both, so it is a load-dependent flake and not this change.
  - `SIMPLE_JIT_SPEC_ENTRY=1` cranelift-jit lane: same as above, and also
    `test/01_unit/compiler/mir/loop_resource_account_v1_spec.spl`. It aborted on the baseline
    (`called unwrap on Err`, rc=134) because `account.reserve(5, blocks: 1, edges: 2, output_bytes: 2)`
    skipped defaulted slots and was bound by position. It now gets 3/7. The remaining 4
    failures are `expect(account.snapshot()).to_equal(observed)` comparing struct POINTERS
    on the JIT; the interpreter passes 7/7. That is a separate JIT gap, filed as
    `jit_spec_struct_to_equal_fails_while_eq_true_2026-12-02.md`. No other spec changed verdict or demotion count.
- Rust: `hir/lower/tests/control_flow_tests.rs`
  (`named_method_args_*`, `positional_before_named_fills_slot_the_name_left_free`).
  `imported_default_metadata_tests::named_call_errors_instead_of_nil_padding` now
  uses `mk(a: 1, a: 2)` for the duplicate case, because `mk(1, a: 2)` is legal
  (a=2, b=1), as in the interpreter.
