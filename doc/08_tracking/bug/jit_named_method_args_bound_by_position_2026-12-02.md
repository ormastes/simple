# Seed JIT: named arguments on METHOD calls bound by position

- Date: 2026-12-02
- Found: reviewing PR #13492
- Seed: `bin/local/simple` sha256 `eca223acbab18f43` (`.seed-rev` 4cfb0b18038), cranelift-jit
- Status: fixed in the Rust seed (HIR lowering). PR branch `work/jit-named-method-args-20261202`; evaluation order fixed on `work/jit-named-arg-eval-order-20261202`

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

## Evaluation order (fixed 2026-12-02, PR branch `work/jit-named-arg-eval-order-20261202`)

**Symptom.** The interpreter evaluates arguments in SOURCE order and then binds
them by name. Once `bind_named_call_args` re-bound them into slot order, the JIT
evaluated them in DECLARED slot order. With a counting `g.next()`,
`pair(b: g.next(), a: g.next())` gave 21 on the interpreter and 12 on the JIT.
The same held for methods (`w.m(..)`), static methods (`W.s(..)`), three-slot
calls (231 vs 123), positional-then-named calls (132 vs 123), and named calls
that omit a defaulted slot (217 vs 127). Every row ran on
`engine=cranelift-jit demoted=no`. Baseline seed: `/home/yoon/.cache/seed-stage-rel1202b/simple`,
sha256 `3cef954b1bd4df77`, `.seed-rev` 8d3a622eff4 (which already includes #13499 and #13502).

**Fix.** The fix is in `keep_source_evaluation_order` (`hir/lower/expr/calls.rs`),
which runs at the end of `bind_named_call_args`. That one place covers free
functions, instance methods, static methods and the simd static path. Each
argument is classified as one of:

- **inert**: a literal or an immutable local. Nothing can change it.
- **pure**: a `var` local, a global, a field chain, a closure value, or a
  constructor literal of pure parts. It reads but has no effect.
- **impure**: everything else.

Two arguments conflict when their order flips, neither is inert, and they are
not both pure.

- **No conflict:** the call is returned unchanged. This is the common case, and
  the HIR is byte-for-byte what it was before.
- **Conflict:** every non-inert argument up to the last overtaken one is bound
  to a `LetIn` temporary, in source order. The rest stay inline in their slots.

The bindings wrap slot 0, the first argument the call evaluates, so a method
receiver is still evaluated first (`mkw(g).m(b: g.next(), a: g.next())` gives 32 3).

**Interaction with the todo 611 unbound-temporary release (#13502).**

- **Constructor literal.** It binds its impure FIELDS, never itself. When slot 0
  is a literal, the bindings go inside its first field, so the literal's
  `StructInit` is still the last instruction before the consuming call. The
  literal therefore stays the direct, unbound argument that `TempWalk` registers
  and `release_temp_objects` confirms from the emitted call, and it is still freed.
- **Slot-0 direct call.** Bindings that land in a slot-0 direct call go inside
  its first argument, so a fresh-factory result there
  (`w.plus(b: Pt(x: g.next(), y: 4), a: mk(g.next()))`) stays the direct
  argument the todo 611 temporary release frees.
- **No-conflict calls** are unchanged, so `h.plus(b: Pt(..), a: q)` frees exactly as before.
- **Overtaken fresh-factory result or `var` class local**
  (`w.plus(b: mk(g.next()), a: mk(g.next()))` or `w.plus(b: p, a: Pt(x: g.next(), y: 2))`):
  the overtaken argument is bound to (or mentioned by) a `LetIn` local.
  `LetIn` locals are disqualified from every release proof (`array_move.rs`
  scan and `bad` sets), and `Local(t)` is rejected by `is_temp`. The instance
  is never freed: a **documented leak**. It is never a double free or a
  use-after-free, because no path frees it.
- **Leak size**, measured by `test/fixtures/jit_named_arg_eval_order/rss.spl`
  over 500,000 calls: see "Evidence (evaluation order)" below.

## Evidence (evaluation order)
- **Red.** `test/01_unit/compiler/driver/jit_named_arg_eval_order_spec.spl` failed on the
  baseline seed (sha256 `3cef954b1bd4df77`, `.seed-rev` 8d3a622eff4) with `passed=2 failed=2`:
  the JIT example and the hardened example failed, the interpreter and RSS examples passed.
  The new Rust tests `hir/lower/tests/named_arg_eval_order_tests.rs` gave 3 failed and 3
  passed against the unpatched `calls.rs`. The 3 that passed are the "call unchanged" cases.
- **Green.** Staged seed `/home/yoon/.cache/seed-stage-argorder/simple`, sha256 `fc5bec30696578dcd613e30c17e281f27b22642b64ab760d8c6dd7731d2b4ad1`
  (`.seed-rev` `ab64c432151984e0d28b38d488b35206c467af1e`, `vulkan,cuda`).
  - `test/01_unit/compiler/driver/jit_named_arg_eval_order_spec.spl` gives `passed=5 failed=0`, plain and with `SIMPLE_MEM_HARDEN=1`.
  - Every fixture line matches the interpreter on `engine=cranelift-jit demoted=no`.
  - Rust unit tests (`simple-compiler`): `named_arg_eval_order_tests` 7/7,
    `control_flow_tests::named_*` 7/7, `positional_before_named_fills_slot_the_name_left_free` 1/1,
    `imported_default_metadata_tests::named_call_*` 3/3.
- **Verification specs**, both plain and `SIMPLE_MEM_HARDEN=1`:
  - `jit_named_arg_eval_order_spec` 5/0
  - `jit_named_method_args_spec` 4/0
  - `jit_lambda_early_return_spec` 6/0
  - `jit_two_trait_vtable_spec` 3/0
  - `jit_trait_class_body_method_spec` 4/0
  - `jit_block_object_release_spec` 11/0
  - `jit_receiver_object_release_spec` 12/0
  - `jit_factory_object_release_spec` 15/0
  - `jit_temporary_object_release_spec` 14/0
  - `harden_double_free_spec` 3/0

  All are identical plain and hardened. No run exited 86 (double free).
- **RSS** (`rss.spl`, 500,000 calls, JIT):
  - pure reorder: 0 kB (hardened: 0 kB / -1372 kB)
  - conflicting constructor literals: 0 kB / -1344 kB (still freed)
  - slot-0 fresh-factory result: 0 kB plain, 4 kB hardened (still freed)
  - overtaken fresh-factory result: ~31936-31944 kB (~64 B per call, documented leak)
  - overtaken `var` class local: ~30908-32012 kB (~62-64 B per call, documented leak)
- **GPU frame-memory** (`test/05_perf/gui/gui_retained_vulkan_frame_memory_spec.spl` with
  `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`): `1/0` (`frames=30 capacity_kb_per_frame=307 rss_kb_per_frame=-140 frame_kb=8000 mismatches=0 kept_changed=0 non_device=0 fallbacks=0 engines=1`).
- **`jit_*` sweep**, 77 specs, run before and after on `778a89b8836`: 62 OK and 15 ERROR both times.
  - Two specs changed verdict. The new spec went from ERROR to OK.
  - `test/01_unit/lib/nogc_sync_mut/jit/jit_sandbox_host_survival_spec.spl` failed 17/1 once on
    the new seed ("returns a memory trap for every allocation size the guest picks too large").
  - Rerun alone, that spec passed 18/0 in 5 of 6 runs on the new seed and 5 of 5 on the base.
    It is a huge-allocation timing case that does not use named arguments, so it was
    recorded as a flake and not treated as a regression from this change.
- **Remaining leak (open).** An overtaken fresh-factory class result or `var` class local in a
  conflicting named call is bound to (or mentioned by) a `LetIn` local and never released. Closing
  it means teaching the todo 611 temporary plan (`object_borrow.rs` `TempWalk`) to admit a
  single-use `LetIn` local bound to a fresh value and lent at a borrowed position.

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
