# Seed JIT never frees short-lived class instances (2026-12-01)

Status: **Fixed for literal-bound locals** (branch `work/jit-class-instance-leak-20261201`),
**and for locals lent to a borrowing receiver or argument** (branch
`work/jit-leak-611-receivers-20261202`, section "Fix 2"), for class factory results and
method arguments ("Fix 3"), and for unbound temporaries and module-init
object locals (branch `work/jit-leak-611-temporaries-20261202`, "Fix 4").
Residual shapes are still open: see "Not covered" below and todo row 611.

## Symptom

During the GPU offload memory work, the seed JIT grew RSS by about 44-89 MB
per 1,000,000 short-lived class instances. The interpreter stays flat.
Minimal repro:

```simple
class Pt:
    var x: i64
    var y: i64

fn main():
    var sum = 0
    var i = 0
    while i < 1000000:
        val p = Pt(x: i, y: 1)
        sum = sum + p.x + p.y
        i = i + 1
    print "sum={sum}"
```

The growth is linear, about 72 bytes per instance. It comes from a 16-byte
`calloc` block plus its raw/transient registry entries.

## Root cause

On the JIT lane, a struct or class literal lowers to `MirInst::StructInit`.
`compile_struct_init` (`codegen/instr/closures_structs.rs`) turns that into
`rt_alloc(size)`, which returns a raw block tagged with bit 0. A vtable, if
present, sits at offset 0 of the same block.

Nothing frees that block before its transient scope ends, so a dead instance
lives for the rest of the module run:
- `MirInst::Drop` is a no-op for non-scalars.
- `emit_function_drops` drops only scalar locals.
- `rt_object_free` has no compiler caller.
- The proven-unique block-end release (S1/S2/S3, `mir/lower/array_move.rs`
  `block_release_locals`) only ever admitted scalar arrays and fresh strings.

## Fix

Struct and class locals now go through the same S1 proof as arrays
(`ReleaseScan.obj_init_ok`). A local is released when all of these hold:
- its single `Let` stores a `StructInit` of exactly the slot's type;
- the type is a `HirType::Struct` that is not a generic template and not
  `#[snapshot]`;
- every other mention is a read or write of one of its declared fields, at
  the declared field type (`object_field_access`);
- it is not captured by a closure and not re-assigned.

Any other mention makes it `bad`: an argument, a method receiver (including a
user `len()` and an index operator), an alias, a store into a field, array or
global, or a return.

Lowering adds two things:
- It confirms that the stored register is the `dest` of the `StructInit` it
  just emitted. That excludes `@inject` constructor calls and the
  `str(x)`/`int(x)` intercepts.
- The release itself is `Load(I64)`, `& !0x7`, `rt_free`. This reuses the
  existing allocator, so no new `rt_*` symbol is needed. The release runs at
  fall-through of the declaring list and on `break`, `continue` and `return`
  edges (the existing `ExitReleaseWalk`).

The summary scans (`deps` and `fresh`) are unchanged, so no array verdict
moves.

## Evidence

Baseline: `bin/local/simple`, sha256 prefix `b71aa5634bc1117e`. Control:
`simple.pre` (`da621d681a0a7d52`), the same source without the fix. Fixed:
staged seed `8d0baffe571c0588` (`SEED_FEATURES=vulkan,cuda`, built from this branch). Every run uses
JIT, `MemoryMax=12G`, and `/usr/bin/time` max RSS. Wall time and RSS are the
median of 3 alternated rounds.

| N instances | baseline | control | fixed |
|---|---|---|---|
| 1 | 36,428 KB | - | 36,684 KB |
| 1,000,000 | 107,748 KB / 0.27 s | 107,640 KB / 0.29 s | 36,556 KB / 0.16 s |
| 4,000,000 | 324,068 KB / 1.01 s | 323,960 KB / 1.00 s | 36,480 KB / 0.41 s |
| 1M, `p.sum()` method receiver (not covered) | 107,824 KB | - | 107,980 KB |

The interpreter on the baseline, at 1M instances, reached 33,132 KB in 4.68 s.

Red to green: `test/01_unit/compiler_core/interpreter/jit_block_object_release_spec.spl`
measures RSS growth over 500,000 instances against a 16,384 KB budget.
- Baseline: +31,968 KB, fail (the other 9 cases pass).
- Fixed: +0 KB, 11/11 on cranelift-jit (a trait-implementing class case is included; the baseline fails both RSS cases). It also passes 10/10 with
  `SIMPLE_MEM_HARDEN=1`, which poisons and quarantines freed blocks, so a kept
  instance that had been wrongly freed would read poison.

`mir/lower/tests/object_release_tests.rs` has 22 MIR-shape pins:
- one `rt_free` for each positive shape, including a trait-implementing class;
- two on a `continue` edge;
- zero for each escape: array, field, global, return, alias, call argument,
  method receiver, user `len()`, self-registering method, closure, `defer` (poisons the function), `&p.f` (Ref/PointerNew), re-assigned
  `var`, a call result, and the interpreter lane.

Regression runs:
- `jit_*` driver specs and the S1/S2/S3 array release specs: 109/109 on the
  fixed seed.
- `mir::` unit tests: 793 pass, plus 1 pre-existing parse failure
  (`deref_assignment_after_multiline_call_lowers_to_mir`, which fails in the
  parser before MIR).
- GPU offload perf specs (`test/05_perf/browser/web_frame_memory_spec.spl`,
  `web_vulkan_glyph_cap_rss_spec.spl`) pass on both binaries with
  **unchanged** numbers: array capacity per frame is identical (2,935 / 2,903 KB),
  RSS per frame within the documented ±10 MB run noise. Their per-frame growth
  is frame-sized arrays, not literal-bound class locals, so this fix does not
  move them. Both also pass under `SIMPLE_MEM_HARDEN=1` on the final seed
  (mismatches=0), which exercises releases inside real library code.

## Fix 2 (2026-12-02, todo 611): receivers and arguments of borrowing callees

A literal-bound local may now also be
- the receiver of `p.m(..)`, when the statically bound `T.m` only borrows
  `self`;
- argument `pos` of a direct call `f(.., p, ..)`, when every co-compiled
  definition of `f` only borrows that parameter.

The summary (`mir/lower/object_borrow.rs`, stored as
`BorrowSummary.obj_params`, JIT lane only, no AOP advice) marks a
parameter borrowed when every mention of it is the root of a field chain
(the site-J predicate `local_escapes_except`) or is itself lent, the same
way, to a borrowing callee. A greatest fixpoint handles recursion. Escapes:
storing it (array, field, global), returning it, binding it, passing it to
any other call shape (method argument, indirect call, extern, a
trait-typed or generic parameter), `&`, cast, closure/generator/future/actor
capture, a `mut`/`me` receiver, a property-setter target. Conservative
exclusions: generic or `#[snapshot]` types, generic/injected/async/contract
functions, builtin-shaped method names (`len`, `hash`, `get`, `push`, ...),
names codegen could bind to a module-qualified twin, and any `T.m` that
lowering would dispatch through a trait vtable
(`find_trait_for_method_on_receiver`).

Lowering re-checks every lend it relies on, in the releasing function AND
inside each summarized body: a lent receiver must come out of the final
`MethodCallStatic` arms naming a borrowing method (`last_plain_method`), a
lent argument the plain `MirInst::Call` of a borrowing function
(`last_plain_call`). Anything else is a hard `internal:` lowering error,
never a silent release (`MirLowerer::check_object_lend`).

Release emission is unchanged (S1 list end, `ExitReleaseWalk` exits), so
the inlined-`it` denial (#13451) still applies; pinned by
`test/fixtures/jit_lambda_early_return/it_loop_receiver_release.spl`.

Evidence (JIT, `MemoryMax=12G`, `/usr/bin/time`, median of 3 alternated
rounds, 1,000,000 instances). Baseline `bin/local/simple`
`dfb9e76b659f6126`; fixed: staged seed `b21eb90fe3654ff1`
(`SEED_FEATURES=vulkan,cuda`, this branch, not deployed).

| shape | baseline | fixed |
|---|---|---|
| receiver `p.sum()` | 107,856 KB / 0.24 s | 36,728 KB / 0.15 s |
| argument `take(p)` | 107,756 KB / 0.25 s | 36,592 KB / 0.16 s |
| field reads (Fix 1 control) | 36,212 KB / 0.16 s | 36,724 KB / 0.15 s |
| class factory `val p = mk(i)` (not covered) | 107,756 KB / 0.25 s | 108,272 KB / 0.24 s |

Red to green: `test/01_unit/compiler_core/interpreter/jit_receiver_object_release_spec.spl`
(500,000 instances, 16,384 KB budget). Baseline: receiver +31,964 KB,
receiver chain +32,004 KB, argument +48,400 KB, all three RSS cases fail
(9/12 pass). Fixed: +0 KB on all three, 12/12, plain and with
`SIMPLE_MEM_HARDEN=1`. Mutation check (summary forced to "everything
borrows" and the lowering re-check disabled, seed `16a769c7be36d35f`): 8
of the 9 escape cases fail plain. The trait-impl case counts intact
`g_sq[j].s == j` entries, so a freed-and-reused block fails it without
HARDEN. The trait-object parameter case stays green under the
mutation because the caller already refuses a lend whose argument type
differs from the parameter type (`Sq` into `Area`); the MIR pin
`keeps_argument_of_trait_typed_parameter` covers it. A first mutation
that kept the lowering re-check was refused at compile time by
`check_object_lend` (whole module fell back), which is the fail-closed
path working.

`object_release_tests.rs`: 37 MIR pins (receiver, chained receiver,
`continue` edge, value-struct receiver, trait-impl class receiver,
borrowed argument position; zero frees for every escape: global, field,
returned self, passed to a keeping function, closure capture, transitive
escape through the fixpoint, keeping function, trait-typed parameter,
method argument; plus a summary unit test). `mir::` unit tests: 830 pass,
1 pre-existing parse failure
(`deref_assignment_after_multiline_call_lowers_to_mir`).

GPU offload perf/memory specs (nvidia ICD, serialized under the GPU flock,
runs alternated B F F B, then F with `SIMPLE_MEM_HARDEN=1`):

| spec | baseline | fixed | fixed + HARDEN |
|---|---|---|---|
| `web_frame_memory` | pass, 19.5 / 26.2 s | pass, 20.6 / 25.1 s | pass, 43.0 s |
| `web_vulkan_glyph_cap_rss` | pass, 12.0 / 14.5 s | pass, 12.2 / 13.3 s | pass, 15.3 s |
| `gpu_offload_2d_perf` | pass, 13.8 s | pass, 14.2 s | - |
| `cuda_gui_frame_memory` | pass, 37.5 s | pass, 36.2 s | - |
| `gpu_offload_web_perf` (engine=interp, not exercised) | pass, 13.3 s | pass, 13.8 s | - |
| `gpu_offload_gui_perf` | FAIL | FAIL (pre-existing, same on baseline) | - |

`web_frame_memory` `capacity_kb_per_frame` is identical on both sides
(software 3225, vulkan 2935, cuda_vulkan 2903). `rss_kb_per_frame` is within
run-to-run noise (baseline software 7233-7456, vulkan 7919-8854, cuda_vulkan
10834-11013; fixed 5519-5886, 8220-8464, 10964-11616). Glyph-cap
`rss_kb_per_frame`: baseline 14066 / 12320, fixed 6046 / 10141, HARDEN 14112.
`mismatches=0` everywhere.


## Fix 3 (2026-12-02, todo 611): class factory results and method arguments

**Class factories.** `object_borrow::compute_fresh_objects` adds a
"returns a fresh, unaliased instance" summary (`BorrowSummary.fresh_objects`,
JIT lane, no AOP advice). A free function qualifies when every result leaf
(`return_leaves`) is one of these:
- a class literal of the return type;
- a plain call of another fresh factory. A greatest fixpoint handles this,
  so a recursive factory that bottoms out in literals qualifies;
- a local bound once to one of those two, whose other mentions are field
  chains or lends to borrowing callees (`collect_lends` plus the finished
  object-parameter summary).

The caller's S1 scan then treats `val p = f(..)` like a literal. Lowering
releases the local only when the stored register is the result of that
plain call (`last_plain_call`). Any other dispatch is not released and is
not an error.

These are excluded:
- value structs (`copies_as_value_struct`), which belong to
  `returned_struct_free`. The `Let` lowering also never block-releases a
  slot that the returned-struct pass frees, so no slot gets two frees;
- types with an `@inject` constructor;
- generic, async, contract and injected definitions;
- externs, function values, `$dupN` overloads, aliases and
  module-qualified twins (`QualifiedTails`).

The factory body is re-checked when it is lowered
(`arm_fresh_object_checks`). Its shape is re-derived from the tree actually
being lowered. Every result source must lower to its `StructInit` dest or
to a plain fresh call, and every lend of a result local is confirmed by
`check_object_lend`. An unconfirmed source is a hard `internal:` error.

**Method arguments.** `q.m(.., p, ..)` now lends `p` to position `pos + 1`
of the statically bound `Q.m`. This covers the caller scan
(`lent_method_arg`), the summary's lend collection, and the lowering
re-check, which now lists argument positions as well as the receiver.
#13482 gave no reason for leaving this out, and its PR body only lists
method arguments as an escape. The lowering path is the same
`MethodCallStatic` arm as for receivers, with no `any` boxing for object
parameters. Array and other non-object receivers (`keep.push(p)`) have no
key, so passing `p` to them is still an escape.

Evidence. All runs use JIT, `MemoryMax=12G` and `/usr/bin/time`. Each
figure is the median of 3 alternated rounds over 1,000,000 instances.
- Baseline: `bin/local/simple`, `eca223acbab18f43`, built from `4cfb0b18038`.
- Fixed: staged seed `84b7a1917c284d2d` (`SEED_FEATURES=vulkan,cuda`,
  `.seed-rev` `b142bc15e76`), not deployed.

| shape | baseline | fixed |
|---|---|---|
| factory `val p = mk(i)`, field reads | 108,480 KB / 0.26 s | 36,996 KB / 0.16 s |
| factory result as receiver `p.sum()` | 108,400 KB / 0.25 s | 36,996 KB / 0.15 s |
| method argument `a.plus(b)` (two literals) | 108,424 KB / 0.35 s | 36,996 KB / 0.24 s |
| field reads (Fix 1 control) | 36,800 KB / 0.16 s | 36,992 KB / 0.15 s |

**Red to green.** The spec is
`test/01_unit/compiler_core/interpreter/jit_factory_object_release_spec.spl`:
500,000 instances against a 16,384 KB budget.
- Baseline: factory +31,968 KB, local-bound factory +32,008 KB, method
  argument +48,392 KB, so 12 of 15 pass (re-measured on the committed spec file).
- Fixed: +0 KB on all three, 15 of 15 pass, both plain and with
  `SIMPLE_MEM_HARDEN=1`.

**Mutation check.** Seed `79a04d79a8354dd2` forces the fresh summary to
admit every eligible factory, disables the factory re-check, and forces
method-argument borrows with the argument re-check off. Each negative case
was run alone:
- 10 of 12 fail WITHOUT HARDEN.
- Global, array, field, alias, closure, trait-impl method and
  method-keeps-argument read clobbered values.
- Cached, registry and recursive-cached abort with glibc `double free
  detected in tcache 2`. With HARDEN the same three report `double free of
  block`.
- Two stay green because gates the mutation keeps exclude them: the
  generic factory (`borrow_summary_def_ok`) and a push onto an array
  receiver (no receiver key).

**MIR pins.** `object_release_tests.rs` now has 53 pins:
- releases: factory literal, local-bound, forwarding, recursive and
  branching factories; a factory result lent on or passed as a method
  argument; `p.plus(q)` frees both locals; `p.plus(p)`;
- keeps (zero frees) for global, array, field, cached, registry, alias,
  parameter, keeping function, keeping method, method-stored argument,
  closure, recursive-cached, factory-through-keeper, extern and
  trait-typed results; a method argument the method stores; an
  array-receiver argument;
- a value-struct factory gets exactly 1 free;
- the interpreter lane gets 0 frees;
- a summary unit test.

`mir::` unit tests: 846 pass, plus the 1 pre-existing parse failure
(`deref_assignment_after_multiline_call_lowers_to_mir`).
`compiler/tests/returned_struct_free.rs`: 15 of 15 pass.

The `it` denial still applies. `test/fixtures/jit_lambda_early_return/it_loop_receiver_release.spl`
now also binds `c = mk(..)` and lends it as a method argument after the
early `return`. `jit_lambda_early_return_spec` passes 6 of 6, plain and
with HARDEN.

The full `jit_*` spec sweep (74 files) gives 60 passes on the fixed seed.
The 14 failures fail with identical counts on the baseline.

Spec note: in the spec module a factory named `mk` was never summarized,
because one of the conservative exclusions (most likely a co-compiled
module-qualified twin) dropped it. The leak therefore stayed, which is the
fail-safe direction. The spec names its factory `make_pt`. The cause was not pinned
down. A candidate is the skia free function `_mk`
(`porter_duff.spl`): under `QualifiedTails`, a module-qualified spelling
that ends in `___mk` has the `__` tail `mk`. If that is the cause, the
over-match limits reach in real modules for short factory names. The
`it`-denial fixture names its factory `make_pt` for the same reason.

GPU frame-memory specs (nvidia ICD, serialized under the GPU flock, runs
alternated B F F B). All 12 runs pass. Each has exactly one
`[engine-demotion] reason=hybrid-interp-splice` line, an extern splice only,
naming the same set of externs on both seeds: 64 for the GUI spec, 65 for
the two web specs. No log has a `internal: class factory` refusal.

| spec | baseline | fixed |
|---|---|---|
| `gui_retained_vulkan_frame_memory` | pass; capacity 307; rss/frame 243, 582 | pass; capacity 307; rss/frame 875, 607 |
| `web_frame_memory` | pass; capacity 3225/2935/2903; rss/frame 6685-12294 | pass; identical capacity; rss/frame 5859-11244 |
| `web_vulkan_glyph_cap_rss` | pass; rss/frame -1144-12710 | pass; rss/frame 7148-14201 |

Capacity per frame is identical on both seeds. RSS per frame moves inside
the documented run-to-run noise in both directions. `mismatches=0`
everywhere.
With `SIMPLE_MEM_HARDEN=1` on the fixed seed, `web_frame_memory` and
`gui_retained_vulkan_frame_memory` both pass, with `mismatches=0`, no
double free, and no `object release proof` or `class factory` refusal. The
baseline and fixed logs have no `jit-bail` lines.

## Fix 4 (2026-12-02, todo 611): unbound temporaries and module-init loops

**Unbound temporaries.** A temporary is a class literal (`Pt(x: i, y: 1)`)
or a fresh-factory call (`make_pt(i)`) that no name binds. It is freed from
its REGISTER right after its direct consumer, when that consumer is one of
these:
- a field read: `Pt(..).x`, `make_pt(i).y`, also inside an interpolation
  (`"{Pt(..).x}"`);
- a borrowing receiver: `Pt(..).sum()`, where the statically bound `T.m`
  borrows `self`;
- a borrowing argument: `take(make_pt(i))` or `h.plus(Pt(..))`;
- a discarded factory call statement: `make_pt(i)` alone. This reuses
  `returned_struct_free::collect_discarded_calls`, so a tail value is never
  freed.

The plan is `object_borrow::compute_temp_object_releases`. It reuses the
borrow and fresh-factory summaries (`object_param_borrows`,
`returns_fresh_object`, `receiver_method_key`) and the class gate of the
factory summary, so value structs and `@inject` types are excluded. These
are never walked:
- functions that suspend or run transient-scope control;
- lambda, generator, future, actor and `defer` bodies;
- the operand of `&` or pointer creation;
- assignment targets;
- statements spliced directly into a list that opens an inlined sspec
  example. This is the #13451 `it` denial; nested lists are still walked.

Lowering re-checks every release, and anything unconfirmed is simply not
freed (a leak, never an error or a wrong free):
- `record_temp_object`: the temporary's register must be the `StructInit`
  just emitted, or the plain call of the fresh factory. A second lowering of
  the same node poisons the entry.
- `release_temp_objects`: the register must be an operand of the
  instruction that defined the consumer's result. That is the `FieldGet`
  object, or a `Call`/`MethodCallStatic` naming the plain callee. Every
  position where the register appears must be borrowed in the summarized
  signature.

The position is read from the EMITTED instruction, not from the HIR
argument order. This lane does not touch argument-order code (the JIT
named-argument lane does).

The release is `& !0x7` then `rt_free`, the same sequence as a block-end
local release. There is no slot, so a path that skips the temporary
(an early `return`, an inlined `it` jump) can only leak.

Negative shapes:
- `Pt(..).ident().sum()`, where `ident` returns `self`. The inner receiver
  is not borrowed, and a method result is never a temporary source, so
  nothing is freed and nothing is freed twice.
- `same(Pt(..)).x`, with `fn same(p) -> Pt: p`. The argument is not
  borrowed and `same` is not fresh.

**Module-init loops.** Top-level loops never reach a module-init function
on the JIT:
- In a `main`-less spec (`SIMPLE_JIT_SPEC_ENTRY=1`), `synthesize_spec_main`
  moves them into `main`, where they were already released. Measured: an
  `rt_free` in the MIR dump, and peak RSS flat from 4k to 4M iterations.
- A module with `fn main` falls back to the interpreter, or silently skips
  the loop: `seed_module_top_level_loop_skipped_with_main_2026-12-02.md`.

The synthesized `__module_init_*_dynamic` / `__dyninit_part_*` functions
hold only `Assign { Global }`. Their `Let`s come from expressions inside a
global's initializer. For example:

```simple
val H = if true:
    var s = 0
    while ...:
        val p = Pt(..)
        s = s + p.x
    s
```

Before this fix, such a loop leaked: 324,836 KB at 4M iterations.
`block_release_locals` now admits object locals (`obj_init_ok`) in
module-init functions. A store into a global is an escape there as
anywhere. Array and string locals keep the module-init gate.

**Evidence.** All runs use JIT, `MemoryMax=12G` and `/usr/bin/time`. Each
figure is the median of 3 alternated rounds (B F F B B F) over 1,000,000
iterations.
- Baseline: `bin/local/simple`, `eca223acbab18f43` (built before Fix 3).
- Fixed: staged seed `77b760f8bf908b9b` (`SEED_FEATURES=vulkan,cuda`,
  `.seed-rev` `cc2e5152f86`, before the merge of release/1.0.0 into the
  branch; that merge touched no `mir/lower` file), not deployed.

| shape | baseline | fixed |
|---|---|---|
| `Pt(x: i, y: 1).x` | 108,840 KB / 0.24 s | 36,676 KB / 0.13 s |
| `Pt(x: i, y: 1).sum()` | 108,616 KB / 0.25 s | 36,960 KB / 0.13 s |
| `take(make_pt(i))` | 108,436 KB / 0.23 s | 36,944 KB / 0.12 s |
| discarded `make_pt(i)` | 108,556 KB / 0.24 s | 36,812 KB / 0.13 s |
| `print(make_pt(i).x)` (stdout to `/dev/null`) | 107,928 KB / 0.80 s | 36,936 KB / 0.68 s |
| loop in a global initializer (module init) | 108,560 KB / 0.23 s | 36,840 KB / 0.13 s |
| field reads of a local (Fix 1 control) | 36,736 KB / 0.13 s | 36,952 KB / 0.13 s |

**Red to green.** The spec is
`test/01_unit/compiler_core/interpreter/jit_temporary_object_release_spec.spl`:
500,000 iterations against a 16,384 KB budget.
- Baseline: field +63,944 KB, lent +64,016 KB, method argument and
  discarded call +96,792 KB, so 11 of 14 pass.
- Fixed: +0 KB on all three, 14 of 14 pass, plain and with
  `SIMPLE_MEM_HARDEN=1`.

The sibling specs also pass on the fixed seed, plain and with HARDEN:
- block 11/11, receiver 12/12, factory 15/15;
- `jit_lambda_early_return_spec` 6/6. Its fixture
  `it_loop_receiver_release.spl` now also has a literal receiver, a factory
  argument and a literal field read after the early `return`.

**Mutation check.** Seed `02b4eff217ffd8e2` (deleted after the run) forces the guard off:
- any class-typed call counts as a source;
- every lend counts as borrowed, in the plan and in the lowering re-check.

Each negative case was run alone as a program. 7 of 11 fail WITHOUT
HARDEN:
- keeping function, keeping method, keeping receiver, returned-through-a-
  function and chain-through-`ident` read clobbered values;
- the trait-impl case loses 1000 intact entries;
- `same(Pt(..)).x` aborts with glibc `double free detected in tcache 2`
  (exit 134). With HARDEN it reports `double free of block` (exit 86).

The other 4 cases stay green because they are no consumer shape even with
the guard off: array push (no receiver key), field store, global store,
whole-object interpolation.

**MIR pins.** `object_release_tests.rs` gains 14 pins:
- releases: literal and factory field reads, borrowing receivers, borrowed
  arguments (function and method), receiver plus argument (2 frees), a
  discarded factory call, a `Box2(cell: make(..)).cell.x` chain (outer
  only), and an interpolated field read;
- keeps: a keeping function or method, array, global and field stores,
  keeping and `self`-parking receivers, `ident()` chains, an identity
  function, escaping factories, trait-typed and transient-scope receivers,
  a closure-returning receiver, whole-object interpolation, a returned
  temporary and a tail factory value;
- the interpreter lane gets 0 frees;
- module init: 1 free for a loop object local, 0 when it reaches a global,
  and 0 array frees.

`mir::` unit tests: 860 pass, plus the 1 pre-existing parse failure
(`deref_assignment_after_multiline_call_lowers_to_mir`).

**`jit_*` sweep.** 75 files. Fixed: 61 pass; baseline: 59 pass. The two
extra baseline failures are the new spec (red by design) and
`jit_factory_object_release_spec` (12/15): the baseline `eca223acbab18f43`
predates Fix 3 (#13492). The other 14 failures are the same files with the
same counts on both seeds. Exact pre-change control: the MIR pins on the
unchanged lowering (58 pass; 9 of the 14 new pins fail).

**GPU frame-memory specs** (nvidia ICD, serialized under the GPU flock).
All runs pass with `mismatches=0`. Each has exactly one
`[engine-demotion] reason=hybrid-interp-splice` line, naming the same
extern set on both seeds (64 for the GUI spec, 65 for the web specs). No
log has a `double free` or an `internal:` line.

Runs were alternated B F, then B F again, then F with HARDEN. Wall times
are from the second round, where both sides ran through the test daemon.
The first fixed round ran "directly" while the `jit_*` sweep held the
daemon, so its times are not comparable.

| spec | baseline (round 2) | fixed (round 2) | fixed + HARDEN |
|---|---|---|---|
| `gui_retained_vulkan_frame_memory` | pass, 14.2 s; capacity 307; rss/frame 829, 272 | pass, 14.8 s; capacity 307; rss/frame -173, 515 | pass; rss/frame 673 |
| `web_frame_memory` | pass, 25.1 s; capacity 3225/2935/2903; rss/frame 4761-11283 | pass, 25.5 s; identical capacity; rss/frame 4756-11970 | pass; rss/frame 5775-12445 |
| `web_vulkan_glyph_cap_rss` | pass, 20.3 s; rss/frame 6632-15453 | pass, 19.3 s; rss/frame 4204-10665 | pass; rss/frame 11968-13916 |

RSS per frame moves inside the documented run-to-run noise. These specs'
per-frame growth is frame-sized arrays, not class temporaries.

## Not covered (still leaks)

These shapes still leak (todo 611, narrowed 2026-12-02):
- lends to a trait-typed, generic, `mut`/`me` or extern parameter, to an
  array/builtin receiver, or to a callee that lets the instance escape (by
  design: these are escapes);
- unbound temporaries of a VALUE struct (`V(a: 1, b: 2).a`), and class
  temporaries whose consumer is not a field read or a borrowing call
  (`print(mk(i))`, `"{C(1)}"`, an operator or builtin method);
- static or method factories (`C.make(..)`, `self.build()`): only free
  functions are summarized;
- factories whose result reaches the tail only through an `if` STATEMENT
  (`if c: A(..) else: mk(..)` as the last statement). `return_leaves` does
  not enumerate those; an explicit `return` or an `if` expression works;
- the site-J entry copy of a VALUE-struct parameter that the callee lends on
  (`struct_param_copy_escapes` does not consult the borrow summary, so that
  copy is kept, never freed);
- array and string locals in a module-init function (only object locals
  were admitted, Fix 4);
- the field values an instance holds when it is freed. Only the block itself
  is released; a heap field value stays allocated.

This is the same design item as
`caret_cs_jit_lane_never_frees_rss_growth_2026-11-14.md`.

Related: `seed_jit_field_store_array_copy_never_freed_2026-11-04.md`,
`web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`,
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`.
