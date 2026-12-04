# Seed JIT never frees short-lived class instances (2026-12-01)

Status: **Fixed for literal-bound locals** (branch `work/jit-class-instance-leak-20261201`),
**and for locals lent to a borrowing receiver or argument** (branch
`work/jit-leak-611-receivers-20261202`, section "Fix 2"), for class factory results and
method arguments ("Fix 3"), and for unbound temporaries and module-init
object locals (branch `work/jit-leak-611-temporaries-20261202`, "Fix 4"), and for
literal heap field values and static/method factory results (branch
`work/jit-leak-611-heapfields-20261203`, "Fix 5").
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

## Fix 5 (2026-12-03, todo 611): heap field values, static and method factories

**Heap field values.** Fixes 1 to 4 free the instance's block only. A field
that holds an array, a string or another instance stayed allocated:
`val b = Bag(items: [i, 2, 3, 4], n: 1)` leaked the array on every
iteration.

The block proof cannot be reused for this. It says where the BLOCK goes,
not where a field value goes:
- `object_field_access` accepts every `p.f` read, so `g = b.items`,
  `return b.items` and `keep(b.inner)` are legal on a released local;
- a callee that "borrows" `p` may store `p.f` anywhere;
- a "fresh" factory may return `Outer(inner: self, n: 1)`.

So field values have their own, narrower plan
(`object_borrow::owned_fields_of_local`). A released local also frees a
field value when all of these hold:
- the local's `Let` binds a constructor literal (not a factory result);
- the field's initializer is itself fresh and of the declared field type:
  a scalar array literal (`[a, b]`, `[0; n]`), a fresh string
  (`is_fresh_string_expr`: an interpolation, a concatenation, a scalar
  `to_text()`), or a nested class literal (recursively). A local, a
  parameter, a global, a place, a call result and a plain string literal are
  shared, never owned;
- the local is never mentioned whole: not lent, bound, stored, returned;
- every field chain that yields a non-scalar is consumed in place: the base
  of a scalar index read or write on a scalar array, or the receiver of
  `len` / `char_count` / `byte_len` on a scalar array or a string. Any other
  use of such a chain (bound, stored, returned, passed, used as a receiver,
  iterated, interpolated, assigned to) removes the field it starts with.

Scalar reads and writes through a chain (`o.inner.x`, `b.n = 4`,
`b.items[0] = 9`) hold nothing and are allowed.

Lowering confirms again; anything unconfirmed is not freed (a leak, never
a wrong free):
- `lower_struct_init_expr` records, for each `StructInit`, the fields whose
  register was stored exactly as the initializer lowered
  (`struct_init_raw_fields`). A boxed, unboxed or value-copied field is not
  recorded. A value-struct field is copied on store, so it never qualifies.
- At the `Let`, `confirm_owned_fields` keeps a planned field only if it was
  stored raw. A nested object field must itself be a recorded `StructInit`
  (an `@inject` constructor call is not).
- At release (`emit_owned_field_releases`), each value is read through a
  synthesized `FieldAccess`, so the layout is the one every other field
  read uses (vtable header included). Children are freed first:
  `rt_array_free` for an array, `Drop` for a string, untag and `rt_free`
  for a nested block; then the existing `rt_free` of the outer block. This
  runs at the list end and on `break` / `continue` / `return` edges, since
  it sits inside the existing object release.

**Static and method factories.** The fresh-object summary held only plain
function names. It now also holds `T.m`
(`object_borrow::fresh_factory_name_ok`):
- a static method (`Pt.make(i)`), which the HIR already lowers to a direct
  `Call` of the global `Pt.make`; every existing consumer of the summary
  (bound local, temporary, discarded call, factory-through-factory) picks
  it up and confirms it through `last_plain_call`, as before;
- an instance method (`q.twin()`, `self.twin()`) whose `self` is exactly
  `T` and which lowering binds statically (no trait vtable). A `Let` bound
  to such a call is released when the stored register is the
  `MethodCallStatic` of that name. The `MethodCall` arm now records that
  (`last_method_result`); before, the record was taken only when a receiver
  was lent, so a `Let`-side check could never have matched.

`T` must name a non-generic object type. `m` must not be a name lowering
or codegen may bind elsewhere: the `RECEIVER_DENY` list (`new`, `clone`,
`get`, ...), `to_*`, and the suffix-matched string intrinsics (`trim`,
`appended`, ...). A method factory result that no name binds
(`q.twin().x`) is still not released.

**Evidence.** All runs use JIT, `MemoryMax=12G` and `/usr/bin/time`. Each
figure is the median of 3 alternated rounds (B F F B B F) over 1,000,000
iterations.
- Baseline: staged seed `530a69f785834094`, built from this branch's base
  (`48c233b9502`, `.seed-rev` `845c6d58184`), `SEED_FEATURES=vulkan,cuda`.
- Fixed: staged seed `1ad76b97d84f757e` (`.seed-rev` `3705ac20487`, the
  merge of release/1.0.0 into this branch; an earlier build `22ba4ac102c7b34b`
  at `f889be7d689` gave the same verdicts; same
  features), not deployed.

| shape (1,000,000 iterations) | baseline | fixed |
|---|---|---|
| `Bag(items: [i, 2, 3, 4], n: 1)`, index and `len` reads | 113,596 KB / 0.89 s | 34,576 KB / 0.30 s |
| `Named(name: "n{i}", n: 1)`, `name.len()` | 119,804 KB / 0.87 s | 34,620 KB / 0.54 s |
| `Outer(inner: Pt(x: i, y: 1), n: 1)`, `o.inner.x` | 94,668 KB / 0.35 s | 20,972 KB / 0.25 s |
| `val p = Pt.make(i)` | 94,280 KB / 0.34 s | 23,480 KB / 0.14 s |
| `val q = Pt(..)`, `val p = q.twin()` | 94,620 KB / 0.36 s | 21,224 KB / 0.23 s |
| field reads of a `Pt` local (Fix 1 control) | 36,492 KB / 0.13 s | 34,560 KB / 0.12 s |

Frame-sized owner, 20,000 iterations, two `[0; 4096]` buffers (64 KB) per
instance:

| shape | baseline | fixed |
|---|---|---|
| `var f = Frame(pixels: [0; 4096], depth: [0; 4096], w: 64)`, element stores and reads | 1,313,428 KB / 3.59 s | 29,060 KB / 0.10 s |
| `var eng = Eng.create(64)`, `eng.clear(i)`, `eng.checksum()`, `eng.shutdown()` (NOT covered) | 1,330,332 KB / 0.73 s | 1,329,292 KB / 0.87 s |

The second row is the per-frame engine shape (a factory-built instance lent
to its own methods). Fix 5 does not release its buffers; see "Not covered".

**Red to green.** The spec is
`test/01_unit/compiler_core/interpreter/jit_heap_field_object_release_spec.spl`:
500,000 or 1,000,000 iterations against a 16,384 KB budget.
- Baseline: 15 of 26 pass on the run quoted here. A rerun passed 16: the
  array-field case grew only 14,840 KB over 500,000 iterations, so it and
  the continue-edge case now run 1,000,000. The positive cases fail: frame buffers
  +127,464 KB, array field
  +36,400 KB, string field +41,164 KB, nested field +31,964 KB, two-level
  literal +107,344 KB, continue edge +30,100 KB, static factory +48,388 KB,
  static factory local +31,256 KB, method factory +96,792 KB, method on
  `self` +31,252 KB, static temporary +31,256 KB.
- Fixed: +0 to +4 KB on all 11, 26 of 26 pass, plain and with
  `SIMPLE_MEM_HARDEN=1`.

The sibling specs also pass on the fixed seed, plain and with HARDEN, with
no `double free` and no `internal:` line: block 11/11, receiver 12/12,
factory 15/15, temporary 14/14, `jit_lambda_early_return_spec` 6/6,
`jit_two_trait_vtable_spec` 3/3, `jit_named_method_args_spec` 4/4,
`harden_double_free_spec` 3/3 (its own fixture prints the one expected
`double free` line).

**Mutation check.** Seed `6cc3cecc3294d57d` (deleted after the run) turns
the analysis guards off: every array, string or class-typed field of the
literal counts as owned, and the usage walk removes nothing. The lowering
confirmation stays on. Each negative case was run alone as a program, plain
and with HARDEN. On the fixed seed all 10 print the exact value in both
modes. On the mutated seed 7 of 10 fail:
- field stored to a global, field returned, nested instance stored to a
  global, nested instance kept by its own method, parameter string: wrong
  values (for example 1000 or 981 for 2015);
- parameter array: SIGSEGV in both modes;
- lent instance whose callee parks the field: SIGSEGV plain, 981 with
  HARDEN.

Three stay green because the lowering confirmation or an older rule
decides them, not the mutated guards (the reason was not traced further for
the replaced field): the string-literal field (dropping a
literal is a no-op), the field replaced by a shared array, and the method
factory result holding its receiver (not a literal `Let`).

**MIR pins.** `mir/lower/tests/heap_field_release_tests.rs`, 41 pins:
- frees: array literal and `[0; 8]` fields (1 `rt_array_free`), a fresh
  string (one more `Drop` than the kept shape), a nested literal (2
  `rt_free`), a two-level literal (2 blocks, 1 array, 1 string), scalar
  element and scalar field stores, a `continue` edge, and the order (array
  before its block, read through `FieldGet`, no `rt_array_copy`);
- keeps (block only): a field value stored to a global, bound, passed or
  iterated; a field from a parameter or a local array; a string literal
  or parameter; a nested instance stored, used as a receiver or built by a
  factory; a lent instance; a replaced field; a value-struct field; an
  array of objects; the interpreter lane (0 frees);
- factories: static (literal, local, through another static factory),
  method (on a global, on a released receiver, on `self`), static
  temporaries; kept for a caching or registering static factory, a method
  returning `self` or keeping its result, a denied name (`clone`, `to_pt`),
  a virtual trait call, and a result the caller stores.

`mir::` unit tests: 902 pass, plus the 1 pre-existing parse failure
(`deref_assignment_after_multiline_call_lowers_to_mir`).

**`jit_*` sweep.** 88 files (`git ls-files 'test/**/jit_*_spec.spl'`), plain,
on both seeds: 66 pass on each. The per-file results are identical except
for the new spec (baseline red, fixed green) and
`jit_sandbox_host_survival_spec`, whose "memory trap for every allocation
size" example is flaky on BOTH seeds (3 reruns: fixed 17/18, 17/18;
baseline 18/18, 17/18). No log on either seed has a `double free` or an
`internal:` line, so no summarized factory was refused at lowering.

**GPU frame-memory specs** (real library code, nvidia ICD, serialized under
the GPU flock): `gui_retained_vulkan_frame_memory`, `web_frame_memory` and
`web_vulkan_glyph_cap_rss` pass on the baseline, on the fixed seed and on
the fixed seed with `SIMPLE_MEM_HARDEN=1`. Every run reports `mismatches=0`
and one `[engine-demotion]` line; none has a `double free`, `internal:` or
exit-86 line. So the static and method factories of `src/lib` that are now
summarized lower without a refusal and free nothing that is still read.
These specs do not measure the engine-per-frame growth.

**In-development spec.**
`test/01_unit/compiler_core/interpreter/jit_engine_shape_object_release_spec.spl`
(`@tag:in-development`, tracks todo 611) pins the engine shape: 2,000
frames grow RSS by 118,368 KB on the baseline and 95,428 KB on the fixed
seed against a 16,384 KB budget. It fails on both, as intended, until the
field values of a factory-built, lent instance are released. (Green since
Fix 6; the tag is removed.)

## Fix 6 design (2026-12-03, todo 611): field values of a factory-built, lent instance

Target shape: `var eng = Eng.create(64)`, `eng.clear(i)` (a `me` method),
`eng.checksum()`, `eng.shutdown()`, then `eng` dies. Fix 5 frees a field
value only for a literal-bound, never-lent local. This design adds three
summaries, all computed from HIR before lowering, in
`object_borrow.rs`.

**S-a. `me` receivers are borrowers.** `compute_object_borrows` dropped
every mutable parameter, so a local lent to a `me` method was not even
block-released. A mutable `self` (position 0, of the owner type) is now
admitted when the owner is a class handle. A value struct stays excluded
(its receiver handling was not analysed). The escape walk is unchanged:
`self = ..`,
binding, storing, returning or passing `self` on to a non-borrower is still
an escape. Other `mut` parameters stay excluded.

**S-b. Field-keep summary: (callee, parameter position) -> dirty fields.**
For each borrowed object parameter, the top-level fields whose value the
body may hold or replace. A field is dirty when any field chain rooted at
the parameter that starts with it is used other than in place. "In place"
is the Fix 5 rule: a scalar read or write through the chain, the base of a
scalar index read or write on a scalar array, the receiver of `len` /
`char_count` / `byte_len`. Bound, stored, returned, passed, pushed, used as
a receiver, iterated, interpolated or assigned to (`self.buf = []`) is
dirty. A bare mention of the parameter must be a lend to a borrowing
callee; the lend adds that callee's dirty set. Anything else (or a mention
the walk cannot classify) makes every field dirty.
- A method body may read a receiver field bare (`buf` for `self.buf`,
  rewritten only at lowering by `receiver_field_rewrite`). So every
  `Global(name)` in a body with a `self` parameter that names a field of
  the receiver type makes that field dirty.
- Fixpoint: least fixpoint on dirty sets (start from each body's own dirty
  set, add callee sets until stable). This is the greatest fixpoint on
  "kept", so recursion is fine. The object-parameter summary (greatest
  fixpoint, as before) is settled first; a parameter that is not borrowed
  has no entry, and a lend to it is "all dirty".
- Every co-compiled definition of a name contributes (union).

**S-c. Factory owned fields: factory -> fields it fills with fresh values.**
For each fresh-object factory (`compute_fresh_objects`), the meet over all
definitions and all result leaves of:
- a constructor literal leaf: `owned_literal_fields` (Fix 5: scalar array
  literal, fresh string, nested class literal, at the declared type);
- a call of another fresh factory: that factory's owned fields;
- a result local: the owned fields of its `Let` source, minus the fields
  the factory body itself dirties through that local (the S-b walk rooted
  at the local, its lends included).
Greatest fixpoint: start unknown (top), meet until stable; a factory that
is still unknown at the end owns nothing. The meet keeps a field only when
index, type and kind agree (nested object fields are met recursively).

**Caller.** A released object local owns
`source fields  minus  own dirty uses  minus  dirty(callee, pos) of every lend`,
where the source is its literal (Fix 5) or the owned fields of the fresh
factory its `Let` calls (static or method factory). The local may now be
lent; every lend must be to a borrowed position.

**Soundness conditions.** A field value is freed at the local's release
only if all of these hold:
1. the block is uniquely held by the local (existing block proof: fresh
   source, every other mention a field chain or a lend to a borrower);
2. the value in the field at creation was fresh and held by nothing else
   (S-c, or the literal rule);
3. no code that can reach the block copied the value out or replaced the
   field: the caller's own uses, and the body of every callee the block is
   lent to, transitively (S-b). Only those bodies can reach the block, by 1.
So at release the field still holds the creation value and is its only
holder.

**Lowering confirms; an unconfirmed plan is a leak, a broken summary is a
refusal, never a wrong free.**
- Caller `Let`: the stored register must be the plain call (or
  `MethodCallStatic`) of the summarized factory, as for the block.
- Each lend: `check_object_lend` (existing) already requires the call to
  reach the summarized body.
- Factory body: each literal result source must have stored the summarized
  fields raw (`struct_init_raw_fields`, the Fix 5 confirmation). The
  summary's gates imply this statically (declared type equal, not a value
  struct, no `@inject` constructor), so a failure is an `internal:` error,
  like the existing fresh-factory checks.
- Callee body: the S-b walk is run again on the tree actually lowered
  (after `receiver_field_rewrite`); a dirty field the summary does not
  list is an `internal:` error.

**Demotes to "no release" (leak).** A `mut` non-receiver parameter, a
value-struct receiver, a trait-typed / generic / virtual / extern callee;
a factory with a non-literal field initializer (a parameter, a local, a
call result, a plain string literal); a factory result that is not a
literal, a fresh-factory call or a result local (a `Result`/`Option`
unwrapped by `match`, an `if` statement tail); a field that any reachable
body binds, stores, returns, passes, iterates, pushes to, uses as a
receiver or assigns; a field of trait, `Option`, dict or object-array
type; AOP advice, suspension, transient-scope control.

**Product reach (measured before implementing).** This does NOT reach
`ide_render_gui_frame`'s one-shot `Engine2D`
(`gpu_4k_sweep_probe` `ide_oneshot`, software, 1920x1080, base seed
`35d215c0`: `cap_kb_per_frame=16474`, one framebuffer per frame). Four
independent blockers, each a demotion above:
1. `Engine2D.create_with_backend` returns through
   `match created: Ok(eng): return eng` on a `Result`: not a fresh factory;
2. the framebuffer is not a direct field: it is `SoftwareBackend.buf`
   behind `backend: RenderBackend` (trait-typed) and
   `software_backend: SoftwareBackend?`;
3. the same backend instance is stored in two fields of the engine;
4. `SoftwareBackend.shutdown()` does `self.buf = []`, so at release the
   field no longer holds the framebuffer.
Blocker 4 means no release-at-death analysis can free it; the buffer has to
be released where it is replaced (an explicit sole-owner release in
`shutdown()`, or an owned-field overwrite rule). That is the next slice.

## Fix 6 (2026-12-03, todo 611): implementation and evidence

Implemented as designed above, in `mir/lower/object_borrow.rs`:
- S-a: `compute_object_borrows` takes `class_handle`; a mutable `self` of a
  `T.m` method on a class handle is summarized. Every definition must agree
  (a `mut` non-receiver parameter in any definition drops the name).
- S-b: `compute_field_dirty` -> `BorrowSummary::object_param_field_dirty`.
  The walk is the Fix 5 `OwnedFieldUse`, now also recording lends of the
  bare local (keyed exactly as `collect_lends` keys them) and taking a set
  of neutral mentions (a factory's own result leaves).
- S-c: `compute_fresh_owned` -> `BorrowSummary::fresh_object_owned_fields`.
- Caller: `owned_fields_of_local` takes the summary; the `Let` arm of
  `lowering_stmt.rs` installs the plan for a confirmed fresh-factory
  result as well as for a literal.
- Confirmation: `check_field_keep_summary` (every summarized body, on the
  tree actually lowered), `arm_fresh_object_checks` (the factory's leaves
  still account for the promised fields) and `confirm_fresh_object_source`
  (each literal source stored them raw).

`clear` left `RECEIVER_DENY`. It was listed because codegen has an
`rt_clear` name table, so `eng.clear(..)` was never a lend and the engine
shape could not even be block-released. Lowering has no `clear` arm, and
`compile_call` consults that table only when no compiled function carries
the `T.clear` name; a key is only looked up for a `T.clear` the program
defines. The spec's exact sums prove the user body runs.

One Fix 5 pin changed on purpose: a literal-bound `Bag` lent to `bag_n`
(reads a scalar field only) now frees its array;
`lent_instance_keeps_a_field_only_its_callee_holds` keeps the
`park_items` half (block only).

**Seeds.** Base: deployed `bin/local/simple` `35d215c0376238f3`
(`.seed-rev` `e9597cf0662`, the tip of release/1.0.0's seed sources).
Fixed: staged `b9583e6228deb1d4` (`.seed-rev` `e8b3a9ce605`,
`SEED_FEATURES=vulkan,cuda`), not deployed. The `jit_*` sweep, the GPU
specs, the RSS table and the mutation check ran on the previous build
`f64a1ecb4649e56e` (`.seed-rev` `4e40e528dc3`); the two differ by a
comment, three wrapped lines and test code only, and the engine spec and
the sibling release specs were run again on `b9583e62`. All runs: JIT,
`MemoryMax=12G`.

**Red to green.**
`test/01_unit/compiler_core/interpreter/jit_engine_shape_object_release_spec.spl`
(no longer `@tag:in-development`), 18 examples: 4 positive (2,000 frames of
64 KB against a 16,384 KB budget) and 14 negative.
- Base: 14 of 18. The positives fail: engine frames +101,524 KB, lent to a
  function +115,100 KB, factory chain +128,404 KB, factory local
  +130,084 KB.
- Fixed: 18 of 18, plain and with `SIMPLE_MEM_HARDEN=1`; growth 0 KB on all
  four (the first reads -7,104 KB).

**RSS and time**, `/usr/bin/time`, median of 3 alternated rounds
(B F F B B F). The host was loaded (load average 9, other lanes running),
so the times are noisy; individual rounds are in the PR.

| shape | base | fixed |
|---|---|---|
| engine shape, 20,000 frames of 64 KB (`Eng.create`, `clear`, `checksum`, `shutdown`) | 1,313,392 KB / 4.62 s | 32,880 KB / 2.36 s |
| `var e = Sm.create(i)` (4-element array field), `e.touch(1)`, `e.first()`, 1,000,000 iterations | 176,268 KB / 2.89 s | 36,576 KB / 0.35 s |
| field reads of a `Pt` local, 1,000,000 iterations (Fix 1 control) | 27,916 KB / 1.10 s | 36,472 KB / 0.19 s |

**Compile cost.** The summaries run on every JIT compile, so the cost was
measured on the largest program at hand, the `ide_oneshot` probe (about
12 s of mostly compilation), alternated on a loaded host:
- wall, 20 frames, 4 rounds each: base 12.96 / 14.42 / 15.17 / 15.82 s,
  fixed 12.13 / 15.60 / 16.01 / 16.60 s;
- user CPU, 3 frames, 3 rounds each: base 18.48 / 18.69 / 21.36 s, fixed
  17.73 / 18.27 / 20.05 s.
No difference outside the noise (about 2 s wall); nothing below that is
resolved.

**What HARDEN covers here.** `SIMPLE_MEM_HARDEN=1` aborts (exit 86) on a
double `rt_free` of a block. It does not flag a second `rt_array_free`:
freeing one 4,096-element array twice returns 32,768 bytes of capacity the
first time, 0 the second, and exits 0 in both modes. So the HARDEN runs
above check the instance blocks; the array fields this fix frees are
checked by value after `churn` (the mutation check below).

**Sibling release specs** on the fixed seed, plain and with HARDEN, no
`double free` and no `internal:` line: block array 35/35, block object
11/11, receiver 12/12, factory 15/15, temporary 14/14, heap field 27/27,
`jit_lambda_early_return_spec` 6/6, `jit_two_trait_vtable_spec` 3/3,
`jit_named_method_args_spec` 4/4, `harden_double_free_spec` 3/3 (its own
fixture prints the one expected `double free` line).

**Mutation check.** Seed `73ae0c02b650fc29` (deleted after the run) turns
the new guards off: `FieldUses::dirty` reports no field as held (own uses
and callee sets ignored) and `check_field_keep_summary` returns at once.
Each negative was run alone as a program, plain and with HARDEN. On the
fixed seed all 14 print the exact value in both modes. On the mutated seed
9 of 14 read wrong values:
- a `me` method storing the field to a global, the same through another
  method, a method storing it through a bare field name, a method returning
  it, a borrowing function storing it, a factory parking it, a factory
  whose result parks it: 20,981 or 21,000 for 22,015;
- a method pushing the field into another object and a `me` method pushing
  it into a global array: garbage sums (for example 10,067,826,691,318 for
  529,500; 16,099 with HARDEN).

Five stay green on the mutated seed, so the spec does not prove their
guard by value (the MIR pins below pin the analysis for them):
- the cached instance and the factory storing a shared array are decided
  by older guards (not a fresh factory; not a literal initializer);
- the field moved between instances: after the move each instance holds a
  unique array, so freeing it is not observable;
- the field replaced by a shared array: the reads stay correct (not
  traced; a field store of a place copies the array, so the instance
  would hold a private copy);
- the shutdown that already frees the field: HARDEN does not flag a second
  `rt_array_free` of one buffer (see above), and the sums do not depend on
  that buffer after the free.

**MIR pins.** `mir/lower/tests/engine_shape_release_tests.rs`, 26 pins:
- frees block and both buffers: the engine shape; a never-lent factory
  result; a lend to a borrowing function (direct and through another
  function); a lent literal; factory through factory with a `me` method
  calling a `me` method; a factory returning a cleared local; a recursive
  `me` method; the order (two `rt_array_free`, then `rt_free`); nothing
  freed inside the factory or the method;
- keeps exactly the affected field: a `me` method storing it (direct and
  transitive), a method returning it, pushing it, growing it (`push`),
  iterating it, replacing it (`= g`, `= []`); a field moved between two
  instances (both lose it); a borrowing function storing it; a recursive
  method storing it; a method passing it to a call; the caller holding it;
  a factory parking it, parking
  it through a method, storing a global, storing a parameter, or sharing
  it on one of two result leaves;
- frees nothing: a cached instance, a method keeping `self`, a `me`
  receiver on a value struct, a `mut`
  parameter, a stored instance, the interpreter lane.

`mir::` unit tests: 930 pass, plus the 1 pre-existing parse failure
(`deref_assignment_after_multiline_call_lowers_to_mir`).

**`jit_*` sweep.** 89 files (`git ls-files 'test/**/jit_*_spec.spl'`), plain,
both seeds run side by side in two worktrees of the same commit: 67 pass
on the base and 68 on the fixed seed. The per-file verdict lines are
identical except for this spec (base 13/17 at the swept commit, fixed
17/17). No log on either seed has a `double free` or an `internal:` line,
so no summarized body or factory was refused at lowering.

**GPU frame-memory specs** (real library code, nvidia ICD, serialized under
the GPU flock): `gui_retained_vulkan_frame_memory`, `web_frame_memory` and
`web_vulkan_glyph_cap_rss` pass on the base seed, on the fixed seed and on
the fixed seed with `SIMPLE_MEM_HARDEN=1`. Every run reports `mismatches=0`
and has no `double free`, `internal:` or exit-86 line. So the `me`
methods of `src/lib` that are now summarized as borrowers (`Engine2D.clear`
and the like), and the factories that now carry owned fields, lower
without a refusal and free nothing that is still read.

**Product effect: none, as predicted in the design.**
`test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl`, `SWEEP_SCENE=ide_oneshot`,
`SWEEP_LANE=software`, 1920x1080, 20 frames:

| seed | cap_kb_per_frame | rss_kb_per_frame | median_ms | mismatches |
|---|---|---|---|---|
| base `35d215c0` | 16,474 | 8,922 | 18.7 | 0 |
| fixed `f64a1ecb` | 16,474 | 1,735 | 16.5 | 0 |

The capacity growth is one 1920x1080 framebuffer per frame (16,200 KB)
and did not move. `rss_kb_per_frame` is not a stable signal on this probe
(it reads -225 MB total on the base run). The four blockers are listed in
the design section; the framebuffer is dropped by
`SoftwareBackend.shutdown()` (`self.buf = []`) before the engine dies, so
it has to be released at that overwrite.


**Review follow-up (2026-12-03, same PR).** Final staged seed
`1715a624f017ceb7` (`.seed-rev` `28c4bad6de7`): it differs from
`b9583e62` by one doc comment in `object_borrow.rs` (and test code), and
was rebuilt because that is a non-test Rust file. The engine spec was run
again on it in all three modes; the sweep and GPU runs were not repeated.
- **Quarantine mode.** `SIMPLE_ARRAY_FREE_QUARANTINE=1` aborts (exit 134,
  `[array-free-quarantine] HIT`) on a second `rt_array_free` of one buffer,
  which HARDEN does not see. The spec header now lists three run modes, and
  the RSS budget is skipped under the quarantine (it keeps freed buffers on
  purpose; values and the absence of a HIT are still checked). The spec has
  19 examples: "a shutdown method that already frees the field" and the new
  "... frees the field through a helper". Fixed seed: 19/19 plain, with
  quarantine and with HARDEN. On a guards-off seed (`7e50aa696f24c7b3`,
  deleted after the run) both shutdown examples, run alone with the
  quarantine, exit 134 with a HIT line; plain they print the right sum. So
  the quarantine run is what proves that guard by behaviour, and the
  mutation count above is 11 of 15 negatives caught, 4 by MIR pins only.
- **Bare field reads.** `engine_shape_release_tests` gains
  `bare_field_read_marks_the_field_dirty` (function level:
  `param_field_uses` on a body whose read was rewritten to
  `Global("buf")`, with an unrelated-global control) and
  `bare_field_read_keeps_that_field_in_the_caller` (the same HIR lowered
  on the JIT lane: block and `aux` freed, `buf` kept). The strict frontend
  of the MIR harness rejects a bare field read, so the node is placed by
  hand. `bare_field_names` documents that the rule relies on
  `expr_children` being an exhaustive `match` (no wildcard arm). 28 pins;
  `mir::` 932 pass plus the 1 pre-existing parse failure.

## Pure-Simple twin, slice 1 (2026-12-03, todo 611): literal-bound locals on the Cranelift JIT lane

Before this slice the self-hosted compiler had no release for class or struct
instances on its JIT lane. `mir_array_move.spl` still carries the TODO for the
seed's block-end release (`block_release_locals` / `ReleaseScan`), and there is
no twin of `object_borrow.rs`. The only frees were the returned-struct pass
(`returned_struct_free_v1.spl`), enabled for AOT LLVM alone.

On the driver's JIT path (`jit_compile_and_run` -> `k1_jit_lane_run_modules_v1`
-> `cranelift_jit_run_main`) a struct or class literal is an
`Aggregate(Struct)`, and `cranelift_codegen_adapter.spl` builds it with
`rt_alloc` and tags it with bit 0. So the instance is a heap block there. The
"stack slots" note in `driver_mir_target.spl` describes `CodegenPipeline`, which
only the HIR entry points (`hir_jit_fn`, `hir_aot_fn`) use.

What the slice does, mirroring the seed's first fix (section "Fix"):
- `MirLowering.free_literal_object_locals` (default off). The driver sets it
  through `driver_mir_frees_literal_object_locals`: JIT mode and the installed
  JIT lane is `cranelift`.
- `compute_struct_return_releases_v1` admits a `Let` whose initialiser is a
  struct literal or a direct constructor call of a struct or class symbol,
  when `rsf_escape_scan_v1` finds every other mention to be a field chain and
  every mention follows the `Let` in its declaring block.
- At lowering the binding is registered only when it holds the dest of the
  `Aggregate(Struct)` that `lower_struct_construct_core` just emitted
  (`last_literal_object_local`).
- The release is the existing guarded outer `rt_free`, on block fall-through
  and on `return`. `break` and `continue` skip it (a leak, not a double free).
- The release stands down in a module with verification capture, AOP advice
  or mocks (`literal_object_release_blocked`), as the returned-struct pass does.
- The adapter declares `rt_free` as `(i64) -> ()`. With the default
  `i64 -> i64` shape the provider refused it
  (`E-JIT-RUNTIME-EXTERN-UNBOUND: rt_free`), which the executable spec caught.

Evidence. Every run is the pure-Simple compiler source executed by the seed
`bin/local/simple` (54,272,768 bytes, 2026-12-03 09:04:52, sha256 prefix
`ea197a5440096eb5`, seed-rev `0ddecf0d`), under `MemoryMax=12G`. No full-CLI
self-hosted binary is deployed on this host, so there is no run by one.

- MIR shape, `test/01_unit/compiler/50.mir/literal_object_local_release_spec.spl`:
  red 3 of 7 (the four release cases read `expected 0 to equal 1`), green
  15 of 15 with one case per escape shape and a module-level `val` that
  another function reads (zero frees, module total 5).
- Executed code, `test/01_unit/compiler/backend/k1_jit_literal_object_release_exec_spec.spl`:
  the module is lowered with the release on and run natively by the Cranelift
  JIT lane. `main` returns a checksum over 200,000 churned `Pt` and `Sv`
  instances plus three instances that stay alive. Red: the `rt_free` refusal
  above. Green: 3 of 3 (first run checksum `40000600186`); the fixture now
  also has a loop with `continue` and `break`, and a case that the driver
  gate is true for JIT and false for AOT once the lane is installed.
- Memory safety: the same spec passes with `SIMPLE_MEM_HARDEN=1`, with
  `SIMPLE_ARRAY_FREE_QUARANTINE=1`, and with both at 1,000,000 iterations
  (exit 0, no HIT line, checksum equal).
- RSS at 4,000,000 iterations (8,000,000 instances), alternated order:

  | lowering | max RSS | wall |
  |---|---|---|
  | release on | 1,510,628 KB and 1,515,600 KB | 84.7 s and 98.9 s |
  | release off (`LIT_RELEASE_OFF=1`) | 2,085,296 KB and 2,093,904 KB | 95.0 s and 95.2 s |
  | release on, 200,000 iterations | 1,515,768 KB | 87.1 s |

  The off runs grow by about 576 MB, 72 bytes per instance, the figure in
  "Symptom". The on runs match the 200,000-iteration run. Wall time is
  dominated by the seed interpreting the compiler and shows no regression.
- `returned_struct_free_spec.spl` 11 of 11 and
  `returned_struct_nested_free_spec.spl` 9 of 9, unchanged.

Not ported: Fix 2 to Fix 6 (borrowing receivers and arguments, factory
results, unbound temporaries, heap field values, factory-built lent
instances), and the array block-end release S1 to S3. An instance used as a
method receiver or call argument is still kept on the self-hosted lane.

## Pure-Simple twin, slice 2 (2026-12-03, todo 611): factory results, lends, loop exits

Slice 1 kept every instance that was passed to a call or came from a
factory, and leaked on `break` and `continue`. Slice 2 ports the argument
half of Fix 2 and the literal-factory half of Fix 3 to
`returned_struct_free_v1.spl`, behind the same `free_literal_object_locals`.

- **Lends.** `object_borrow_params` records, per free function, each
  parameter whose every mention is a field chain. A bare local passed
  positionally to such a parameter of the same struct or class is a lend.
  The local is released when its bare mentions are all lends.
- **Factories.** `fresh_object_returns` records a free function whose every
  `return e` and tail is a literal of its return type, or a local bound once
  to one and otherwise only field-accessed. `val p = make(..)` is then
  released like a literal.
- **Loop exits.** `break` and `continue` release the frames opened inside the
  innermost loop. `?` exits already released in slice 1 (pinned now).
- **Lowering re-checks.** A lend must come out of the plain direct call of
  the summarized link; otherwise the release is revoked, or it is a fatal
  `internal:` error when a free was already emitted on an earlier edge. A
  factory result must be an `Aggregate(Struct)` dest of the factory body,
  else a fatal `internal:` error.

Evidence. Pure-Simple compiler source executed by the seed
`bin/local/simple` (54,272,768 bytes, 2026-12-03 09:04:52, sha256 prefix
`ea197a5440096eb5`), `MemoryMax=12G`. Red runs: a detached worktree at the
base `95d9df62c3d` with the committed spec files. Green runs: this branch
rebased on `bfa2ce780a8`.

- MIR shape, `test/01_unit/compiler/50.mir/object_lend_factory_release_spec.spl`:
  red 14 of 24 on the base (the lend, factory, loop-exit, `defer` and total
  cases; 8 frees where 28 are expected), green 24 of 24. Zero frees for a
  callee that returns, aliases, boxes, stores in an array or a global,
  captures, calls a `fn` or `me` method on, wraps in an Option, matches on or
  forwards its parameter; for a named argument; for a factory result used as
  a receiver, aliased, captured, returned, wrapped or loop-carried; and for a
  "factory" that returns a global, a parameter, a stored local or a
  conditional. `while`, `for` over a range, `for` over an array and `loop:`
  each release on `continue`, `break` and fall-through.
- Executed code, `test/01_unit/compiler/backend/k1_jit_object_lend_factory_release_exec_spec.spl`:
  red 1 of 3 on the base (4 frees where 26 are expected; the checksum is
  already right there), green 3 of 3. Eight instances stay alive across the
  churn and are read after it. The fixture also runs a top-level `defer` that
  lends the local, a nested `break`, and `continue` in `while`, `for` and
  `loop:`, each with an outer local read after the loop.
- Fatal lowering errors: the proof re-checks report through `error_fatal`,
  which a free count cannot see. Every fixture of the four specs (slice 1 and
  slice 2, release on and off) now expects an empty fatal list.
- Memory safety: the exec spec passes with `SIMPLE_MEM_HARDEN=1`, with
  `SIMPLE_ARRAY_FREE_QUARANTINE=1`, and with both at 1,000,000 iterations
  (exit 0, no HIT line, no double-free line, checksum equal). HARDEN is the
  knob that observes instance blocks; QUARANTINE covers array frees only.
- Positive control (`OBJ_RELEASE_CONTROL=1`, every `rt_free` of `main`
  doubled in the MIR): with `SIMPLE_MEM_HARDEN=1` the run dies with
  `SIMPLE_MEM_HARDEN: double free of block ... (size 16 bytes)`; plain, glibc
  aborts with `double free or corruption (fasttop)`.
- Memory at 2,000,000 iterations (12,000,000 instances), run order on, off,
  off, on. The figure is the cgroup `memory.peak` of the run's scope (the
  whole runner, compiler included):

  | lowering | cgroup peak | wall |
  |---|---|---|
  | release on | 2,151,915,520 and 2,275,278,848 bytes | 136.0 s and 144.0 s |
  | release off (`OBJ_RELEASE_OFF=1`) | 3,433,865,216 and 3,346,731,008 bytes | 143.3 s and 137.3 s |
  | release on, 100,000 iterations | 2,161,672,192 bytes | 132.2 s |
  | release off, 100,000 iterations | 2,314,944,512 bytes | 139.0 s |

  Off grows by about 1.1 GB from 100,000 to 2,000,000 iterations; on does
  not grow. Wall time is the seed interpreting the compiler and shows no
  difference.
- Reruns on the rebased tip, all green: `literal_object_local_release_spec`
  16 of 16 (pins moved: `esc_arg` and `esc_field` now free one block each,
  total 7), the slice-1 exec spec 3 of 3 with HARDEN and QUARANTINE (10
  frees), `returned_struct_free_spec` 11 of 11,
  `returned_struct_nested_free_spec` 9 of 9, `returned_result_free_spec`
  13 of 13.

Not ported: method receivers and method arguments, transitive lends,
forwarding, recursive and conditional factories, Fix 4 to Fix 6, and the
array release S1 to S3. Closures and array literals do not run on this lane
(`rt_closure_get_capture`, `rt_array_push` are unbound), so those cases are
MIR-shape only. No spec makes the fail-closed paths fire (revoked lend, lend
count mismatch, non-literal factory result).

## Pure-Simple twin, slice 3 (2026-12-03, todo 611): method lends, transitive lends, forwarding factories

Slice 2 kept every instance that was a method receiver or a method argument,
and every instance passed to a callee that passed it on. Slice 3 ports the
receiver half of Fix 2, the method-argument half of Fix 3 (seed #13847,
#13868) and forwarding factories to `returned_struct_free_v1.spl`, behind the
same `free_literal_object_locals`.

- **Method lends.** `object_borrow_params` also holds instance methods, keyed
  by link name, with `self` as entry 0. `p.m(..)` and `q.m(.., p, ..)` are
  lends when HIR resolved the call to one `InstanceMethod` and the entry
  there borrows. `me` methods are admitted for classes.
- **Transitive lends.** A parameter is borrowed when every bare mention of it
  is a lend to a borrowed parameter. The summary is a greatest fixpoint, so
  direct and mutual recursion are admitted.
- **Forwarding factories.** A factory result may be the direct call of
  another factory, or a local bound once to one. The local may be lent
  before it is returned. Least fixpoint.
- **Same names.** A method no longer disables a free function of the same
  name (the slice-2 review note). Two classes with one method name are
  judged separately.
- **Lowering re-checks.** The `InstanceMethod` arm records the direct call it
  emitted. The `MethodCall` dispatch confirms each lend against that record
  or revokes the release. A lend inside a summarized body (a borrowed
  parameter, a factory result local) that does not lower as the plain call
  is a fatal `internal: object borrow proof failed` error, because callers
  already rely on the summary.
- **Dead code.** `lower_block` drops the statements after a `return`. A lend
  there is counted and never confirmed. The skip is now recorded and the
  count check of a released local accepts fewer confirmations in that
  function. This relaxes the slice-2 check for the whole function. By
  reading, slice 2 reports `val p = Pt(..); return take(p); take(p)` as a
  failed proof; that was not run on the base.

Evidence. Pure-Simple compiler source executed by the seed
`bin/local/simple` (54,272,768 bytes, 2026-12-03 09:04:52, sha256 prefix
`ea197a5440096eb5`), `MemoryMax=12G`, `SIMPLE_TIMEOUT_SECONDS=2400`. Red runs:
the committed spec files on the base `82c2471fa81`. Green runs: this branch.

- MIR shape, `test/01_unit/compiler/50.mir/object_method_lend_release_spec.spl`:
  red 6 of 15 on the base (0 frees where 8, 3, 1, 4 and 16 are expected),
  green 18 of 18. Zero frees for a receiver whose method captures, parks in a
  global, pushes to a list, boxes or aliases `self`; for an argument its
  method stores or captures; for defaulted and named arguments; for
  trait-typed, generic and `mut` parameters; for a store two forwarding
  calls away; for static, conditional and global-forwarding "factories"; for
  a receiver that is also returned, captured or listed; for overloaded and
  generic methods and functions; and for a method that reaches a storing
  method without naming `self`.
- Executed code, `test/01_unit/compiler/backend/k1_jit_object_method_lend_release_exec_spec.spl`:
  red 2 of 3 on the base (0 frees where 16 are expected; the checksum is
  already right there), green 3 of 3. Eight instances are churned per
  iteration. Seven others are returned or stored by a method before the churn
  and read after it: returned by `keep`, returned through a forwarding
  callee, self-stored, stored by a `me` method, stored by a method named like
  a borrowing one (`Box.add` and `Pt.add`), stored at the bottom of a
  recursion behind a forwarding callee, returned at the bottom of a recursive
  method.
- Memory safety: the exec spec passes with `SIMPLE_MEM_HARDEN=1` at 100,000
  and at 1,000,000 iterations (exit 0, no `SIMPLE_MEM_HARDEN:` line, checksum
  equal). The slice-1 and slice-2 exec specs pass with it too.
- Positive control (`OBJ_RELEASE_CONTROL=1`, the `rt_free` of `main` doubled
  in the MIR): with `SIMPLE_MEM_HARDEN=1` the child exits 86 after
  `SIMPLE_MEM_HARDEN: double free of block ... (size 16 bytes)`; plain, glibc
  aborts with `double free or corruption (fasttop)`.
- Memory at 2,000,000 iterations (16,000,000 instances), run order on, off,
  off, on. The figure is the cgroup `memory.peak` of the run's scope (the
  whole runner, compiler included):

  | lowering | cgroup peak | wall |
  |---|---|---|
  | release on | 2,192,760,832 and 2,230,038,528 bytes | 164 s and 176 s |
  | release off (`OBJ_RELEASE_OFF=1`) | 3,424,780,288 and 3,313,184,768 bytes | 177 s and 171 s |
  | release on, 100,000 iterations | 2,273,280,000 bytes | 168 s |
  | release off, 100,000 iterations | 2,235,437,056 bytes | 160 s |

  Off grows by about 1.1 GB from 100,000 to 2,000,000 iterations; on does
  not grow. Wall time is the seed interpreting the compiler and shows no
  difference. `/usr/bin/time -v` is not usable here: its maximum RSS came
  out as 277 MB or 2.6 GB for the same off run, depending on which process
  it attributed.
- Reruns on this branch, all green: `literal_object_local_release_spec`
  16 of 16, the slice-1 exec spec 3 of 3 with HARDEN,
  `object_lend_factory_release_spec` 24 of 24, the slice-2 exec spec 6 of 6
  plain and with HARDEN, `returned_struct_free_spec` 11 of 11,
  `returned_struct_nested_free_spec` 9 of 9, `returned_result_free_spec`
  13 of 13, `returned_struct_arg_temp_free_spec` 15 of 15. No timeout.
- Pins moved on purpose, each a shape this slice releases: slice 1
  `esc_receiver` 0 to 1 (total 7 to 8); slice 2 `k_method`, `k_me`,
  `k_forward`, `k_receiver`, `k_me_receiver` 0 to 1 (total 28 to 33); the
  slice-2 exec fixture 26 to 27 frees with the same checksum. The storing
  twins of these shapes are negatives in the slice-3 spec.

Not ported: conditional factories (an `if` expression of two literals as the
result), static and method factories, Fix 4 to Fix 6, and the array release
S1 to S3. Left open:

- A method named like a builtin collection method may not be resolved as an
  `InstanceMethod` by HIR; one of nine such names in the spec is kept. It
  only leaks. Which resolution it gets was not traced.
- Closures and array literals still do not run on this lane, so those
  negatives are MIR-shape only.
- A trait method called on the concrete class (`p.area()`) lowers as the
  direct call of that body and is a lend. That case is MIR-shape only.
- The implicit-`self` guard (`rsf_body_calls_symbol_in_v1`) is unproven: the
  spec's receiver-less `stash()` emitted no call at all, so nothing shows
  the frontend can produce the shape it refuses.
- No spec lowers a large method-heavy module with the opt-in on, so the new
  fatal path has only met small fixtures.
- The fail-closed paths (revoked lend, `object borrow proof failed`) are not
  made to fire by any spec.

## Pure-Simple twin, slice 4 (2026-12-03, todo 611): unbound object temporaries and conditional, static, and method factories

Slice 3 kept every unbound object temporary (literal or factory call not bound
by a `Let`), every conditional factory whose branches all yield fresh
instances, and every static or instance method factory. Slice 4 ports Fix 4 and
the conditional, static-method, and instance-method factory summaries to
`returned_struct_free_v1.spl`, `expr_dispatch.spl`,
`switch_operators_calls.spl`, `method_calls_literals.spl`, and
`mir_lowering_stmts.spl`, behind the same `free_literal_object_locals` opt-in
(plus nested-`lower_function` save/restore in `function_lowering.spl`):

- **Conditional factories.** `rsf_def_fresh_object_shape_v1` enumerates every
  `Return(Some(e))` and tail leaf (`If`/`IfChain`/`Block`) via
  `rsf_collect_return_leaves_v1` instead of requiring a single-return tail,
  admitting `if`/`elif`/`else` and early-return conditional factories. During
  lowering, `lower_if` / `lower_if_chain` call
  `rsf_mark_joined_fresh_object_v1` when an `else` covers every reaching arm and
  each arm yields a fresh local, and `confirm_fresh_object_result_v1` accepts
  any fresh literal, factory call, local, or joined arm local.
- **Static and method factories.** `compute_object_borrow_summaries_v1` admits
  static methods (`fn_def.is_static`, noting HIR sets `is_method == false` on
  `static fn`) and instance methods (`fn_def.is_method and not fn_def.is_static`)
  passing `rsf_factory_method_name_ok_v1` into `fresh_object_returns` /
  `fresh_object_method_links`. `note_plain_method_call_v1`,
  `note_plain_static_method_call_v1`, and `rsf_fresh_object_call_link_v1`
  (covering `StaticMethod`, `InstanceMethod`, and statically recovered
  `Unresolved` method calls on known types/literals/factories) connect both
  bound `Let` locals and temporary consumers.
- **Unbound object temporaries (Fix 4).** `object_temp_enabled` tracks direct
  literal (`plain_literal_object_symbols`) and fresh-factory
  (`plain_object_factory_locals`) results on a plain expression path and frees
  the unconsumed temporary immediately after:
  - field reads (`release_field_temp_object_v1` in `HirExprKind.Field`,
    suppressed around `&expr.field` via `object_temp_suppress`);
  - positional borrowed arguments of plain calls (`release_call_temp_objects_v1`);
  - borrowed receivers and positional arguments of `InstanceMethod` and resolved
    non-trait/non-overloaded `Unresolved` instance calls
    (`release_method_temp_objects_v1` / `release_resolved_method_temp_objects_v1`);
  - discarded factory-call statements and loop/statement block values
    (`maybe_free_discarded_object_call_v1`).

Evidence (`MemoryMax=12G`, `SIMPLE_MEM_HARDEN=1`,
`SIMPLE_ARRAY_FREE_QUARANTINE=1`):

- MIR shape, `test/01_unit/compiler/50.mir/object_temp_conditional_factory_release_spec.spl`:
  8 of 8 passed (27 total `rt_free` calls across `TEMP_FACTORY_SOURCE`, 0 with
  opt-in off, zero frees inside factories or borrowing callees, and zero
  releases across all escaping temporaries and non-fresh conditional, static,
  and value-struct `me` shapes; `k_store_method_arg` frees only receiver `q`
  while keeping the stored arg, and `k_sv_me_twin` frees only fresh `s2` while
  keeping `Sv` `me` `self`).
- Executed code, `test/01_unit/compiler/backend/k1_jit_object_temp_conditional_factory_release_exec_spec.spl`:
  3 of 3 passed at default 100,000 churn (25 `rt_free` calls vs 0 off, identical
  checksum). Positive control (`OBJ_RELEASE_CONTROL=1`, `SIMPLE_MEM_HARDEN=1`):
  exits 86 with `SIMPLE_MEM_HARDEN: double free of block ... (size 16 bytes)`.
- Peak RSS via `/usr/bin/time -v` at `OBJ_RELEASE_CHURN=1000000` (same runner
  binary, compiler + JIT included): `2,513,644` kbytes with release on vs
  `3,470,136` kbytes with `OBJ_RELEASE_OFF=1` (`-956,492` kbytes / ~934 MiB
  reclaimed, both 3 of 3 passed).
- Slices 1–3 regression runs on this branch under `SIMPLE_MEM_HARDEN=1` and
  `SIMPLE_ARRAY_FREE_QUARANTINE=1`:
  - `literal_object_local_release_spec.spl`: 16 of 16 (`total` pin moved 8 to 9
    because `main` frees `esc_return(1)` temporary after `.x`);
  - `object_lend_factory_release_spec.spl`: 24 of 24 (`k_box` 0 to 1, `total`
    33 to 35 because `keep_box(p)` outer `Box` and `k_factory_return(1)` `.x`
    are unbound temporaries);
  - `object_method_lend_release_spec.spl`: 18 of 18 (`k_static` and
    `k_cond_make` pins moved 0 to 1);
  - `k1_jit_literal_object_release_exec_spec.spl`: 3 of 3;
  - `k1_jit_object_lend_factory_release_exec_spec.spl`: 6 of 6 (`temp_copy`
    `jit_only` count moved 0 to 1);
  - `k1_jit_object_method_lend_release_exec_spec.spl`: 3 of 3.

Not ported here: Fix 5/Fix 6 heap-field ownership summaries and the S1–S3
proven-unique scalar array release on the pure-Simple MIR lane.

## Pure-Simple twin, slice 5 (2026-12-04, todo 611): owned nested class-literal fields

Slices 1 to 4 freed the outer block only. `val o = Outer(inner: Pt(x: i, y: 1), n: 2)`
left the nested `Pt` block allocated on every iteration. Slice 5 ports the
nested-literal half of Fix 5 to `returned_struct_free_v1.spl`, behind the same
`free_literal_object_locals`.

- **Plan** (`rsf_literal_owned_object_fields_v1`): only for a literal-bound
  local with zero bare mentions (not lent, not a receiver, not aliased). A
  field qualifies when it is initialised BY NAME with a literal of the field's
  declared class type, and every outermost chain through it is `o.f.g` with
  `g` a scalar field (read or written). A chain that binds, passes, stores,
  returns, receives, replaces or goes deeper drops the field. Value-struct
  fields, positional arguments and repeated names are kept.
- **Confirmation**: `lower_struct_construct_core` resets
  `last_literal_object_local` before each field value and records the fields
  whose stored operand is the nested literal's own `Aggregate(Struct)` dest.
  `maybe_register_literal_object_let_v1` frees the intersection with the plan
  through `returned_struct_inner_syms`, so the inner guarded `rt_free` runs
  inside the outer guard on fall-through, `return`, `break` and `continue`.
- One level only. Array and string fields are not ported: array literals do
  not run on the Cranelift JIT lane (probe 2026-12-04: `rt_array_push`
  signature refused, `rt_value_int_wide` and `__simple_intrinsic_bounds_check`
  unbound). An interpolated string field does run there; its release is left.

Evidence. Pure-Simple compiler source run by the seed (copy of
`bin/local/simple`, 54,601,824 bytes, sha256 prefix `1d9d1ae141b9cf55`),
`MemoryMax=12G`.

- MIR shape, `test/01_unit/compiler/50.mir/literal_object_owned_field_release_spec.spl`:
  red 6 of 10 (four positives: 1 free where 2 are expected, 2 where 4), green
  10 of 10. Negatives keep the inner block: bound, passed to a storing callee,
  stored in a global, returned, used as a receiver, replaced, built from a
  local, outer lent to its own method, positional, value struct, longer chain.
- Executed code, `test/01_unit/compiler/backend/k1_jit_literal_object_owned_field_release_exec_spec.spl`:
  red 1 of 3 (8 frees where 14 are expected), green 3 of 3 with
  `SIMPLE_MEM_HARDEN=1`. Two nested instances handed out before the churn
  (returned through `o.inner`, parked in a global by a callee) are read after it.
- Positive control (`OBJ_RELEASE_CONTROL=1`, the frees of `churn` doubled):
  `SIMPLE_MEM_HARDEN: double free of block ... (size 16 bytes)`.
- Mutation check: with the chain guard off (no field ever dropped) the exec
  spec frees 16 blocks and the checksum is wrong (the kept instances are
  poisoned), so the negatives catch a bad free.
- Memory at 2,000,000 iterations, cgroup `memory.peak` of the run's scope
  (compiler included): slice 5 on 2,139,164,672 and 2,083,053,568 bytes;
  base (slices 1-4, `ec01b85fe68`) 2,400,317,440 and 2,289,700,864; release
  off 2,586,730,496 and 2,587,959,296. Wall 71-72 s on, 63 s off (the seed
  interpreting the compiler dominates).
- Reruns, all green under `SIMPLE_MEM_HARDEN=1` with no pin moved:
  `literal_object_local_release_spec` 16/16, `object_lend_factory_release_spec`
  24/24, `object_method_lend_release_spec` 21/21,
  `object_temp_conditional_factory_release_spec` 8/8,
  `returned_struct_free_spec` 11/11, `returned_struct_arg_temp_free_spec`
  15/15, `returned_struct_nested_free_spec` 9/9, `returned_result_free_spec`
  16/16, and the four k1 exec specs 3/3, 6/6, 4/4, 3/3.

Not changed: the per-symbol lend COUNT backstop. Every `Call` lowers through
`lower_call` and every `MethodCall` through the dispatch confirm site, so a
lend that is counted but never reaches a confirmation was not constructible;
no spec could be made red, so per-site keys were not landed.

## Not covered (still leaks)

These shapes still leak (todo 611, narrowed 2026-12-03):
- lends to a trait-typed, generic, `mut`/`me` or extern parameter, to an
  array/builtin receiver, or to a callee that lets the instance escape (by
  design: these are escapes);
- unbound temporaries whose consumer is not a field read, a borrowing
  call/method receiver or positional argument, or a discarded factory call
  (`print(mk(i))`, `"{C(1)}"`, an operator or builtin method);
- factories whose result reaches the tail only through an `if` STATEMENT
  (`if c: A(..) else: mk(..)` as the last statement). `return_leaves` does
  not enumerate those; an explicit `return` or an `if` expression works;
- the site-J entry copy of a VALUE-struct parameter that the callee lends on
  (`struct_param_copy_escapes` does not consult the borrow summary, so that
  copy is kept, never freed);
- array and string locals in a module-init function (only object locals
  were admitted, Fix 4);
- a field value that Fix 6 demotes (see "Fix 6 design", "Demotes to no
  release"): one that a reachable body binds, stores, returns, passes,
  iterates, interpolates, pushes to or uses as a receiver; one behind a
  trait-typed, `Option`, dict or object-array field; one from a factory
  whose result is not a literal, a fresh-factory call or a result local
  (a `Result`/`Option` unwrapped by `match`); the field values of an
  UNBOUND temporary (`Eng.create(4).sum()` frees the block only);
- a field value that is REPLACED before the instance dies
  (`shutdown()` doing `self.buf = []`). This is the product per-frame
  engine: `ide_render_gui_frame`'s one-shot `Engine2D` still keeps one
  framebuffer per frame (16,474 KB per frame at 1920x1080 before and after
  Fix 6). No release-at-death rule can reach it; the buffer has to be
  released at the overwrite, either by an explicit sole-owner release in
  `SoftwareBackend.shutdown()` (pure Simple, `heap_release_sole_u32_array`,
  after proving `read_pixels` hands out a copy) or by an owned-field
  overwrite rule in the seed. The factory (`Engine2D.create_with_backend`
  returns through `match` on a `Result`) and the trait-typed, doubly
  stored backend field block the summaries as well.

## Explicit framebuffer release at shutdown (2026-12-03, todo 611 remainder)

The replaced-field case above is closed for the software and cpu lanes in
pure Simple, with no seed change: `Engine2D.shutdown` (software arm) and
`CpuBackend.shutdown` call `SoftwareBackend.release_private_framebuffer`
before `shutdown()`. Plain `SoftwareBackend.shutdown()` is unchanged.

Ownership argument, per path:

| path | released | why |
|---|---|---|
| `Engine2D` "software" (`create_requested_backend`, the `create_with_backend` fallback, `create_offscreen`) | yes | the engine builds the backend itself and no method returns it or its `buf`; `read_pixels*` return fresh copies; `buf_private` is set only by `init_with_initial_color` for its own fresh literal |
| `CpuBackend` (`cpu`, `cpu_simd`) | yes | `sw` is built in `create()` and every method only forwards a call |
| an offscreen lent by `draw_software_offscreen_opacity_consume` | no | the parent receives the array itself (`lend_framebuffer` clears the flag); whether a destination backend keeps it was not proven |
| damage mirror (`SoftwareBackend.mirror`) | no | it exists only once `read_pixels_damaged` has returned it, so a caller may hold it |
| "vulkan-poisoned-software" arm | no | `_poison_vulkan_font_surface` may adopt the caller's restore buffer as `buf` |
| a `SoftwareBackend` held by anything else (GPU backends' CPU mirrors, the Vulkan font oracle, `interactive_shell`, `hud`) | no | those holders store arrays of their own into the public `buf` field; they call plain `shutdown()` |
| Vulkan `host_buf` | no | not the same shape. The array is private on compiled lanes (`_store_host_mirror` and `_mirror_pixels_for_caller` copy both ways), but the backend object is not held by one owner: `CudaVulkanBackend.vk`, the Qualcomm backend's `_inner` and `Engine2D._vulkan_primitive_target()` hold or return it, `shutdown()` has two exits and the engine keeps the backend when `completion_unknown`. Whether those holders are one object or copies sharing `host_buf` was not measured (needs GPU runs under the quarantine) |

Exactly once: the flag is cleared before the free and `buf` is detached
right after. On the JIT the `software_backend` and `backend` fields name one
object (measured: a write through the unwrapped field is read back through
`backend`). The interpreter unwraps a detached copy
(`engine_software_lane_contract_spec.spl`); the release does nothing there,
and on a compiled lane the shut-down backend is stored back into both
fields, so no field keeps the freed array.

Residual: where a compiled lane unwraps a detached copy, the flag cleared by
`lend_framebuffer` is lost with the copy. Not observed on the JIT (the lent
offscreen keeps its 32 KB in the spec).

Observed while writing the negative: `read_pixels_damaged` called straight on
a `SoftwareBackend` leaves `mirror.len() == 0` and `mirror_valid == false`
and grows capacity by one surface per call, so a damaged readback is a fresh
array on this seed. See `host_compositor_draw_ir_frame_residue_2026-12-03.md`
item 1.

Spec: `test/05_perf/graphics_2d/engine2d_shutdown_framebuffer_release_spec.spl`
(7 examples). Numbers are in the PR.

This is the same design item as
`caret_cs_jit_lane_never_frees_rss_growth_2026-11-14.md`.

Related: `seed_jit_field_store_array_copy_never_freed_2026-11-04.md`,
`web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`,
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`.
