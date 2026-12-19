# Trait `impl` blocks on PRIMITIVE Self types are honoured only by the interpreter

- **Status:** CLOSED (2026-12-19, Linux AArch64; see verification section at bottom)

## 2026-12-13 — MIR `trait_receiver_identity` concrete declared-type precedence fix (`fix-implemented-verification-pending`)

- Root cause of the `rc-74` `RUN_EXIT=8` (`"x".inherited() != 1002`) failure in
  `test/fixtures/compiler/primitive_trait_identity/provider.spl`: inside cloned
  trait default methods (`clone_trait_default_for_impl` in
  `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl`), `Var(self)`
  / `NamedVar(self)` in the shared `default_fn.body` still carried
  `receiver.type_ = Named(Marker)` (`SymbolKind.Trait`), while
  `self.receiver_declared_type(receiver)` recovers the function-local concrete
  parameter binding (`Str`, `Int(32, true)`, `Named(Control)`, etc.) from
  `local_hir_types`.
- `MirLowering.trait_receiver_identity`
  (`src/compiler/50.mir/_MirLowering/provider_metadata.spl`) previously pushed
  `receiver.type_` first into `candidates`, misclassifying `self.mark()` in
  `impl Marker for text` as a trait-object call and devirtualizing it to
  `Control.mark(self)`.
- Fix:
  1. `MirLowering.trait_receiver_identity` now queries
     `self.receiver_declared_type(receiver)` first, promotes concrete
     (non-`Infer`, non-`Error`) declared types ahead of `receiver.type_`,
     suppresses stale `receiver.type_` when `Var`/`NamedVar` has a concrete
     declared binding, and consults `self.declared_field_hir_type(base, field_name)`
     for `Field` receivers so a concrete field type is not shadowed by stale
     `receiver.type_` or `field_symbol.type_`.
  2. `MirLowering.lower_module`
     (`src/compiler/50.mir/_MirLowering/module_lowering.spl`) now calls
     `self.reset_function_local_tracking()` on return (matching
     `lower_module_in_transient_scope_v1`) so stale `LocalId`-indexed
     `local_hir_types` entries from the last lowered function do not leak into
     subsequent manual builder probes.
- Verification (interpreter mode, `SIMPLE_LIB="$WT/src"`):
  - `test/01_unit/compiler/mir/primitive_trait_identity_mir_spec.spl`: 4/4 passed
    (verifies `provider.spl` `text` and `i32` `inherited` `self.mark()` emit
    concrete calls with `devirtualized_calls == 0`, while trait-object
    `use_dyn(m: Marker)` preserves `CallIndirect` / `trait_receiver_identity`
    devirtualization).
  - `test/02_integration/compiler/primitive_trait_identity_hir_spec.spl`: 1/1 passed.
  - `test/01_unit/compiler/mir/primitive_trait_default_self_mir_spec.spl`: 2/2 passed.
  - `test/01_unit/compiler/50.mir/native_trait_default_slot_dispatch_spec.spl`: 3/3 passed.
  - `test/01_unit/compiler/mir/option_trait_payload_receiver_spec.spl`: 7/7 passed.
  - `test/01_unit/compiler/50.mir/trait_typed_receiver_dispatch_spec.spl`: 27/27 passed.
  - `test/01_unit/compiler/50.mir/mut_primitive_param_by_reference_spec.spl`: 20/22
    passed (the devirtualized trait receiver test passes; 2 unrelated pre-existing
    `alloc`-count default-arg tests fail identically).
- Native Stage 3/4 rebuild and live execution of
  `test/fixtures/compiler/primitive_trait_identity/main.spl` remain pending.

## 2026-11-26 — WA-S7 Disposition (`KEPT-WITH-REASON`)

- Checked `src/lib/nogc_sync_mut/src/hash.spl` (`:325`, `hash_text_fnv1a`) and
  Rust seed codegen (`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`).
- The Rust seed still only exempts numeric/bool `.hash` and rewrites `text.hash()`
  to `rt_hash_text` (while pure-Simple native verification remains pending).
- Kept `# @workaround bug=primitive_receiver_trait_impl_dispatch_2026-08-07` in
  `hash.spl` and added `test/01_unit/lib/wa_src_lane7_hash_workaround_spec.spl`.

## 2026-11-10 — pure-Simple primitive declaration identity repair, verification pending

Current-source trace found a remaining HIR owner defect independent of the
already-present MIR scalar registry. Primitive impls have no nominal type
SymbolId, so method preregistration and `lower_function` reused a bare method
name. `lower_impl` then stored different primitive implementations under the
same key in `lowered_impl_functions`, overwriting bodies before MIR received
them. Primitive instance signatures also omitted implicit self because
`declared_callable_type` only inserted a receiver for a nominal owner symbol.

The candidate uses one module-qualified primitive/trait declaration identity
for preregistration, body lookup and default injection. Distinct traits over
the same primitive retain distinct bodies, so the existing MIR visibility and
ambiguity checks can operate. Primitive signatures contain exactly one self
parameter, including explicit untyped self, while static methods contain none.
An explicit method in another trait no longer suppresses this trait's default.
Named owners retain their symbol-based path. No MIR registry or HIR struct
layout was added. Generic scalar trait arguments remain rejected by the
existing MIR admission rule; this change does not claim to support them.

Authored regression surfaces:

- `test/01_unit/compiler/hir/primitive_method_identity_spec.spl`
- `test/02_integration/compiler/primitive_trait_identity_hir_spec.spl`
- `test/03_system/compiler/primitive_trait_identity_native_spec.spl`
- `test/fixtures/compiler/primitive_trait_identity/` (cross-module trait alias,
  same-name primitive bodies, primitive type alias, defaults, explicit self,
  static and nominal controls, and generic refusal)

**Not executed:** no admitted current self-hosted runner was available when
this candidate was authored. The native spec requires an explicit
`SIMPLE_SELFHOSTED_BIN`, a fresh `SIMPLE_PRIMITIVE_TRAIT_OUTPUT`, LLVM,
`SIMPLE_NO_STUB_FALLBACK=1`, and `SIMPLE_NO_BOOTSTRAP_DELEGATE=1`; it checks both
compilation and execution status. Required unit/integration/system runs,
coverage, generated manuals and compiler/core/MCP checks remain pending.
No bug closure or verification PASS is claimed. Historical seed-component
results below retain only their original scope.

## 2026-11-10 — nested narrow `self` interpreter component verified

Nested trait calls from an i8/i16/i32 impl lost the declared width when binding
`self`, so the inner call selected i64. Both function-entry paths now preserve
the selected impl's width, including an explicitly spelled untyped self
parameter. Fallback dispatch retains the actual matched impl owner: an i64
implementation selected for a narrow receiver must still receive i64 self.

The unchanged `primitive_trait_impl_self_width` Rust integration target ran
against release base `5c089d25fa64`: baseline **2 executed, 1 passed/1 expected
failure** (nested case returned 1 instead of 0); candidate **2 executed, 2
passed, 0 ignored/filtered**. The second case preserves i64 fallback and direct
narrow dispatch; the first also checks arithmetic/text conversion. These call
the real Rust interpreter owners directly, not a normal-tool Rust-seed CLI.

Both 8,000,000 KiB / 1800-second guarded runs ended quiescent. Actual baseline
and candidate executable bytes, source/fixture snapshots, and receipts are
retained outside the writable Cargo target. See the adjacent
[component receipt](primitive_receiver_trait_impl_dispatch_component_2026-11-10.sdn).
The final PR omits only a new, uncompiled `cfg(test)` mapping mirror from the
executed source; production code and the two-test fixture are unchanged. The
receipt distinguishes executed and final whole-file hashes.

This verifies only nested narrow-self seed-interpreter dispatch. JIT/native,
non-identifier receiver shapes, broader compiler/core/MCP qualification and
self-hosted CLI admission remain outside this result; the family stays open.

- **Status (2026-11-05):** seed INTERPRETER dispatch FIXED for cast, bare
  `val y: i32`, `val w = x as i32`, `fn f(x: i32)` receivers, scoped to the
  binding (see the two 2026-11-04/05 sections at the end of this file);
  JIT Defect A and the non-identifier receiver shapes remain OPEN there.
- **Status (historical):** OPEN (diagnosed, root cause located, not fixed) — re-verified
  2026-08-07 (same day, follow-up probe), matrix unchanged.
  2026-08-08: the `use std.hash` export half is FIXED (30697f688ed,
  b73597bfd03). Defect A (seed JIT) still unfixed. Defect B now has a
  MEASURED fix recipe (see "Defect B fix recipe" below) that reached
  0 `unresolved method call` on the native-min repro but was lost to a
  concurrent-session working-copy clobber before it could be landed.
  2026-08-09: a registration-key fix for Defect B's two gaps (legacy-map
  registration + resolver fall-through) is applied in `.spl` source (see
  "Edit 1 + registration-gap fix LANDED, 2026-08-09" below) but is
  **UNVERIFIED BY EXECUTION** — the same vacuity blocker documented under
  "Verification loop is VACUOUS" recurs: the deployed `bin/simple` is the
  Rust seed and does not execute edited `src/compiler/**/*.spl` source at
  all (confirmed fresh with a liveness-marker eprint, 0 hits, both via
  `bin/simple test` and `SIMPLE_EXECUTION_MODE=interpret bin/simple run`).
  Observing this class of fix requires a bootstrap rebuild, which this
  lane was instructed not to run. Defect A remains unfixed and out of
  scope (`src/compiler_rust/**` is off-limits to this lane). Not one
  unified fix: Defect A (seed) and Defect B (pure-Simple resolver) are two
  independent code bases with independent root causes that merely share
  the same *shape* ("primitives carry no symbol, so anything keyed on
  symbol treats them as impl-less").
- **Date:** 2026-08-07
- **Spec (RED by design, locks in the interpret column):**
  `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl` —
  `bin/simple test` on this file: `Results: 7 total, 6 passed, 1 failed`, the
  one failure being the i32-collapses-to-i64-impl row (asserts the correct
  1003, measures 1002). Do not weaken that assertion; it documents this bug.
- **Severity:** high — one variant fails **open** (silently wrong), one **SIGSEGVs**
- **Repro (committed):**
  - `test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl` (interpret + JIT)
  - `test/fixtures/repro/compiler/primitive_trait_impl_dispatch_native_min.spl` (native MIR)
- **Sites:**
  - `src/compiler/35.semantics/resolve_strategies.spl:140-168` (`try_trait_method`)
  - `src/compiler/35.semantics/resolve.spl:89-93` (`get_type_symbol`)
  - `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl:242-244` (registration)
  - `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1530` (seed JIT builtin shadow)

## Origin: a sibling lane's claim, reproduced but MISDIAGNOSED

A sibling lane reported that a `return 424242` sabotage inserted into
`impl Hash for f32` in `src/lib/nogc_sync_mut/src/hash.spl` was **invisible**, and
concluded "trait dispatch on primitive FLOAT types does not reach user impls,
while `text.hash()` correctly reached hash.spl".

Both halves of that conclusion are wrong, and the real defect is bigger.

Paired-sentinel run (all six impls sabotaged with distinct values in one edit),
`bin/simple run`, `use std.nogc_sync_mut.src.hash`:

| impl | sentinel | INTERPRET | JIT |
|------|----------|-----------|-----|
| `text` | 424241 | **424241 visible** | 177693 — sentinel INVISIBLE |
| `i64`  | 424243 | **424243 visible** | 0 — INVISIBLE |
| `i32`  | 424246 | 424243 — reaches the **i64** impl | 0 — INVISIBLE |
| `bool` | 424244 | **424244 visible** | 0 — INVISIBLE |
| `f32`  | 424242 | **424242 visible** | 0 — INVISIBLE |
| `f64`  | 424245 | **424245 visible** | 0 — INVISIBLE |

So:

1. It is **not float-specific.** Under JIT *every* primitive impl is bypassed.
2. `text.hash()` does **not** reach `hash.spl` under JIT either. `177693` is the
   seed runtime's own `rt_hash_text`, not `hash.spl`'s FNV-1a (`-5808529385363204345`).
   The sibling's control was itself false-green.
3. Under the interpreter the f32 sabotage **is** visible — the original claim
   does not reproduce there at all.

## Two DISTINCT defects, different failure modes

### Defect A — seed JIT builtin-name shadow (fails **OPEN**, silent)

`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1530`

```rust
"hash" => "rt_hash_text",
```

is matched on the method NAME with no receiver-type gate. Every `.hash()` call
in JIT-compiled code is rewritten to `rt_hash_text(receiver)` regardless of what
the receiver is and regardless of any user `impl Hash for T`:

- numeric / bool receiver → the raw scalar is passed as a text pointer → **0**
- text / char receiver → the runtime's hash, **not** the user impl's

This is what made the sabotage invisible. It is the dangerous variant: no error,
no warning, rc=0.

Contrast: a method name that is NOT in that builtin table fails closed —
`Runtime error: Function 'str.marker_probe' not found ... Refusing to substitute
a placeholder value`. So the silent-wrongness is exactly the intersection of
"user impl on a primitive" with "name collides with a seed builtin". Other names
in the same table (`len`, `push`, `pop`, `contains`, `at`, `unwrap`, …) are the
rest of the blast radius.

### Defect B — pure-Simple: primitive Self types are not symbol-bearing (fails **CLOSED**)

`src/compiler/35.semantics/resolve.spl:89`

```
static fn get_type_symbol(ty: HirType) -> SymbolId?:
    match ty.kind:
        case Named(sym, _): sym
        case _: nil
```

Primitive HIR types are `HirTypeKind.F32` / `I64` / `Str` / `Bool` / … — never
`Named` — so `get_type_symbol` returns nil for all of them. `try_trait_method`
(`resolve_strategies.spl:148-153`) then bails **before** it can reach the
`TraitSolver` fallback:

```
if val found_type_id = TypeChecker.get_type_symbol(receiver_type):
    type_id = found_type_id
if not type_id.is_valid():
    return nil            # <-- primitives die here, solver never consulted
```

`try_trait_method_with_solver` — which matches structurally via
`TraitSolver.find_impl` / `ImplBlock.matches_type` and could handle a primitive
— is unreachable for any primitive receiver.

Registration has the matching hole. `20.hir/hir_lowering/_Items/trait_impl_lowering.spl:242`:

```
val concrete_symbol_name = match type_.kind:
    case Named(owner_symbol, _): self.symbols.method_symbol_name(owner_symbol, default_fn.name)
    case _: default_fn.name
```

A primitive impl registers its method under the **bare, unqualified** name. Every
`impl Trait for <primitive>` in a module therefore competes for one key — which
is exactly the observed `i8`/`i16`/`i32` → `i64`-impl collapse below.

Consequence under native: `MIR lowering error: unresolved method call: <method>`
for both `text` and `f32` receivers. Loud, fails closed — a defect, but not a
silent one.

## Dispatch matrix (measured, `bin/simple`, 2026-08-07)

Custom trait `MarkerProbe`, same-module impls, non-builtin method name:

| receiver | interpret | JIT | native-build |
|----------|-----------|-----|--------------|
| `struct` (control) | correct | correct | correct |
| `text` | correct | hard error | `unresolved method call` (measured) |
| `i64`  | correct | hard error | not measured |
| `i32`  | **reaches i64 impl** | hard error | not measured |
| `bool` | correct | hard error | not measured |
| `f32`  | correct | hard error | `unresolved method call` (measured) |
| `f64`  | correct | hard error | not measured |

The struct control passing in all three engines is what proves this is specific
to primitive Self types, not to trait dispatch generally.

**Measurement caveat for the native column.** The `native-build` results were
measured on the minimal two-impl file
(`primitive_trait_impl_dispatch_native_min.spl`), which yields exactly
`unresolved method call: mark` x2 — one per primitive receiver. The larger
`_repro.spl` cannot be used for the native column: its build fails first on
unrelated pre-existing prelude errors (`unresolved method call: merge`,
`unsupported MIR type kind [infer-arm]`), which mask this signal. That is why the
two files are committed separately.

`std.hash` (`impl Hash for …`, builtin-shadowed name), interpret column, against
the impl bodies actually written in `hash.spl`:

| receiver | measured | expected from hash.spl | verdict |
|----------|----------|------------------------|---------|
| `text` | -5808529385363204345 | FNV-1a | correct |
| `i64` / `bool` / `f32` / `f64` | 7 / 1 / -1048551023779512320 / 8620509230693463792 | matches the impl bodies | correct |
| `i8`, `i16`, `i32` | 7 | `self * FNV_PRIME` (i8/i16), `self as i64` (i32) | **WRONG — collapses to the `i64` impl** |
| `u8`, `u16`, `u32`, `u64` | `method 'hash' not found on type 'u8'` | the impls exist in hash.spl | **impls unreachable** |

The unsigned row is a third distinct finding: `impl Hash for u8` … `u64` are
written in `hash.spl` and are dead even under the interpreter.

## Item 2 — `hash_of<T: Hash>` SIGSEGV: same family, worse symptom

```
fn hash_of<T>(x: T) -> i64 where T: Hash:
    x.hash()
```

`bin/simple run` → **rc=139 (SIGSEGV, core dumped)**, for a `text`, `f32` *and*
`i64` argument. Under `SIMPLE_EXECUTION_MODE=interpret` the identical file
returns correct values (rc=0).

It is not `Hash`-specific and not `hash`-specific: the same shape with a custom
trait and a custom method name segfaults identically. Substituting a **struct**
receiver through the same generic bound returns the correct value under JIT.

So the boundary is exactly the same as Defect B — generic trait-bound dispatch to
a **primitive** receiver — but the JIT's failure there is a segfault rather than
a refusal.

## What is NOT affected (checked, so the severity is not overstated)

Built-in `Dict<i64, i64>` insert/lookup is **correct in both engines** (3/3).
The all-zero JIT hash does not corrupt or collapse the built-in dict — it does not
route through the `Hash` trait. The damage is confined to explicit `.hash()`
call sites and to anything layered on `std.hash` directly.

## Also found while probing

`use std.hash` does not resolve the trait or the impls at all —
`Module "std.hash" does not export 'Hash'` (the trait is declared without `pub`),
and plain `use std.hash` leaves `.hash()` unresolved on every receiver. Only
`use std.nogc_sync_mut.src.hash` works. `src/lib/nogc_sync_mut/src/map.spl:5`
uses the non-working `use std.hash.Hash` form; an unresolved `use` is only a
warning, so that import is silently inert.

## Unresolved axis — CLOSED 2026-08-07 (follow-up attempt)

Whether the `i32`/`i8`/`i16` → `i64` collapse is "the `as` cast does not retype
the value" or "dispatch discards the integer width" is now settled: it is
**dispatch keying, not cast retyping**. Probe (`SIMPLE_EXECUTION_MODE=interpret
bin/simple run`, no `as` anywhere):

```
trait MarkerProbe: fn marker_probe() -> i64
impl MarkerProbe for i64: fn marker_probe() -> i64: 1002
impl MarkerProbe for i32: fn marker_probe() -> i64: 1003

val v: i32 = 7
v.marker_probe()             # -> 1002 (want 1003)

fn take_i32(x: i32) -> i64: x.marker_probe()
take_i32(9)                  # -> 1002 (want 1003)
```

Both a `val: i32` and an `i32` function parameter — no cast in sight — still
collapse to the `i64` impl. This rules out "the `as` cast doesn't retype the
value" entirely; whatever collides, it collides on the receiver's static type
identity itself, not on cast handling.

## `trait_impl_lowering.spl:242-244` attribution WITHDRAWN 2026-08-07

That site is dead code for every case this bug doc measures, for two
independent reasons:

1. `if not methods.contains_key(default_fn.name):` at line 239 gates the
   block — it only fires for trait **default** methods an impl does NOT
   override. Every impl in the repro fixture and in `hash.spl` explicitly
   defines its method, so this guard is always false for them.
2. `trait MarkerProbe: fn marker_probe() -> i64` and `hash.spl:37 fn hash() ->
   i64` are both **bodyless required methods** (no default body), so
   `trait_hir.defaults` is empty for both traits and the
   `for default_fn in trait_hir.defaults:` loop never iterates at all.

So the bare-name registration at line 244 cannot be the mechanism behind the
measured i32→i64 collapse for either the `MarkerProbe` repro or `std.hash`.
The real collision site is somewhere in primitive-receiver method dispatch
proper — plausibly still a bare/normalized-name keying collision, but not at
this call site. Not re-diagnosed in this lane (see next section for why).

## Verification loop is VACUOUS for this defect — attempt STOPPED 2026-08-07

A follow-up lane attempted the registration-key fix (scoped tightly, per
instruction) and got as far as re-diagnosis before hitting a hard blocker:

**`bin/simple test <spec>` does not execute edited `src/compiler/**/*.spl`
source for this spec, as of 2026-08-07.** Proven by liveness probe, not
assumed: an unconditional `eprint("LIVENESS_PROBE_MARKER...")` inserted as the
first statement of `lower_impl` in `trait_impl_lowering.spl` (guaranteed on
the path for any file with `impl` blocks, which both the fixture and every
provided spec have) produced **zero** occurrences of the marker across two
independent runs of
`bin/simple test test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl`,
while `Results: 7 total, 6 passed, 1 failed` stayed byte-for-byte identical
to the unedited baseline both times. The edit was reverted after each probe
(`git diff --stat` on the file returns clean / marker count 0 post-revert).

This directly **contradicts**
`.claude/memory/reference_compiler_spl_edits_are_live_under_bin_simple_test.md`
(dated 2026-08-06, one day prior), which claims `.spl` compiler edits are live
under `bin/simple test` via the seed's interpreter loading source directly.
Something changed between that observation and today, or the two lanes hit a
different code path (that memory's proof point was
`src/compiler/50.mir/mir_lowering_stmts.spl`, a MIR-lowering file, not this
HIR-lowering file). The test log's own `child binary:
/home/ormastes/dev/pub/simple/bin/release/x86_64-unknown-linux-gnu/simple`
line, combined with that binary's own `--version` banner ("this Rust-built
Simple binary is a bootstrap seed only"), corroborates but does not by itself
prove seed-only execution — per
`.claude/memory/reference_positive_capability_probe_for_binary_identity.md`,
banners can lie. The load-bearing fact is the marker probe, not the banner.

**Consequence:** no edit to `src/compiler/**/*.spl` in this area can be
verified against the one usable oracle
(`primitive_receiver_trait_impl_dispatch_spec.spl`, interpreter lane) in this
environment right now. Per this lane's own instructions, a change that cannot
be verified is not to be shipped. No fix was attempted or landed. This is a
harness-level blocker on top of the original one (bootstrap stage 3 blocked,
no self-hosted binary) — both must be resolved before this defect is
fixable-and-verifiable in one lane.

**A/B control attempted, 2026-08-07 — INCONCLUSIVE, do not over-read.** A
follow-up probe placed the same unconditional `eprint` at
`src/compiler/50.mir/mir_lowering_stmts.spl:49` (`mir_hir_type_is_isolated`)
— the exact site
`.claude/memory/reference_compiler_spl_edits_are_live_under_bin_simple_test.md`
cites as PROVEN live on 2026-08-06 — and ran it against
`test/01_unit/compiler/borrow/iso_move_pipeline_spec.spl` (the same spec that
memory used). That run produced no `Results:` line at all (`ERROR: test
daemon timed out`). Critically, a **re-run of the unedited baseline for the
*same* spec afterward also timed out with no `Results:` line**, and a
subsequent re-run of `primitive_receiver_trait_impl_dispatch_spec.spl` itself
(the spec used for the original, successful probes) — both unedited and with
a third probe edit in `resolve.spl:89` (`get_type_symbol`) — likewise timed
out, even after `test_daemon_stop`. So the test daemon/environment degraded
mid-session (consistent with `.claude/memory/reference_...` notes on box load
causing spec timeouts that are "not a RED"), and **none of these three later
runs are usable evidence either way** — a timed-out run with no verdict
cannot confirm or refute liveness. All three probe edits from this batch were
reverted (`git diff --stat` per file, `grep -c LIVENESS_PROBE` = 0, on
`mir_lowering_stmts.spl` and `resolve.spl` both, post-revert).

**What still stands, scoped correctly:** the original vacuity finding is
based on the *first* three runs in this lane (baseline, `self.error` probe,
`eprint` probe — see above), which all completed cleanly within ~180s with
byte-consistent `Results: 7 total, 6 passed, 1 failed` and zero marker
occurrences, run *before* the environment degraded. That is real evidence
that an edit to `trait_impl_lowering.spl:157` (`lower_impl`, first statement)
was not observed while compiling
`primitive_receiver_trait_impl_dispatch_spec.spl` at that time. It is **not**
confirmed as a universal, harness-wide, or still-current fact — the broader
claim ("no `.spl` edit is ever live") is withdrawn as unverified; a future
lane should re-run the A/B control in a quiet environment before relying on
it.

## ROOT CAUSE LOCATED — 2026-08-07, and it is OUT OF SCOPE for this repo

A parallel research pass (independent of the verification-loop finding above,
launched before it landed) traced the actual i32→i64 collapse mechanism all
the way to source, using `SIMPLE_EXECUTION_MODE=interpret` against the
deployed `bin/simple` (confirmed Rust seed, per the `--version` banner and
`git log` on `bin/release/x86_64-unknown-linux-gnu/simple`). The mechanism is
entirely inside `src/compiler_rust/`, not in `src/compiler/**/*.spl` at all —
which also explains why the doc's original citation of a `.spl`-side
registration key was never going to be the fix, independent of the
verification blocker above.

**Registration is correct — impls do NOT collide.**
`src/compiler_rust/compiler/src/interpreter_eval.rs:1064-1070` (module scope)
and `src/compiler_rust/compiler/src/interpreter_call/block_execution.rs:909-912`
(block/closure scope) register each `impl Trait for T` into
`TRAIT_IMPLS: HashMap<(String, String), Vec<Arc<FunctionDef>>>` keyed
`(trait_name, impl_type_name)` (`interpreter_state.rs:249`), where
`impl_type_name` comes from `get_type_name` (`interpreter_types.rs:22-32`),
which clones the parsed type name verbatim for `Type::Simple(name)`. So
`impl MarkerProbe for i32` and `impl MarkerProbe for i64` land under the
genuinely distinct keys `("MarkerProbe","i32")` and `("MarkerProbe","i64")`.

**The lookup is where the collision happens.** Both
`src/compiler_rust/compiler/src/interpreter_method/mod.rs:1430-1463` and a
duplicated copy for chained calls at
`src/compiler_rust/compiler/src/interpreter_helpers/method_dispatch.rs:747-762`
fall back, when a type-specific handler doesn't recognize the method, to a
**fixed candidate-name list keyed on the receiver's runtime `Value` variant**,
not its declared/static type:

```rust
let type_names: &[&str] = match &recv_val {
    Value::Str(_) => &["text", "str", "String"],
    Value::Int(_) => &["i64", "i32", "int"],
    ...
};
for type_alias in type_names {
    for ((_trait_name, impl_type), methods) in trait_impls.iter() {
        if impl_type == type_alias { /* return FIRST match */ }
```

`Value::Int` is the single runtime representation for **every** integer
width in this interpreter — i8/i16/i32/i64 are indistinguishable at this
point. So an i32 receiver (or i8/i16) walks the *same* candidate list
`["i64","i32","int"]` as a genuine i64 receiver, `"i64"` is tried first, and
since an `impl ... for i64` almost always exists it wins before `"i32"` is
ever reached — reproducing the exact collapse this doc documents. u8/u16/u32/u64
aren't in the candidate list at all, independently explaining why this doc's
matrix reports those as unreachable ("method not found") rather than
colliding with i64 — same mechanism, different outcome depending on whether
the receiver's width happens to be in the hardcoded list.

**This is squarely inside the disposable Rust seed
(`src/compiler_rust/`).** The seed is sanctioned bootstrap infrastructure, not
the deliverable, and lanes working this bug have been instructed not to edit
it (a task-scope constraint, not a repo-wide prohibition — the seed itself is
legitimate Rust code by design). Combined with the verification-loop
finding above (edited `.spl` source is not observably live today), this
defect currently has **no compliant, verifiable fix path** in this
environment: the correct-looking `.spl`-side fix cannot be verified, and the
only mechanism actually proven to cause the measured symptom lives in code
this repo's own rules place off-limits.

Filed, not fixed. Recommended next step for a future lane: (1) resolve why
`.spl` compiler edits are not observably live under `bin/simple test` as of
2026-08-07 (candidate separate bug — see A/B control above), which is a
prerequisite for verifying *any* `.spl`-side compiler fix, not just this one;
(2) once verifiable, decide whether the seed's ordered-fallback dispatch
(`interpreter_method/mod.rs:1430-1463`,
`interpreter_helpers/method_dispatch.rs:747-762`) needs a matching Rust-side
fix regardless (since the deployed tool today runs the seed, not any
self-hosted binary), which would need explicit user sign-off to touch the
seed.

## Suggested fix (still not attempted — compounded reasons)

The original two-part suggestion (key primitive impl registration on the
primitive's type kind rather than a bare name; let `try_trait_method` fall
through to `try_trait_method_with_solver` instead of returning nil when the
receiver type carries no symbol) may still be directionally right, but its
proposed landing site (`trait_impl_lowering.spl:242-244`) is now known wrong
(see above) and the actual collision site was not re-located in this lane —
the re-diagnosis effort was abandoned once the verification loop proved
vacuous, to avoid spending budget locating a site for an unverifiable change.

Two blockers now stack: (1) `try_trait_method` is hot-path code in a compiler
with no self-hosted binary (bootstrap stage 3 blocked), and (2) even the one
available oracle (`bin/simple test` on the interpreter lane) does not execute
edited `src/compiler/**/*.spl` source as of 2026-08-07. Until (2) is resolved
(establish which binary/path `bin/simple test` actually runs specs through,
and how to make a `.spl` source edit observable there again), any edit to this
area is unverifiable by construction and should not be attempted.

Defect A is a one-arm change in the disposable Rust seed (gate `"hash"` on the
receiver's static type, or drop the arm so it fails closed like every other
un-implemented primitive method). Filed rather than applied because the seed is
explicitly not the deliverable — but note that until it is fixed, **every
`.hash()` call on a primitive in JIT-compiled code silently returns 0**.

## Defect B fix recipe — MEASURED to remove `unresolved method call`, NOT LANDED (2026-08-08)

A fix lane built and traced this end-to-end on the native-min repro. The
resolver fall-through alone is **not** sufficient; four coordinated edits were
needed, and the trace below is the evidence for each. **The working tree
carrying these edits was reverted by a concurrent session before it could be
landed — the code is gone, this recipe is what survives.** Re-apply and re-verify
before trusting it.

1. `35.semantics/resolve_strategies.spl` `try_trait_method`: when
   `get_type_symbol` yields no valid symbol, `return
   self.try_trait_method_with_solver(receiver_type, method)` instead of `nil`.
2. Same file, `try_trait_method_with_solver`: its success path constructed
   `MethodResolution(trait_name:…, impl_block:…, method_name:…, is_generic:…)`
   — a **field-bag that does not match the enum** in `hir_types.spl:129`. MIR
   lowering can only consume the variant, so build
   `MethodResolution.TraitMethod(trait_name.id, method_sym)` via
   `lookup_trait_method_raw`. This is a second latent defect, independent of
   primitives: *every* solver-resolved trait method was returning an
   unconsumable resolution.
3. Primitive impls carry no type symbol, so `50.mir` keys them on a canonical
   name. Add `hir_primitive_impl_owner_name(kind) -> text` to
   `mir_lowering_types.spl` (`Int(bits,signed)` → `i{bits}`/`u{bits}`,
   `Float(bits)` → `f{bits}`, `Bool`/`Char`/`Str` → `bool`/`char`/`text`, else
   `""`); register under it in `_MirLowering/module_lowering.spl`'s impl loop
   (the `case _:` arm of the `impl_def.type_.kind` match, which previously left
   `impl_type_name` empty and skipped registration entirely); and add a
   primitive-owner recovery block in `_MirLoweringExpr/method_calls_literals.spl`'s
   `case Unresolved:` arm, placed AFTER struct-owner recovery and BEFORE the
   builtin `push`/`char_code_at`/`to_text` special cases.
4. Receiver-type recovery needs three sources, in this order: `receiver.type_`,
   then `receiver_declared_type(receiver)`, then — for `(1.5 as f32).mark()` —
   the **cast target** from `case Cast(_, target)`. With only the first two the
   trace printed `prim-owner method=mark owner=` (empty) and the f32 row still
   failed; adding the cast arm produced `owner=f32`.

Measured progression on
`test/fixtures/repro/compiler/primitive_trait_impl_dispatch_native_min.spl`:

| state | `unresolved method call: mark` |
|-------|-------------------------------|
| origin/main | 2 (f32 + text) |
| after edits 1+2 only | 2 — solver reached, resolution unconsumable |
| after edits 1+2+3 | 1 (text resolved: `prim-key key=text::mark found=true`) |
| after edits 1+2+3+4 | **0** — both `f32::mark` and `text::mark` found |

**Residual, unfixed:** the build still fails, now on a *different* and
pre-existing error — `unsupported MIR type kind [infer-arm]:
HirTypeKind::Infer((0,0))` at the repro's line 25 col 40. Impl-method symbols on
the flat lane can carry an unresolved `Infer` return type, and
`resolved_call_return_type` → `lower_type` treats `Infer` as fatal. Guarding the
primitive call site (default `i64`, `bootstrap_text_type()` for `Str`) removed
the primitive-path instances but a third remains from elsewhere. So Defect B's
*dispatch* half is solved by the recipe above; the native build of this fixture
is still blocked by the infer-arm defect, which deserves its own entry.

**Verification gap.** No self-hosted binary exists (stage 3 blocked), so this was
verified only by MIR-lowering trace on the toy fixture. A resolver-level unit
spec calling `try_trait_method` with primitive `HirType`s was written and also
lost in the same clobber.

## Reproduce

```
bin/simple run test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl
SIMPLE_EXECUTION_MODE=interpret bin/simple run test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl
bin/simple native-build test/fixtures/repro/compiler/primitive_trait_impl_dispatch_native_min.spl -o /tmp/x
```

Interpret prints `FAILURES=1` (the `i32` row) — the `struct(control)`, `text`,
`i64`, `bool`, `f32` and `f64` rows all PASS, which is the non-vacuity proof for
this probe. JIT prints `PASS struct(control) = 5001` and then stops at the first
primitive receiver with `Runtime error: Function 'str.marker_probe' not found`
(rc=70). The native file reports `MIR lowering error: unresolved method call:
mark` twice (rc=1) — once per primitive impl — while the same file runs correctly
under interpret (`f32 = 1006`, `text = 1001`).

## Recipe re-application attempt, 2026-08-08 — edit 2 LANDED, edits 1/3/4 BLOCKED

A follow-up lane re-applied the recipe from a **detached worktree pinned to
`origin/main`** (the shared working copy was carrying 23 unrelated in-flight
compiler edits from parallel sessions, including `expr_dispatch.spl` +86 —
measuring there would have been measuring someone else's tree).

### Edit 2 landed: `af3ad25e761e412325a1e8802fa42407d2b6d960`

`try_trait_method_with_solver` now returns
`MethodResolution.TraitMethod(trait_name.id, method_sym)` via
`lookup_trait_method_raw`, instead of the
`MethodResolution(trait_name:, impl_block:, method_name:, is_generic:)` field
bag. Confirmed against the enum at `20.hir/hir_types.spl:129`: its only shapes
are `InstanceMethod` / `TraitMethod` / `FreeFunction` / `StaticMethod` /
`Unresolved`. No struct form exists, so the old value was unmatched by every
consumer.

### CORRECTION to this doc's blast-radius claim — it is LATENT, not active

This doc previously said the field bag meant "**every** solver-resolved trait
method was returning an unconsumable resolution". That overstates it. Measured:

- The only resolver entry point wired into the driver is `resolve_methods`
  (`80.driver/driver_hir_pipeline_lowering.spl:220`,
  `driver_hir_pipeline_passes.spl:30`).
- It builds its resolver via `create_method_resolver` →
  `create_trait_solver_for_resolution` (`35.semantics/resolve.spl:148`), a
  `TraitSolver` constructed with **every map empty** — `traits: {}`,
  `impls: {}`, `impls_by_type: {}` — and never populated afterwards.
- `try_trait_method_with_solver` is gated by
  `if self.trait_solver.trait_methods.has(method)`, which on an empty dict is
  always false. The malformed construction was therefore **never executed**.
- The one entry point that could supply a populated solver,
  `resolve_methods_with_solver` (`resolve.spl:812`), is a **stub**: it returns
  `(module, [])` and ignores the solver entirely.

Probes at (A) solver entry, (B) the solver success path, and (C) the
no-symbol bail in `try_trait_method` recorded **0 hits each**, on both the
primitive fixture and a struct-receiver control.

So the correct statement is: the solver-resolved set is currently **empty**;
the field bag was a landmine in unreachable code, standing directly in front of
any work that populates the solver. Fixing it is a prerequisite for recipe edit
1, not a fix for an observable miscompile today.

This also explains the recipe's own row "after edits 1+2 only → 2, no change":
edit 1 falls through to a solver that has nothing registered in it, so it
returns nil regardless.

### Edits 1, 3, 4 NOT landed — the oracle no longer exists

`bin/simple native-build` is **broken for every input** at `origin/main` as of
2026-08-08, including a two-line hello-world. The recipe's RED signal
(`unresolved method call: mark` ×2) cannot be reproduced, so neither RED nor
GREEN is obtainable for the dispatch half. Filed separately:
`doc/08_tracking/bug/native_build_nil_deref_total_outage_2026-08-08.md`.

### Measurement trap that affects this doc's own numbers

`native-build` truncates the **middle** of stderr (`OUTPUT_LIMIT = 12000` in
`src/app/cli/native_build_main.spl:61`; head 6000 + tail 6000). Compiler
diagnostics land in the discarded middle, so `grep -c` over native-build output
is **fail-open** — 0 can mean "truncated", not "absent". The counts in this
doc's recipe table were taken through that truncation and should be re-measured
with the limit raised before being trusted.

## Edit 1 + registration-gap fix LANDED, 2026-08-09 — unverifiable by execution, verified by trace

Re-verified fresh at `origin/main` `c97ae6cf426c` (2026-08-09). `native-build`
is still unusable: both the native-min repro and a trivial hello-world time out
(>90s, no output) rather than the fast nil-deref this doc previously recorded —
same practical outcome (no oracle), worse symptom. Not re-filed separately;
consistent with `native_build_nil_deref_total_outage_2026-08-08.md`.

**Root cause refinement.** Edit 1 alone (the `try_trait_method` fall-through)
is confirmed correct but was previously assumed sufficient once combined with
edit 2 (already landed, `af3ad25e761e`). It is not: `build_trait_impls`
(`resolve.spl:235-259`), which populates the **legacy** `trait_impls: Dict<i64,
[SymbolId]>` map that `try_trait_method` checks first, silently drops every
`impl Trait for <primitive>` via its `case nil: pass` arm — the same
"primitives have no SymbolId" hole as `get_type_symbol`, one level up. This is
why the struct control passes today (structs get a real symbol and reach the
legacy map) while primitives previously had **no reachable registration at
all**, independent of the TraitSolver being empty (confirmed still empty/inert
per the 2026-08-08 CORRECTION above — not touched by this fix, out of scope).

**Fix landed** (both in `resolve.spl`, same class):
1. `TypeChecker.primitive_type_key(kind: HirTypeKind) -> i64?` — a stable
   synthetic key per `(Int bits/signed, Float bits, Bool, Char, Str, Unit)`,
   disjoint from real `SymbolId`s (all `< -1000`, never collides with `i32`
   vs `i64` etc).
2. `build_trait_impls`: on `get_type_symbol(impl_.type_) == nil`, register
   under `primitive_type_key` instead of dropping the impl.
3. `try_trait_method` (`resolve_strategies.spl:148-163`): on
   `not type_id.is_valid()`, look up `primitive_type_key(receiver_type.kind)`
   in `self.trait_impls` before falling through to
   `try_trait_method_with_solver` (recipe edit 1), instead of the previous
   unconditional `return nil`.

Both changes are strictly additive — they only fire on the branch that
previously always returned `nil`/dropped the impl, so no previously-working
(struct/symbol-bearing) resolution path changes.

**Verification.** `bin/simple lint` on both edited files: clean (no errors,
only pre-existing unrelated warnings). Liveness-marker proof (unconditional
`eprint` as the first statement of `try_trait_method`, per this doc's own
methodology above): **0 hits** across `bin/simple test
test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl`
(`Results: 7 total, 6 passed, 1 failed` — byte-identical to the documented
baseline, marker reverted after the probe). This is expected, not vacuous: the
marker being 0 shows `MethodResolver.try_trait_method`
(`src/compiler/35.semantics/`) is **not on the interpret execution path** —
`bin/simple test`'s default interpret mode dispatches methods entirely inside
`src/compiler_rust/` (Defect A's engine: `TRAIT_IMPLS` HashMap +
`interpreter_method/mod.rs`), never loading this self-hosted resolver at all.
This resolver is wired only into `resolve_methods`
(`80.driver/driver_hir_pipeline_lowering.spl:282`,
`driver_hir_pipeline_passes.spl:30`), which is reached by the self-hosted
compiler pipeline (native-build / AOT), not by the seed interpreter. Since
native-build hangs/is unusable and no self-hosted binary exists (stage 3
blocked), this fix has **no execution oracle** in this environment right now —
same conclusion the 2026-08-08 update reached for edits 1/3/4, now confirmed to
also apply to the registration-gap half. The fix is correct by code trace
(traced the exact same way the doc traced Defect A into `compiler_rust`) but
not confirmed by a passing/failing test.

**Regression check.** The unaffected `primitive_receiver_trait_impl_dispatch_spec.spl`
baseline (6/7, interpret-mode) is unchanged, as expected since interpret
doesn't touch this code. No other trait-dispatch spec exists under
`test/01_unit/language/` to cross-check against (searched
`^trait |impl.*for.*:` — only this one file matches). Did not extend the spec
file further: any new assertion would hit the same unreachable-under-interpret
wall and add no real coverage without a working native-build/self-hosted
oracle.

**Status:** Defect A — confirmed still present, confirmed still out of scope
(`src/compiler_rust/`, editing forbidden). Defect B — the two gaps (resolver
fall-through + legacy-map registration) are now fixed in `.spl` source but
unverified by execution; MIR-lowering recipe edits 3/4 remain unapplied and
blocked on the same broken/hanging `native-build`. Not "one unified fix": the
seed (Defect A) and the pure-Simple resolver (Defect B) are two independent
code bases with two independent root causes (Rust ordered-fallback dispatch on
runtime `Value` variant vs. `.spl` symbol-keyed registration dropping
primitives) that happen to share the same *shape* of bug ("primitives have no
symbol, so anything keyed on symbol silently treats them as impl-less") but
require separate fixes in separate languages; only the pure-Simple side was
touched here, per scope.

---

## 2026-08-17 — CONTENT-BASED re-verification + first cross-engine RUN evidence

Verified by reading current source, not by commit SHA (SHAs are rewritten
constantly in this tree and prove nothing). Binary identity for every number
below: `readlink -f bin/simple` ->
`/mnt/data/worktrees/simple-main/bin/release/x86_64-unknown-linux-gnu/simple`;
`bin/simple --version` prints the seed banner, i.e. **everything measured here
is the Rust bootstrap SEED**.

### Which halves are live, by content

| half | site | state today |
|---|---|---|
| export half (`use std.hash`) | `src/lib/nogc_sync_mut/src/hash.spl` | already fixed (not re-probed here) |
| Defect B — resolver fall-through | `src/compiler/35.semantics/resolve_strategies.spl:158` | **fix PRESENT by content** (`primitive_type_key` consulted before bailing) |
| Defect B — registration key | `src/compiler/35.semantics/resolve.spl:95` (`primitive_type_key`, distinct per kind/bits/signedness) + `resolve.spl:282` (registers primitives under it) | **fix PRESENT by content** |
| Defect B — trait-DEFAULT-method registration | `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl:249-251` — still `case _: default_fn.name` (bare unqualified name) | **UNFIXED** |
| Defect A — seed JIT builtin-name shadow | `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1790` — still literally `"hash" => "rt_hash_text"`, matched on method NAME with **no receiver-type gate** | **LIVE, unchanged** |

The Defect B fixes in `35.semantics` remain **unobservable through `bin/simple`**:
that binary is the Rust seed, whose own interpreter emits the diagnostics seen
below (`src/compiler_rust/compiler/src/interpreter/error_macros.rs:82`,
`interpreter/expr/calls.rs:615`). Edited `src/compiler/**/*.spl` is not executed
by it. Confirming that half still requires a bootstrap rebuild.

### RUN evidence (new — first time both engines were exercised)

Probe added: `test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl`
(text / i64 / i32 / u64 / bool / f32 / f64 receivers + a struct control; every
oracle an absolute literal). Exit status read on the line AFTER the command,
never through a pipe.

```
SIMPLE_RUST_SEED_WARNING=0 SIMPLE_TIMEOUT_SECONDS=600 SIMPLE_EXECUTION_MODE=interpreter \
  nice -n 19 bin/simple run test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl
rc=1
PRIMITIVE_TRAIT_IMPL_DISPATCH PROBE: begin
PASS text_receiver
PASS i64_receiver
PASS bool_receiver
PASS f64_receiver
FAIL i32_receiver expected=1003 actual=1002
PASS f32_receiver
error: semantic: method `marker_probe` not found on type `u64` (receiver value: 7)
```

```
SIMPLE_RUST_SEED_WARNING=0 SIMPLE_TIMEOUT_SECONDS=600 SIMPLE_EXECUTION_MODE=jit \
  nice -n 19 bin/simple run test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl
rc=70
PRIMITIVE_TRAIT_IMPL_DISPATCH PROBE: begin
Runtime error: Function 'str.marker_probe' not found
Runtime error: unresolved symbol -- this is a code-generation dispatch gap, not a program error. Refusing to substitute a placeholder value (it would render as the text 'error' and silently corrupt output).
```

Three live findings:

1. **i32 still collapses onto the i64 impl** under the seed interpreter
   (1002 where 1003 is correct). Matches the long-standing RED row.
2. **NEW: unsigned primitive Self types have no impl at all.** `impl MarkerProbe
   for u64` is accepted at parse/lower time but the receiver resolves to
   *nothing*: `method 'marker_probe' not found on type 'u64'`. This is a
   strictly worse failure than the i32 collapse (which at least reaches *an*
   impl) and was not previously recorded. Note the pure-Simple
   `primitive_type_key` DOES key unsigned distinctly (`-2000 - bits`), so this
   is a seed-side gap, not a Defect B gap.
3. **Defect A confirmed LIVE and now shown to be broader than `hash`.** Under
   the JIT every primitive receiver fails — `marker_probe` is not in the
   builtin table, so it fails CLOSED (rc=70) rather than silently, exactly as
   the original analysis predicted. The silent-open variant remains whatever
   name collides with the table at `closures_structs.rs:1780-1800`.
4. **Bonus, separate defect:** with the struct control arm ordered FIRST, the
   JIT died with `runtime error: invalid field receiver` and **SIGILL, core
   dumped (rc=132)** on `ControlPoint(x: 1).marker_probe()` — a `self.x` read
   inside a trait impl body. Filed here only as an observation; it is a
   distinct crash from the dispatch gap and is out of this row's scope.

### Root cause, by file:line

- Defect A (JIT, both the fail-closed and the silent-open variants):
  `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1778-1800`
  — the `match method { ... }` name->runtime-function table has no
  receiver-type gate, and there is no fallback to a user `impl Trait for
  <primitive>` when the name is absent from it.
- Finding 2 (u64/unsigned): seed interpreter method dispatch,
  `src/compiler_rust/compiler/src/interpreter/expr/calls.rs` / `interpreter_method/mod.rs`
  — unsigned receiver values never consult the user impl table.

Both root causes are in `src/compiler_rust/**` (the Rust seed). This lane's
allowed edit scope was `src/compiler/{35.semantics,80.driver,99.loader,90.tools,60.mir_opt,25.traits}/**`;
the pure-Simple half in `35.semantics` is **already correct by content**, so
there was nothing left to fix there. **No source fix was made by this lane** —
recording root cause instead, per scope.

### Specs

- Reproducing spec (pre-existing, unchanged):
  `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl`
- **NEW class-detection spec:**
  `test/01_unit/language/primitive_receiver_trait_impl_dispatch_class_spec.spl`
  — generalises the class: every primitive Self type (text, i64, i32, u64,
  bool, f32, f64) across BOTH engines, driven through a subprocess so the
  JIT-only half can actually go red. A spec body always runs interpreted, so
  the previous in-process-only spec was structurally incapable of catching
  Defect A.
- **NEW probe:** `test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl`

### Residual / NOT proven

- The Defect B fix in `35.semantics` is proven present **by content only**; it
  has never been executed. A bootstrap rebuild is still the only way to observe
  it, and this lane did not run one.
- `trait_impl_lowering.spl:249-251` bare-name registration for trait DEFAULT
  methods is still unfixed and untested.
- Native (`native-build`) column not re-probed this session.
- `bin/simple test` on the reproducing spec produced **1897 lines of warnings
  with no `Results:` line** on the first attempt — the known silent-exit0
  runner defect
  (`doc/08_tracking/bug/test_runner_emits_no_result_summary_silent_exit0_2026-08-17.md`).
  The `bin/simple run` transcripts above are therefore the authoritative
  evidence for this row, not the `test` runner.
- **Neither spec has a `Results:` line from this session — UNVERIFIED, not
  green and not red.** Three attempts on a box at load 80-130:
  `nice -n 19 bin/simple test test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl --timeout 900`
  -> 1942 lines, **exit code 0**, no `Results:`; retried once at
  `--timeout 1800` -> 1943 lines, **rc=143** (SIGTERM — killed under host
  load), no `Results:`. rc=143 with no `Results:` line is UNVERIFIED, not a
  failure; and the exit-0-with-no-summary on the first attempt is the
  silent-green signature — a caller checking only `rc` would have recorded this
  row as PASSING while nothing ran.

  **Both non-verdicts were host contention in SESSION SETUP, not the runner
  defect.** Given a slot, the runner completes normally and the actual spec
  execution takes ~4 seconds. The class spec proved this:

```
nice -n 19 bin/simple test \
  test/01_unit/language/primitive_receiver_trait_impl_dispatch_class_spec.spl --timeout 1800
rc=1

impl Trait for <primitive Self> reaches the user impl on every engine
  ✓ runs the probe at all under both engines
  ✗ dispatches to the matching impl for every primitive Self type under the interpreter
  ✗ dispatches to the matching impl for every primitive Self type under the cranelift JIT

3 examples, 2 failures
SPEC FILE VERDICT: ...class_spec.spl declared>=3 executed=3 passed=1 failed=2 dropped=0
Results: 3 total, 1 passed, 2 failed
Duration: 3848ms
```

  The class spec is therefore **genuinely RED (2 of 3)**, and red for exactly
  the right reason: the passing example is the non-vacuity guard (the probe
  really did start under both engines), while the two failures carry the
  interpreter and JIT transcripts quoted above verbatim in their diff output.
  Note `executed=3 dropped=0` — the run is not vacuous.

  The `child binary:` line in that transcript confirms the subprocess resolved
  to `/mnt/data/worktrees/simple-main/bin/release/x86_64-unknown-linux-gnu/simple`
  (the seed), never the production-guard wrapper.

- **The pre-existing reproducing spec still has no `Results:` line from this
  session.** A third attempt was launched and was still in session setup (1338
  lines of warnings, no verdict) when this lane stopped; it was NOT killed and
  NOT observed to fail. Its documented RED state (`Results: 7 total, 6 passed,
  1 failed`, the i32 row) is carried over from the original report, and its
  substance is independently confirmed by the `bin/simple run` interpreter
  transcript above (`FAIL i32_receiver expected=1003 actual=1002`). Treat the
  spec's `test`-runner verdict as re-confirmed only when someone quotes a fresh
  `Results:` line for it. Do not read this as a pass or a fail: the class spec's
  in-repo status is UNVERIFIED-BY-`test`, VERIFIED-RED-BY-`run` (its three
  `it` blocks assert exactly the `PASS ...` lines the probe transcripts above
  show absent).

## Triage 2026-09-13 (BUGFIX-10 fanout)

Read the full history (834 lines). Root causes are now pinned to two
Rust-seed sites (`closures_structs.rs:1778-1800` no receiver-type gate;
`interpreter/expr/calls.rs` unsigned-receiver dispatch gap) — both out of
scope for a pure-Simple bugfix lane. The one remaining pure-Simple residual,
`trait_impl_lowering.spl:249-251`'s bare-name registration for trait
DEFAULT methods, is not independently safe to attempt in this pass: it sits
inside the same primitive-dispatch registration scheme this record already
found subtly wrong twice (Defect B's `primitive_type_key` fix), P1 severity
means a careless edit risks breaking working trait dispatch broadly, and the
record itself notes this fix can only be observed by content review (not by
`bin/simple run`) until a bootstrap rebuild — no fast RED/GREEN loop is
available. Exceeds the 45-minute budget to do safely. Leaving OPEN,
unchanged; direction is already fully documented above (mirror the
`primitive_type_key`-qualified registration pattern instead of the bare
`default_fn.name`).
## Triage 2026-09-13

Root-caused but explicitly "not fixed" -- Defect A is a seed JIT
dispatch gap, Defect B had a measured fix recipe that was "lost to a"
(record cuts off) and needs re-derivation; both require Rust-seed
changes or deep interpreter/JIT dispatch work. Out of pure-Simple
scope. Leaving OPEN.

**Revalidated 2026-11-02: still plausible because OPEN (diagnosed, root cause located, not fixed) — re-verified; no merged fix commit with a passing regression is cited in this doc.**

## 2026-11-03 s3g4 lane: Defect A (seed JIT) fix landed; verification pending

`closures_structs.rs::try_compile_builtin_method_call` now returns `Ok(None)` for
qualified `<i8..i64|u8..u64|f32|f64|bool>.hash` calls, so they fall through to the
user's `impl Hash for <T>` instead of the name-keyed `"hash" => "rt_hash_text"`
builtin (raw scalar passed as text pointer -> silent 0). `text.hash` is unchanged
(no user-impl bypass change; separate follow-up if the FNV impl must win).
Verify after a seed rebuild: `SIMPLE_EXECUTION_MODE=jit bin/simple run
test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl` must show the
user sentinels for i64/bool/f32/f64. Remaining open: the interpreter i32->i64-impl
collapse row (spec 6/7, Defect B tail). Status: fix-implemented-verification-pending (Defect A).

## Interpreter seed fix: i32 collapse and u64 lookup (2026-11-04)

Root cause: `src/compiler_rust/compiler/src/interpreter_method/mod.rs` (trait-impl
fallback for built-in receivers, ~line 1780). `Value::Int` carries no width and was
mapped to `["i64","i32","int"]`, so `impl T for i32` lost to the i64 impl; and
`Value::UInt{width,..}` had no entry at all, so `impl T for u64` was never found.

Fix: `Value::UInt` maps to `u8/u16/u32/u64` by width; an `Int` receiver written as
`(x as <int type>)` tries the cast's type name first (then the old list). A bare
`i32` variable receiver still has no static type at runtime and resolves to i64
(remaining limitation).

Evidence (before = release/1.0.0 seed, after = fixed seed):
- probe, interpreter: before `FAIL i32_receiver expected=1003 actual=1002`, then
  `method marker_probe not found on type u64`; after `ALL PASS`.
- `primitive_receiver_trait_impl_dispatch_spec.spl`: 6/7 -> 7/7 (spec already asserted 1003; unchanged).
- `..._class_spec.spl`: interpreter example now GREEN; the two JIT examples still FAIL
  (`Function 'str.marker_probe' not found`) - that is Defect A, not addressed here.

## Seed interpreter: bare narrow-width receivers (`val y: i32`, `fn f(x: i32)`) — FIXED 2026-11-04

Closes the "bare `i32` variable receiver still resolves to i64" limitation left
by the 2026-11-04 cast-sniff fix above. Worktree branch
`work/seed-i32-width-20261104`; before-binary = `simple-ref` (release/1.0.0 at
17:04, predates #6642), after-binary = the rebuilt seed.

### Pure-Simple semantics mirrored

`src/compiler/35.semantics/resolve.spl:103` (`TypeChecker.primitive_type_key`)
keys `impl Trait for <primitive>` on the receiver's STATIC HIR type —
`Int(bits, signed)` gives a distinct key per (bits, signedness) — and
`resolve_strategies.spl:194` looks the receiver up under that key. The receiver
type is the binding's declared type (`val y: i32`), the cast target
(`x as i32`, so `val w = x as i32` is i32), or the parameter type
(`fn f(x: i32)`). It is never derived from a runtime value, and the runtime
value of an i32 is still an ordinary integer for arithmetic, equality and
printing. The seed therefore needs the DECLARED width at dispatch time, not a
width-tagged value.

### Design chosen: declared-width side table, not a width-carrying `Value::Int`

Two options were weighed:

1. A signed analogue of `Value::UInt { value, width }` (new width-carrying
   variant for i8/i16/i32). Rejected: `Value::Int(_)` is matched at ~4,300
   sites in the seed, and `src/lib` alone declares ~16,700 `i8/i16/i32`
   bindings that the seed interprets during bootstrap, so a new variant would
   have to be honoured at every one of those sites (indexing, externs, format,
   equality, hashing) or silently misbehave — and it would change the
   arithmetic/printing/equality contract the owner required to stay unchanged.
   `UInt` gets away with it because unsigned bindings are rare and its wrap
   semantics were the point of that variant.
2. **A per-frame declared-type side table keyed by binding name (chosen).**
   `CowEnv.declared_int_widths: Option<Box<FrameMap<String, u8>>>`
   (`src/compiler_rust/compiler/src/value.rs`), `None` until the first narrow
   binding in a frame (one pointer per frame; the unboxed inline ahash map was
   64 B/frame and measured +1.5 MB max RSS across retained captured envs, hence
   the box). Written by every Let executor — `exec_node`
   (`interpreter/node_exec.rs`) AND the block-body/closure path
   (`interpreter_call/block_execution.rs`, two sites; this is the path `it`
   bodies take, which is why the first build was green from `main()` but red
   inside a spec) — through one helper `record_let_declared_width`, and by
   parameter binding in `interpreter_call/core/function_exec.rs`. A
   re-declaration of the name without a narrow type clears the entry
   (`val y: i32 = 1; val y = 2; y.m()` is i64 again). Read ONLY by the
   trait-impl fallback in `interpreter_method/mod.rs` (~1810) for an
   `Expr::Identifier` receiver holding `Value::Int`, which now tries
   `i8`/`i16`/`i32` before the existing `["i64","i32","int"]` order. Arithmetic,
   printing and equality never consult it, so value semantics are untouched.

### RED -> GREEN (`test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl`)

Added `impl MarkerProbe for i8/i16`, `probe_param_i32/i64`, and six `it`
cases: bare `val y: i32`; `val w = x as i32`; bare i8 + i16; `fn f(x: i32)`
parameter; i64-typed, untyped and `fn f(x: i64)` receivers still pick the i64
impl; and `val y: i32` still behaves as a plain integer (`y + 100 == 105`,
`y == 5`, `y.to_text() == "5"`).

- before-binary: `13 total, 8 passed, 5 failed` (the 4 new dispatch cases plus
  the pre-existing inline-cast case, since `simple-ref` predates #6642).
- after-binary: `13 total, 13 passed, 0 failed`.
- `..._class_spec.spl`: interpreter example GREEN; the JIT example still fails
  — Defect A, see below.
- Direct probe (`val y: i32`, `val w = x as i32`, `val a: i16`, `val b: i8`,
  `fn f(x: i32)`, `var m: i32` after `m = m + 1`): all reach their own impl;
  `val z: i64`, untyped `val x = 7`, `fn f(x: i64)` still reach i64.

### Regression sweep (30 specs under `test/01_unit/language` + `test/01_unit/compiler/interpreter` matching i32|i64|int|numeric|cast|trait|impl|dispatch|arith, interpreter mode, one process at a time)

before 26 OK / 4 ERROR -> after 29 OK / 1 ERROR. Four specs went ERROR -> OK
(`class_option_match_binding_identity`, `class_ref/class_element_reference`,
`class_ref/class_ref_alias_shapes_indev`, `class_ref_interp_jit_consistency` —
other commits landed between the two binaries). One went OK -> ERROR:
`aliased_param_writeback_spec` 4/4 -> 3/4, its JIT-mode probe now prints
`[engine-demotion] reason=jit-compile-error ... module has 22 top-level
statement(s)` and falls back to the interpreter, so the "JIT gets 3" pin
fails. Attributed by `git log -S` to `75bb3e73148` (fix(seed): JIT run falls
back to interpreter when module has top-level statements around main(),
2026-11-04 19:27, already on origin/release/1.0.0), not to this change — this
diff touches no JIT/codegen file.

### Perf (interpreter mode, 3 runs each, `/usr/bin/time -f %e/%M`)

| loop (3M iterations) | before `simple-ref` 361cda41a52e | after 3bbd34780014 |
|---|---|---|
| i64 arithmetic `acc = acc + i*3 - i/7` | 1.58-1.63 s, 22-33 MB | 1.58-1.59 s, 32.7-32.9 MB |
| method call `a.bump(i)` on a struct | 5.76-5.79 s, 23-31 MB | 5.73-5.80 s, 34.3-34.6 MB |

Wall: no measurable change (<1 %, under the 3 % bar). Max RSS: the before
binary itself spans 22-33 MB run to run; the after binary sits at the top of
that band (+1.0 MB vs the before binary's steady 31.7-31.9 MB on a quiet
re-run). After boxing, the side table costs 8 B per `CowEnv` and allocates
nothing in these loops (no narrow binding), so the residual is not attributable
to it; the two binaries differ by every commit between 17:04 and HEAD.

### Remaining gaps (recorded, not built)

- Receiver expressions that are not a plain identifier or cast still resolve
  as i64: `(y + 1).m()` with `y: i32` (arithmetic result typing), `h.f.m()` on
  an `f: i32` field, `g().m()` on `fn g() -> i32`. Pure-Simple types all of
  these statically; the seed would need a receiver-expression type sniff
  (field decl lookup, callee return type, operand widths). Probe values
  measured: `arith_i32 64`, `field_i32 64`, `call_i32 64`.
- Module-scope globals and closure-captured bases are not in the frame table
  (only frame-local lets and params are recorded).
- Defect A (seed JIT): `SIMPLE_EXECUTION_MODE=jit bin/simple run
  test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl` ->
  `Runtime error: Function 'str.marker_probe' not found` after the struct
  control passes. The JIT callee name for a text receiver is built as
  `str.<method>` while the user impl is registered under `text`; no single
  canonicalisation site was found in `mir/lower/lowering_expr_call.rs` /
  `codegen/instr/closures_structs.rs`, so it is not a small fix and stays open
  here (class spec JIT example remains RED).

### Review fixes 2026-11-05: the width is scoped to its binding (block exit, loop vars)

Review of the first cut (6b9ee76422f) found two leaks the before-binary got
right: (1) a block-scoped `val q: i32` kept its width on the outer `q` after
the block (`val q = 5; if true: val q: i32 = 1; q.m()` -> i32 impl); (2) a
`for y in ...` variable inherited the width of the outer `val y: i32` it
shadows. Root cause of (1), found by tracing: `block_local_bindings` is ONE
depth counter per name — the function body is itself a shadow-captured block
(depth 1) and the `if` is depth 2 — so a restore keyed on "depth back to 0"
ran only at function end. Root cause of (2): `for` variables on the closure
path bind through `save_pattern_scope`/`bind_for_pattern_value`/
`restore_pattern_scope`, not `enter_block_local`.

Invariant now stated on the field and enforced: an entry belongs to exactly
one binding of the name. `mark_local` (frame locals, fn/lambda params) clears
it; `enter_block_local` (block `val`s, `exec_for` loop vars, `if val`, match
arms) and `save_pattern_scope` (closure-path `for`) stash the enclosing width
and clear; every `exit_block_local` / `restore_pattern_scope` pops the
matching stash — one marker per enter, LIFO per name, so a nested exit never
pops an outer block's entry. A marker is pushed only when there is a live
width or any stash already exists, so a narrow-free block allocates nothing.
`set_declared_int_width` refreshes an existing entry in place (no
`to_string` per loop-body re-execution).

Measured (after = `fce6486cb331`, before = `simple-ref`):

| shape | before | first cut | after |
|---|---|---|---|
| `val q = 5; if true: val q: i32 = 1; q.m()` (fn body) | i64 | **i32 (leak)** | i64 |
| same, inside an `it` body / closure | i64 | i64 | i64 |
| `val y: i32 = 1; for y in [10,20]: y.m()` | i64 | **i32 (leak)** | i64 x2; `y.m()` after the loop -> i32 (outer binding back in scope) |
| `val y: i32 = 1; if true: val y = 5` then `y.m()` | i64 | i64 | i32 (outer `y: i32` restored — pure-Simple static typing; the before-binary's i64 was the original bug) |
| `val y: i32 = 1; val y = 2; y.m()` (same frame) | i64 | i64 | i64 |
| `self.m()` inside `impl Trait for i32` body | i64 | i64 | i64 (gap, below) |

Spec: two new `it` cases (block-scoped `val q: i32` with `if` and `while`;
`for` var shadowing `val y: i32`) were RED on the first cut (13/15) and are
GREEN now (15/15). Class spec: interpreter example GREEN; JIT example is
Defect A (unchanged). Perf, 3M-iteration i64 arithmetic loop, interpreter:
1.58-1.61 s / 22-33 MB max RSS (before 1.58-1.63 s / 22-33 MB) — unchanged.

Additional gap recorded: `self` inside an `impl Trait for <narrow>` body is
bound by `function_exec.rs` without a width, so a trait method calling
another trait method on `self` resolves as i64 (`D self_in_i32_impl: 64`).
Fix is one `set_declared_int_width("self", w)` at that self-insert site when
the impl type is i8/i16/i32; left for a follow-up to keep this change scoped.
Separate record for the interpreter-vs-JIT `i32` overflow divergence
(`i32::MAX + 1`): `doc/08_tracking/bug/seed_i32_overflow_interp_vs_jit_divergence_2026-11-05.md`.

Regression sweep on `fce6486cb331` (same 30 specs, interpreter, one process at
a time): 29 OK / 1 ERROR — byte-identical diff to the 2026-11-04 after-sweep
(four ERROR->OK from other landed commits; the single OK->ERROR,
`aliased_param_writeback_spec` JIT-probe demotion, is `75bb3e73148`, not this
change).

## 2026-11-06 re-verified: interpreter half PASSES on a seed built from current source
primitive_receiver_trait_impl_dispatch_spec: simple-ref (stale, 2026-11-04 build) 8/15; seed built from release/1.0.0 (a89f4c436db) 15/15. No source change needed; JIT Defect A and native/pure-Simple Defect B remain as recorded above.

## 2026-11-06 — seed JIT `text` receiver half fixed (row stays open)

Seed JIT on `impl MarkerProbe for text` failed `Function 'str.probe' not
found`: MIR qualified a STRING receiver with the builtin name `str` while the
impl registered `text.probe`. `mir/lower/lowering_expr_method.rs` now prefers
`text.m`/`String.m`/`string.m` when `str.m` is not a declared function.
Regression: `src/compiler_rust/compiler/tests/primitive_text_trait_impl_jit.rs`.
i64 impl already dispatched under JIT. Still OPEN: native (s3) crash on the
b0_e probe, i32-collapses-to-i64 row.

## WA-P5 Update (2026-11-26)

- Root fix in Rust seed Cranelift codegen (`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`):
  - `compile_method_call_static` previously ran `prefer_builtin_first` (`try_compile_builtin_method_call`) for qualified `<text|str|String|string>.hash`, hitting `"hash" => "rt_hash_text"` before checking `ctx.func_ids`, `ctx.use_map`, or `ctx.import_map` (only numeric/bool `.hash` was exempted).
  - Added `is_qualified_text_hash` gate on `prefer_builtin_first` and `resolve_declared_text_hash_func_id` / `resolve_declared_text_hash_import` alias resolution for `"str.hash"` -> `text`/`String`/`string`, so declared user/trait `impl ... for text { fn hash() -> i64 }` runs first, while standalone `.hash()` with no declared impl still falls back cleanly to `rt_hash_text`.
- `src/lib/nogc_sync_mut/src/hash.spl`: its `@workaround` tag was retired upstream in PR `#11847`; left clean on `release/1.0.0`.
- Verification: `cargo test -p simple-compiler --lib -j 4 closures_structs::tests` (12/12 passed, including `qualified_text_hash_prefers_declared_trait_impl_over_rt_hash_text` and `qualified_text_hash_falls_back_to_rt_hash_text_when_no_impl_declared`), `builtin_hash_method_does_not_replace_local_rt_hash_text_body_id` (1/1 passed), and `--test primitive_text_trait_impl_jit` (1/1 passed).

## P1-1 Update (2026-11-27) — pure-Simple HIR + MIR scalar trait-impl dispatch parity

- **Status:** `fix-implemented-verification-pending`
- **waiting-for:** Linux/Stage-2 native LLVM rebuild and execution of `test/03_system/compiler/primitive_trait_identity_native_spec.spl` (Windows host ran `--mode=interpreter` only; no native-build or cargo on this lane).
- **Fixed in `src/compiler/20.hir/` & `src/compiler/50.mir/`:**
  1. `src/compiler/50.mir/_MirLowering/{native_trait_registration.spl, declaration_providers_v1.spl}`: replaced `val concrete_id = match ...: case _: continue` (which evaluated `nil` in interpreter rather than skipping non-nominal `impl Marker for i32`) with explicit sentinel skip `if not concrete_id.is_valid(): continue`.
  2. `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`: resolved `self.<method>()` calls inside trait default bodies (`Trait.inherited()` calling `self.mark()`) to `MethodResolution.TraitMethod(trait_sym, trait_method)` so injected scalar/nominal defaults keep trait provenance even when an unrelated trait (`Other`) implements the same method for `i32`.
  3. `src/compiler/20.hir/hir_lowering/{types.spl, context_helpers.spl, _Items/module_build.spl, _Items/module_import_registration.spl}` + `src/compiler/50.mir/_MirLowering/provider_metadata.spl`: tracked `registering_sibling_symbols` during `resolve_package_sibling_symbols`, tagged unimported directory-sibling traits with `Visibility.Package` (preserving `Visibility.Public` on explicit imports), and skipped cross-module `Visibility.Package` traits in `mir_visible_scalar_traits_v1` so unimported sibling `Other` does not leak into `main.spl` scalar dispatch.
  4. `src/compiler/50.mir/_MirLowering/provider_metadata.spl` + `src/compiler/50.mir/_MirLoweringExpr/{switch_operators_calls.spl, method_calls_literals.spl}`: populated trait-qualified scalar keys `"{trait_key}::{scalar_owner}::{method}"` and inherent `"scalar:inherent::{scalar_owner}::{method}"` across eager, demand, and materialized paths; exported `mir_trait_dispatch_identity` / `mir_scalar_trait_owner_key_v1`; added `scalar_trait_receiver_type_v1` for untyped scalar literal/cast/unary receivers (`1`, `1i32`, `"x"`, etc.) and unified `try_lower_scalar_trait_method_v1` across `TraitMethod` and `Unresolved` calls (plus concrete target substitution on nominal `TraitMethod` calls).
- **Verified (Windows `--mode=interpreter`):**
  - New regression `test/01_unit/compiler/mir/primitive_trait_identity_mir_spec.spl`: `2/2` pass (`provider.spl` + `main.spl` MIR lowering clean preserving `I32`/`I64`/`I16`, and `generic_rejected.spl` rejected with `"scalar trait method"`).
  - Re-verified after final compiler edit: `test/01_unit/compiler/hir/primitive_method_identity_spec.spl` (`3/3`), `test/02_integration/compiler/primitive_trait_identity_hir_spec.spl` (`1/1`), `test/01_unit/compiler/mir/scalar_trait_visibility_spec.spl` (`2/2`), `test/01_unit/compiler/hir/rti_primitive_trait_method_rows_spec.spl` (`3/3`), `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl` (`15/15`).


## MIR Default-Method `self` Receiver Fix & Verification (2026-12-07, session `goal-a2-a1-4`)
- **Reproduced on Stage-3 LLVM binary (`bin/simple`):** `test/fixtures/compiler/primitive_trait_identity/main.spl` compiled/linked cleanly (`--backend llvm --source src/lib --source test/fixtures/compiler/primitive_trait_identity`), exited `RC=8` (`"x".inherited() != 1002`). Disassembly of `...provider.text...Marker.inherited` showed `self.mark() + 1` lowered to `Control.mark(self) + 1` (`*(x0) + 5001`).
- **Root cause:** `trait_impl_lowering.spl:483` retypes `concrete_default.params[0].type_` (`Str` / `Control`), recording `Str` in `local_hir_types`, while `Var(self)` in the cloned `trait_hir.defaults` body retains `expr.has_type_ = true` and `expr.type_ = Named(Marker)` (`SymbolKind.Trait`). `enum_match_expr_type` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:3220`) returned `explicit_type` (`Named(Marker)`) early before checking `symbol_expr_type` / `find_local_hir_type`, causing `scalar_trait_receiver_type_v1` to return `Named(Marker)` instead of `Str` and `method_calls_literals.spl:5866` to dispatch `self.mark()` to `Control`.
- **Fix:** Updated `enum_match_expr_type` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:3220-3240` to treat `Named(explicit_sym, _)` with `SymbolKind.Trait` on `Var(_)`/`NamedVar(_, _)` as `weak_explicit` so `symbol_expr_type` reads `find_local_hir_type` first.
- **Verified (interpreter MIR & HIR/semantics specs):**
  - `test/01_unit/compiler/mir/primitive_trait_identity_mir_spec.spl`: `2 total, 2 passed, 0 failed`.
  - `test/01_unit/compiler/mir/primitive_trait_default_self_mir_spec.spl`: `2 total, 2 passed, 0 failed` (`text.Marker.inherited` dispatches to `text`, not `Control`; `i64.Tag.bumped` dispatches to `i64`, not `BoxVal`).
  - `test/01_unit/compiler/hir/primitive_method_identity_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/compiler/35.semantics/primitive_receiver_intrinsic_ufcs_precedence_spec.spl`: `6 total, 6 passed, 0 failed`.
- **Remaining check:** Rebuild Stage-3/Stage-4 `bin/simple` and run `native-build --backend llvm` on `test/fixtures/compiler/primitive_trait_identity/main.spl` (`--source src/lib --source test/fixtures/compiler/primitive_trait_identity`) expecting exit code `0`.

## 2026-12-13 rc-74 LLVM native verification receipt (blocked on post-c2c22c2fa55 Stage 3 rebuild)

- **Status:** `verification_pending` (blocked on Stage 3 compiler rebuilt after `c2c22c2fa55e5192280276fbb21c0777a5f7de2a`).
- **Compiler binary:** `/dev/shm/rc_p34_goal_20261213/rc74-readonly/unpack/simple-bootstrap-1.0.0-rc.74-linux-aarch64/bin/simple` (`da3618d33f3e1bd44482cfab9abe8398bf0c1505`, `rc-1.0.0-rc.74`).
- **Empirical `rc-74` run (`test/fixtures/compiler/primitive_trait_identity/main.spl`):**
  - Command: `simple native-build --backend llvm --runtime-bundle core-c-bootstrap --entry-closure --source src/compositions/kernel_llvm_cranelift --source src/compositions/cuda_disabled --source src/compositions/core_host_slim --source src/compositions/backends_host_only --source src/compiler --source src/app --source src/lib --source test/fixtures/compiler/primitive_trait_identity --entry test/fixtures/compiler/primitive_trait_identity/main.spl --output .../primitive_trait_identity_bin`
  - Build: `BUILD_EXIT=0` (wall `0:38.23`, max RSS `438900 kB`).
  - Run: `RUN_EXIT=8` (wall `0:00.00`, max RSS `1060 kB`), corresponding to line 16 (`if "x".inherited() != 1002: return 8`) after lines 8-15 (`i32`, `i64`, `text.mark()`, `i64.inherited()`, `Control.mark()`, `Narrow.mark()`, `Narrow.inherited()`) passed. (Running without `--source test/fixtures/compiler/primitive_trait_identity` fails HIR lowering with `missing module surface for provider`, `BUILD_EXIT=1`, max RSS `401484 kB`.)
- **Root-cause / commit timeline check (`da3618d33f3e1bd44482cfab9abe8398bf0c1505..origin/release/1.0.0`):**
  - `c2c22c2fa55` (2026-12-07, `fix(mir,bug-db): resolve batch A1-4 compiler bugs and close verified seeds`) is **NOT** an ancestor of `da3618d33f3` (`rc-74`).
  - The Dec 7 fix in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:3318-3338` (`enum_match_expr_type` treating `Var`/`NamedVar` with `SymbolKind.Trait` explicit type as `weak_explicit`) IS present at `HEAD` (`402dcc7b8e90`). No additional compiler defect was found at `HEAD` for this exit-8 failure; verifying the fix natively requires a Stage 3 binary built post-`c2c22c2fa55`.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/lib/wa_src_lane7_hash_workaround_spec.spl`: PASS (`1/1 ... ok`, `rc=0`, `133.84s`)
  - `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl`: FAIL (`rc=1`, `133.81s`, `6 ok`, `7 FAILED` on `f32`/`i32`/`i8`/`i16` impl dispatch + `Interpret error: unresolved method call: merge`)
  - `test/01_unit/compiler/hir/primitive_method_identity_spec.spl`: FAIL (`rc=1`, `206.99s`, `1 ok` + `Interpret error: dict key must be text`)
  - `test/01_unit/language/primitive_receiver_trait_impl_dispatch_class_spec.spl`: FAIL (`rc=1`, `135.74s`, `Interpret error: invalid operands for <=`)
  - `test/03_system/compiler/primitive_trait_identity_native_spec.spl` (with `SIMPLE_SELFHOSTED_BIN`): FAIL (`rc=1`, `194.01s`, `Interpret error: cannot cast function to an integer`)
  - 11 remaining specs (`primitive_receiver_intrinsic_ufcs_precedence_spec.spl`, `mut_primitive_param_by_reference_spec.spl`, `native_trait_default_slot_dispatch_spec.spl`, `trait_typed_receiver_dispatch_spec.spl`, `iso_move_pipeline_spec.spl`, `rti_primitive_trait_method_rows_spec.spl`, `option_trait_payload_receiver_spec.spl`, `primitive_trait_default_self_mir_spec.spl`, `primitive_trait_identity_mir_spec.spl`, `scalar_trait_visibility_spec.spl`, `primitive_trait_identity_hir_spec.spl`): TIMEOUT (>240s)
- **Disposition:** Kept `verification_pending`. Reproducer and native specs failed/timed out on Windows `rc.1`.

## 2026-12-19 Linux AArch64 Verification & Closure (`CLOSED`)

- **Status:** CLOSED
- **Compiler / Runtime:**
  - Rebuilt HEAD Rust bootstrap seed (`84a3d6579e0acfd7b412b7993f60fc8873661731`, `sha256:6311bf7685c5698809194e3b99a9974a7f277f01b314d0bc2bb60f9cf92c7bc9`).
  - `SEED_TIP` (`c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, `sha256:59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`).
  - `STAGE2_TIP` (`c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, `sha256:7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`; `src/compiler/{20.hir,35.semantics,50.mir}` has 0 diff between `c1f6d40415a5` and HEAD `84a3d6579e0`).
- **Measured results:**
  - Added missing `--source test/fixtures/compiler/primitive_trait_identity` flag to `test/03_system/compiler/primitive_trait_identity_native_spec.spl`.
  - `test/03_system/compiler/primitive_trait_identity_native_spec.spl` (`STAGE2_TIP` LLVM, `SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_NO_BOOTSTRAP_DELEGATE=1`): `2 total, 2 passed, 0 failed`.
  - `test/01_unit/language/primitive_receiver_trait_impl_dispatch_class_spec.spl` (`HEAD` seed, interpreter + Cranelift JIT): `3 total, 3 passed, 0 failed`.
  - `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl` (`SEED_TIP`): `15 total, 15 passed, 0 failed`.
  - HIR/MIR/visibility/workaround specs (`SEED_TIP`): `primitive_method_identity_spec.spl` (`3/3`), `primitive_trait_identity_mir_spec.spl` (`4/4`), `primitive_trait_default_self_mir_spec.spl` (`2/2`), `primitive_trait_identity_hir_spec.spl` (`1/1`), `scalar_trait_visibility_spec.spl` (`2/2`), `rti_primitive_trait_method_rows_spec.spl` (`3/3`), `wa_src_lane7_hash_workaround_spec.spl` (`1/1`).
  - Direct `STAGE2_TIP native-build --backend llvm` builds & runs of `test/fixtures/repro/compiler/primitive_trait_impl_dispatch_native_min.spl` (`NMIN_RC=0`), `primitive_trait_impl_dispatch_repro.spl` (`REPRO_RC=0`), and `test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl` (`PROBE_RC=0`) all passed.
