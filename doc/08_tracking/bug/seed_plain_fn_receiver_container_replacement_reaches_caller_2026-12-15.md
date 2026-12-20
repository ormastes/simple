# Seed interpreter: a plain `fn` method's container REPLACEMENT reaches the caller

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, Fable GO review of PR #17529 (`work/seed-me-followups-20261215`)
- **Component:** Rust seed interpreter, plain-method receiver publish
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  `receiver_scalars` :1763, `restore_receiver_scalars` :1797)
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `seed_me_writeback_followups_spec` 39/39, `jit_me_writeback_followups_spec` 39/39; residual limits tracked separately)
- **Related:** `seed_plain_fn_receiver_hop_propagates_to_caller_2026-12-15` (in-place writes, fixed)

## Reproduction (seed interpreter vs seed JIT)

```simple
struct Inner:
    n: i64
    xs: [i64]

struct Outer:
    items: [i64]
    inner: Inner

impl Outer:
    fn clear():
        self.items = []                          # plain fn: self is a value copy
    fn swap():
        self.inner = Inner(n: 50, xs: [5, 5, 5])

var o = Outer(items: [1], inner: Inner(n: 1, xs: [1]))
o.clear()      # o.items.len(): interpreter 0, JIT 1 (same on the pre-#17529 seed)
o.swap()       # o.inner: interpreter n=1 xs.len=3 (mixed), JIT n=1 xs.len=1, pre-#17529 seed 50/3
```

## Cause

The plain-method snapshot keeps only NON-container fields (`receiver_scalars` skips
Array/Dict/ByteArray) so that an in-place `self.items.push(v)` is never copied, and
`restore_receiver_scalars` writes those scalars back into the callee's final `self`. A
container that the body REPLACED (a new handle, not an in-place mutation) therefore stays,
and a replaced nested struct keeps its new containers under the restored scalars. The JIT
copies the receiver on entry (shallow: array handles shared), so a push is visible but a
field store of a new container is not.

## Direction (as filed)

Restore a container field the body REPLACED without pinning containers the body only mutates in
place. The body scan (`plain_method_self_container_fields`) already sees every `self.f = ...`
assignment, so only those fields need their entry handle kept and put back. Keep the
builder / helper+push perf probes of PR #17529 linear.

## Fix (work/seed-fixes-wave2-20261215)

`plain_method_value_receiver` (`interpreter_call/core/function_exec.rs`) now opens a per-call
replacement frame keyed by the call's `local_env` address, holding the entry scalars.
`exec_assignment` calls `note_receiver_field_replacement` after evaluating the right-hand side and
before the store (`self = ..`, `self.f = ..`, `self.a.b = ..`); `exec_augmented_assignment` calls it
before an in-place `+=`. When the target was a scalar at entry it returns without an env lookup;
otherwise it keeps the container / nested struct about to be overwritten (an `Arc` handle, O(1)),
unless the store writes that same handle back (`self.items = self.items.push(v)`). A nested frame of
any other function never matches the key. `publish_method_receiver` puts the kept handles back
(latest first, so a replaced parent wins) and then restores the entry scalars.

Nothing is held before the store, so an in-place push made earlier in the body is never copied and
still carries, which is the JIT's shared-handle result (`push_then_replace`: JIT 3, fixed 3, base 1).

Probes (interpreter vs JIT, JIT is the target; base interpreter in brackets):
`clear` 1 [0], `swap` n=1 xs=1 [1/3], `deep` 1 [2], `push_then_replace` 3 [1], conditional /
loop / `match`-arm / `if val` replacement 2 [0/1], `self = ..` 2 [0], `self.inner.n = 5` then
`self.inner = ..` n=1 xs=2 [1/1], `self.items = self.items.push(v)` 3 [3], `self.items += [v]` 2 [3].

Specs: `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (interpreter) 30/39 on
the base seed, 39/39 fixed; twin `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl`
(cranelift JIT) 39/39 on both.

Perf (user+sys s, interpreter, pinned core, 4 alternating runs, base vs fix): builder 100k
0.34/0.34, 200k 0.69/0.68; helper+push 100k 0.49/0.50, 200k 0.97/0.97; conditional reset+push
100k 0.28/0.28, 200k 0.56/0.56; 1.5M plain-method scalar self writes 5.12/5.13; 600k `me` + class
method calls 3.49/3.46. Linear, RSS equal or lower.

## Limits (filed separately)

`seed_by_value_struct_param_container_replacement_reaches_caller_2026-12-15`: a replacement made
inside a `me`/`mut` callee reached from the plain method (`reset_items(self)`: interpreter 4, JIT 2;
`self.inner.reset()`: 0 vs 2), and a plain free `fn` whose by-value struct parameter is the
receiver (`clear_free(a)` and `a.clear_free()`: 0 vs 2). Those go through the argument write-back
lane (`merge_shared_collection_fields`), not the method receiver publish.
