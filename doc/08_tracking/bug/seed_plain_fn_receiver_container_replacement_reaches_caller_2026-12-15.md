# Seed interpreter: a plain `fn` method's container REPLACEMENT reaches the caller

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, Fable GO review of PR #17529 (`work/seed-me-followups-20261215`)
- **Component:** Rust seed interpreter, plain-method receiver publish
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  `receiver_scalars` :1763, `restore_receiver_scalars` :1797)
- **Status:** open (filed only)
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

## Direction (not done here)

Restore a container field the body REPLACED without pinning containers the body only mutates in
place. The body scan (`plain_method_self_container_fields`) already sees every `self.f = ...`
assignment, so only those fields need their entry handle kept and put back. Keep the
builder / helper+push perf probes of PR #17529 linear.
