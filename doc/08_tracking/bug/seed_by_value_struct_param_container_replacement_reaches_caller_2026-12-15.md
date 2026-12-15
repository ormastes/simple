# Seed interpreter: a container replaced through a by-value struct parameter reaches the caller

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, while fixing
  `seed_plain_fn_receiver_container_replacement_reaches_caller_2026-12-15` (work/seed-fixes-wave2-20261215)
- **Component:** Rust seed interpreter, argument write-back of a value-type struct
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  `merge_shared_collection_fields`, `write_back_mutable_arguments` value-struct arm)
- **Status:** open (filed only)

## Reproduction (seed interpreter vs seed JIT; JIT is the target)

```simple
struct Outer:
    items: [i64]
    n: i64

fn clear_free(o: Outer):
    o.items = []                 # by-value struct parameter

me reset_items(o: Outer):
    o.items = [0, 0, 0, 0]

impl Outer:
    fn via_free_me():
        reset_items(self)        # plain fn method, replacement inside a me callee

var a = Outer(items: [1, 2], n: 0)
clear_free(a)                    # a.items.len(): interpreter 0, JIT 2
a.clear_free()                   # UFCS form:    interpreter 0, JIT 2
var c = Outer(items: [1, 2], n: 0)
c.via_free_me()                  # c.items.len(): interpreter 4, JIT 2
```

Same class: `self.inner.reset()` from a plain method where `me reset()` does `self.xs = []`
(interpreter 0, JIT 2).

## Cause

A by-value struct argument keeps its container fields as shared handles:
`merge_shared_collection_fields` writes back every container field whose handle differs from the
caller's. It cannot tell a container the callee REPLACED from one it pushed into (a push under an
alias copies on write and also yields a new handle). For the plain-method hop, the `me` callee
writes the replaced container back into the method's local `self`, which the method then publishes;
the fix for the direct case only sees assignments executed in the method's own frame.

## Direction

Record, in the callee frame, the paths a by-value struct parameter's assignments replace (the
mechanism `note_receiver_field_replacement` uses for `self`), and skip those paths in the merge.
Keep the push-carries-back cost O(1) and the builder / helper+push probes linear.
