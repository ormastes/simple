# Seed interpreter: a container replaced through a by-value struct parameter reaches the caller

- **Severity:** P2 (silent wrong value semantics; interpreter and JIT disagree)
- **Found:** 2026-12-15, while fixing
  `seed_plain_fn_receiver_container_replacement_reaches_caller_2026-12-15` (work/seed-fixes-wave2-20261215)
- **Component:** Rust seed interpreter, argument write-back of a value-type struct
  (`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`,
  `merge_shared_collection_fields`, `write_back_mutable_arguments` value-struct arm)
- **Status:** closed 2026-12-16 (fixed, rel100-lane-d)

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

## Fix (2026-12-16, rel100-lane-d)

`execute_function_body` opens a `ParamFrame` for each value-type struct
parameter (and a `me` method's value-struct `self`). `note_receiver_field_replacement`
(called by `exec_assignment` / `exec_augmented_assignment`) now also feeds
`note_param_replacement`, which keeps the handle a container / nested-struct
replacement overwrites. On close, kept handles are restored into by-value
parameters, so every write-back merge sees the pre-replacement handle (an
earlier in-place push still carries; nothing is pinned before the store).
Write-back roots (`me` receiver, `mut` params) are not undone: their
replacements are forwarded to the caller's write-back
(`write_back_mutable_arguments` Ident/Field arms, method-receiver stores in
`calls.rs` / `patterns.rs`) and recorded against the caller's own root, so a
plain fn -> `me` hop stops at the value copy.

Regression twins: `test/01_unit/compiler/backend/seed_by_value_param_container_replacement_spec.spl`
(interpreter, 4/19 -> 19/19) and
`test/01_unit/compiler/95.interp/interpreter/jit_by_value_param_container_replacement_spec.spl`
(JIT, 19/19 before and after).

Not covered (forward no `me`-hop replacement): index-projected receivers (`a[i].m()`), the Place-arm `mut`
write-back, `try_place_receiver_method_call`, module-global receivers, `interpreter_context` dispatch.
