# Seed: a `me` method writes a non-receiver struct argument back to the caller

- **Severity:** P2 (silent wrong value semantics)
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed interpreter method-call write-back (`src/compiler_rust/compiler/src/interpreter_method/`)
- **Status:** CLOSED (fixed; verified on deployed canonical seed `380c1296513` — `seed_me_writeback_followups_spec` 39/39, `jit_me_writeback_followups_spec` 39/39)

## Reproduction (under `use std.spec`)

```simple
struct PBox:
    n: i64

impl PBox:
    me absorb(other: PBox) -> i64:
        other.n = 99
        self.n = self.n + 1
        self.n

var a = PBox(n: 0)
var c = PBox(n: 0)
a.absorb(c)      # c.n is 99, expected 0 (`other` is a by-value, non-mut parameter)
```

The same happens for a trait-impl `me` method. Only the receiver may be written back.

The plain-`fn` receiver hop is tracked separately in
`seed_plain_fn_receiver_hop_propagates_to_caller_2026-12-15`.

## Root cause

The `me`-method executors `exec_function_with_self_return` and
`exec_function_with_self_return_values`
(`src/compiler_rust/compiler/src/interpreter_method/special/execution.rs:303` and `:524` before
the fix) wrote every identifier-passed container argument back to the caller with
`outer_env.insert`, value-type structs included, whatever the parameter's mutability.
`write_back_mutable_arguments` (the free-function path) already kept value semantics there.

## Fix (work/seed-me-followups-20261215)

Both loops call `write_back_method_identifier_arg` (`interpreter_call/core/function_exec.rs`), the
method-call twin of the identifier arm: a `mut` parameter or a non-value-type container is written
back whole; a by-value value-type struct only has its shared container handles merged back
(`merge_shared_collection_fields`), so `other.items.push(9)` still reaches the caller (as on the
JIT) while `other.n = 99` does not.

Specs (same cases, engine differential): `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl` (interpreter) and `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl` (`@jit_spec_entry`, cranelift JIT).
Red on the base seed: `c.n == 99` (impl) / `98` (trait impl). Green: `c.n == 0` on both engines;
`mut other` still writes back (42), `other.items.push` still carries (len 1).
