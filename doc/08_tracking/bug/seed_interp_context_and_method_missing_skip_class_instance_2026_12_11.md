# Seed interpreter: `context` blocks and `method_missing` skip `Value::ClassInstance`

- **Date:** 2026-12-11
- **Status:** fix implemented (Rust seed interpreter)
- **Shard:** `doc/08_tracking/bug/db/seed_interp_context_and_method_missing_skip_class_instance_2026_12_11.sdn`
- **Repro spec:** `test/01_unit/lib/std/core/dsl_spec.spl`

## Repro

```simple
class CounterContext:
    count: i64

    me add(n: i64):
        self.count = self.count + n

var ctx = CounterContext(count: 0)
context ctx:
    add(2)
    add(3)
# seed: cannot convert object value to expression

class EchoProxy:
    tag: text

    fn method_missing(name: text, args: [text]) -> text:
        "handled:{name}:{args.len()}"

val proxy = EchoProxy(tag: "p")
proxy.lookup_user()
# seed: method `lookup_user` not found on type `object`
```

## Root cause

1. Reference-identity `class` instances are `Value::ClassInstance` (shared cell
   behind an `RwLock`), whereas value-type `struct`s are `Value::Object`.
   `dispatch_context_method` (`src/compiler_rust/compiler/src/interpreter_context.rs`)
   matched only `Value::Object` and sent `ClassInstance` to `value_to_expr`,
   which rejects aggregates (`cannot convert object value to expression`).
2. `evaluate_method_call`'s `Value::ClassInstance` arm
   (`src/compiler_rust/compiler/src/interpreter_method/mod.rs`) dispatched real
   methods and callable fields but never called `try_method_missing`, falling
   through to the unknown-method error (`type_name()` renders `ClassInstance`
   as `"object"`). `evaluate_method_call_with_self_update` already delegates
   `ClassInstance` to `evaluate_method_call` with no self write-back.
3. `build_method_missing_args` unconditionally appended a third `Nil` (`block`)
   argument, so a two-parameter hook `method_missing(name, args)` failed with
   E1020 (`expects 2 argument(s), but 3 were provided`) on both `Object` and
   `ClassInstance`.
4. The hook's `name` argument is built as `Expr::Symbol`; bound to a `text`
   parameter it stayed `Value::Symbol`, whose `to_display_string()` renders a
   leading `:` (`:lookup_user`), producing `"handled::lookup_user:0"`.

## Fix

- `dispatch_context_method` handles `Value::ClassInstance` by binding `self`
  through the single-key `{"self": instance}` table (the convention
  `exec_function_inner` and `resolve_class_for_receiver` already honour), then
  tries `find_and_exec_method`, callable-field dispatch (`call_callable_field`),
  and `try_method_missing`. The `Value::Object` write-back path is unchanged.
- `evaluate_method_call`'s `Value::ClassInstance` arm calls
  `try_method_missing` after real methods and callable fields.
- `try_method_missing` (`interpreter_helpers/method_dispatch.rs`) truncates the
  synthetic trailing `Nil` block argument when the resolved hook has fewer than
  three non-`self` parameters and is not variadic; three/four-parameter hooks
  (`method_missing(self, name, args, block)`) still receive `block = nil`.
- `coerce_to_declared_type` (`interpreter/node_exec.rs`) coerces `Value::Symbol`
  into `Value::Str` for a `text`-declared slot (matching `.to_text()`), leaving
  untyped symbol parameters unchanged.

## Tests

- `src/compiler_rust/compiler/tests/context_blocks_test.rs`: 9 passed, 0 failed
  (4 pre-existing class context tests + 5 new tests covering `ClassInstance`
  `me` mutation and `self` field reads, two- and four-parameter
  `method_missing`, `method_missing` inside `context`, and value-`struct`
  context write-back).
- SSpec (`--mode=interpreter`, rebuilt seed):
  `test/01_unit/lib/std/core/dsl_spec.spl` 8/8 passed,
  `test/01_unit/compiler/interpreter/call_arg_semantics_spec.spl` 7/7 passed,
  `test/feature/usage/classes_spec.spl` 23/23 passed.
