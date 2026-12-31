# Duplicate-typed-args lint takes a method call for a free function

```simple
struct Printer:
    n: i64

impl Printer:
    fn emit(label: text, flag: bool):
        pass

fn emit(x: i64, y: i64):
    pass

fn main():
    val p = Printer(n: 1)
    p.emit("a", true)
```

`simple lint` reports `unnamed_duplicate_typed_args` for the `p.emit` line. The
method's two parameters have different types.

## Resolution (Wave 5F-50, 2026-12-30, `closed`)

- Updated `check_expr_calls` in `src/compiler/35.semantics/lint/duplicate_typed_args.spl` so `EXPR_METHOD_CALL` does not look up `method_name` in the free-function registry `_fn_param_names`, while continuing to recurse into receiver and argument expressions.
- Updated `_collect_indexed_call_replacements` in `src/lib/nogc_sync_mut/tooling/easy_fix/rules.spl` to namespace method declarations/calls (including `enum` methods) separately from free-function declarations/calls using receiver-dot detection, full same-scope declaration counts, and nested-call inspection inside non-target calls.
- Verified on `linux-x86_64` via Rust seed (sha256 `ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320`):
  - Live `simple lint` on the exact reproducer: `Lint passed: all files clean`
  - `test/01_unit/compiler/semantics/lint/duplicate_typed_args_method_call_spec.spl`: 5/5 PASS
  - `test/03_system/feature/app/easy_fix_rules_spec.spl`: 100/100 PASS
  - `test/01_unit/lib/nogc_sync_mut/tooling/easy_fix/duplicate_typed_arg_signature_nil_miss_spec.spl`: 2/2 PASS
