# Native: every name `OUTPUT_LIMIT` reads 12000

Status: repaired in source, waiting for a self-hosted build. Severity P1: a wrong value without a message.

```simple
val OUTPUT_LIMIT = 16777216

fn param(OUTPUT_LIMIT: i64) -> i64: OUTPUT_LIMIT

fn local() -> i64:
    val OUTPUT_LIMIT = 5
    OUTPUT_LIMIT

fn main():
    print "{OUTPUT_LIMIT} {param(3)} {local()}"
```

Expected `16777216 3 5`. Built with rc.87 (`compile --format=native`,
linux-aarch64) all of them print 12000; a `var` that is counted up does too.
The Rust seed prints the right values with `run`.

## Cause

Not a mix-up between modules. `lower_expr_impl` in
`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` compares the name of a
`NamedVar` with the text `OUTPUT_LIMIT` and emits the constant 12000, in two
places, before it looks for a local, a parameter or a module value. It was made
for the value of that name in `src/app/cli/check_entry.spl` and four other
files there, when reads of module values were not lowered yet. They are now
(`try_lower_global_read`), so nothing needs the special case.

Two modules of one program with the same private names (`val` and `const`;
integer, text, float) each read their own value in rc.87.

## Where it was found

ormastes/simple-engineering#17: its limit of 16 MiB for the answer of a helper
program became 12000 bytes, so a drawing of ten parts was refused as unreadable.
The machine code of its x86-64 CI package holds 0x2EE0 at the call.

## Until a repaired compiler is released

Give the value another name.

Spec: `test/01_unit/compiler/50.mir/value_name_never_decides_constant_spec.spl`.
