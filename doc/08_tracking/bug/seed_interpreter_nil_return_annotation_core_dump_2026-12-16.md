# Seed interpreter dumps core on `-> Nil` functions (2026-12-16)

**Status:** OPEN

## Symptom

The Rust seed interpreter (`src/compiler_rust/target/bootstrap/simple run`,
built from release/1.0.0 `86601c8a8e1`, aarch64) dumps core when it calls a
function declared `-> Nil` in several ordinary shapes. The same bodies run
correctly when declared `-> ()` or left without a return annotation.

```
var flag = 0
fn b(x: i64) -> Nil:
    flag = x
fn main():
    b(3)
    print "ok {flag}"
```

| body shape (`-> Nil`)                   | result     | `-> ()` |
|-----------------------------------------|------------|---------|
| global assignment as last statement     | core dump  | ok      |
| local assignment as last statement      | core dump  | ok      |
| `while` loop as last statement          | core dump  | ok      |
| `if ...: return` then `print`           | core dump  | ok      |
| single `print` statement                | ok         | ok      |

`SIMPLE_BOOTSTRAP=1` makes no difference.

## Impact

Only the Rust seed's `run` (interpreter) path is affected. Its native compile
path accepts the 121 existing `-> Nil` signatures, and the rc.74 `simple-runtime`
has no user-facing `run` command: it runs build workers through a compiled-in
internal route. CI phase-ladder builds are therefore not affected. Local probes
and specs that the seed interprets do crash, so code those paths execute uses
`-> ()` (the same type) until this is fixed. The TLDR-surface annotations in
`work/tldr-untyped-fn-nil-20261216` use `-> ()` for that reason.

## Repro

Run the snippet above with `src/compiler_rust/target/bootstrap/simple run <file>`.
