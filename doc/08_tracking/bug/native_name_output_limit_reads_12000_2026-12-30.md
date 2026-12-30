# Native: every name `OUTPUT_LIMIT` reads 12000

Status: closed (verified on fresh Stage-2 `S2_V3` `be92862981`, `linux-x86_64`). Severity P1: a wrong value without a message.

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

## Stage-2 Verification (Wave 6A-7, 2026-12-30, `linux-x86_64`)

Compiled and ran the exact `OUTPUT_LIMIT` reproducer natively on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`): `BUILD_RC=0`, `RUN_RC=0`, stdout `16777216 3 5`. Specs `value_name_never_decides_constant_spec.spl` (7/7) and `cross_import_const_no_hir_linkage_prevention_spec.spl` (2/2) PASS on `SEED`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
