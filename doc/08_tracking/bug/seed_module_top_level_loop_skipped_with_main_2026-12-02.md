# Seed: a module-level `while` loop never runs when the program has `fn main` (2026-12-02)

Status: **Open.** Found while closing todo 611
(`seed_jit_class_instance_never_freed_2026-12-01.md`); not fixed there.

## Symptom

A top-level loop that fills module globals is silently skipped, and the
program reads the globals' initial values. Seed `bin/local/simple`, sha256
prefix `eca223acbab18f43`.

Imported module (`libmod.spl`):

```simple
var lsum = 0
var li = 0
while li < 4000000:
    lsum = lsum + li
    li = li + 1

pub fn get_sum() -> i64:
    lsum
```

Entry (`main.spl`): `use libmod.{get_sum}` and `fn main(): print "sum={get_sum()}"`.
Output: `sum=0` (JIT, 0.02 s: the loop never ran).

Same loop in the ENTRY module, next to `fn main(): print "sum={sum}"`: the
JIT refuses the module ("module has 1 top-level statement(s) that the JIT
entry path would silently skip (it calls `main` only)") and falls back to
the interpreter, which prints `sum=0` too (4.75 s, so the interpreter did
execute something, but `main` did not see the loop's result).

## Expected

Either the module-level statements run before `main` (in source order with
the global initializers), or the program is rejected with a diagnostic. A
silent `0` is a wrong result.

## Notes

- A `main`-less spec module run with `SIMPLE_JIT_SPEC_ENTRY=1` is not
  affected: `synthesize_spec_main` (`driver/src/exec_core.rs`) moves the
  statements into the synthesized `main`.
- The dynamic global initializer pass (`module_pass.rs`, synthesized
  `__module_init_*_dynamic`) only lowers global INITIALIZERS
  (`Assign { Global }`), never free-standing statements.
