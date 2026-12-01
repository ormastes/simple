# Seed JIT spec entry: `expect(struct).to_equal(struct)` fails while `==` is true

- Date: 2026-12-02
- Seed: `bin/local/simple` sha256 `eca223acbab18f43`, with `SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit ... run`
- Status: open (found while measuring `jit_named_method_args_bound_by_position_2026-12-02.md`)

## Repro

```
use std.spec

struct P:
    x: i64
    y: i64

fn mk() -> P:
    P(x: 1, y: 2)

describe "struct to_equal":
    it "compares by value":
        val a = mk()
        val b = mk()
        print "eq={a == b}"
        expect(a).to_equal(b)
```

Results:

| engine | `a == b` | `to_equal` |
|---|---|---|
| cranelift-jit, `demoted=no` | `eq=true` | fails: `Expected  to equal 5` |
| interpreter | `eq=true` | passes |

In larger specs the failure message prints two heap addresses instead, for
example `Expected 259214496772561 to equal 259214496772465`.

The value equality the matcher sees is therefore not the `==` the program sees.
This differs from `struct_eq_is_pointer_identity_on_native_2026-09-25.md`, where
`==` itself is the defect.

## Impact

`test/01_unit/compiler/mir/loop_resource_account_v1_spec.spl` has 4 of 7 examples
failing on the JIT (`expect(account.snapshot()).to_equal(observed)`), while the
interpreter passes 7 of 7.
