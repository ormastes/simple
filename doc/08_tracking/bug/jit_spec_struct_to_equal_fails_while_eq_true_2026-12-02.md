# Seed JIT spec entry: `expect(struct).to_equal(struct)` fails while `==` is true

- Date: 2026-12-02
- Seed: `bin/local/simple` sha256 `eca223acbab18f43`, with `SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit ... run`
- Status: fixed for typed struct matchers on 2026-12-13 (found while measuring `jit_named_method_args_bound_by_position_2026-12-02.md`)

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

## Root-cause evidence 2026-12-11 (release/1.0.0 @ ba39f22f819, Linux x86-64, seed built from this commit)

Still reproduces on current HEAD. Minimal divergence (no spec lib needed):

```simple
struct P:
    x: i64
    y: i64

fn mk() -> P:
    P(x: 1, y: 2)

pub fn main():
    val a = mk()
    val b = mk()
    val va: any = a
    val vb: any = b
    print "anyeq={va == vb}"
```

- interpreter: `anyeq=true`
- cranelift-jit (`SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit ... run`): `anyeq=false`

Mechanism (source-confirmed):
1. JIT lowers struct construction to `rt_struct_alloc_typed` (codegen/instr/closures_structs.rs:1065,1197), which returns a RAW untagged `*mut u8` (src/runtime/struct_alloc_registry_impl.h: "Struct field accesses are emitted as direct native loads/stores"; allocations live in a side registry, not the tagged heap).
2. Erasing a struct value to `any` is a no-op (`wrap_value`, codegen/instr/methods.rs:75 — the fall-through arm returns `val` unchanged), so the `any` slot holds an untagged pointer.
3. Untyped `==` on JIT routes to `rt_native_eq` (codegen/instr/core.rs:600), which only defers to `value_eq` when a tag-heap bit is present; an untagged struct pointer falls to the `0` arm. Interpreter erasure boxes the struct as a registered heap Object, so its dynamic eq succeeds — hence the lane divergence.
4. String interpolation of an `any` holding an untagged struct pointer likewise renders garbage (the blank/address operands in the failure message).

Fix shape (compiler/JIT lane, NOT landed here): when a struct-typed vreg is erased to `any` on the JIT/native lane, box it as a registered heap Object (or teach rt_native_eq/value rendering about the struct registry). Both touch the JIT value ABI (`rt_struct_type_id`/`rt_struct_check_type` depend on the raw encoding) and need the full JIT regression suite; out of scope for a testing-lane change, so this record stays open with the analysis above as the fix blueprint.

## 2026-12-13 matcher repair

The current Cranelift constructor tags the allocated pointer. The erased handle
still lacks the field layout required by the runtime equality matcher. MIR now
uses the same field comparison as the equality operator for supported typed
value structs and passes the predicate to the existing BDD truth assertion.
Each operand is evaluated once. Classes and unsupported layouts keep the
existing matcher path.

The direct Cranelift regression recorded two failed examples before the fix.
Afterwards both equal examples passed. Changing the second field produced
exactly one failure. Both interpreter SSpec examples also passed.

TODO 1226 tracks the distinct explicit conversion to any shown above. That
comparison still returned false in a direct Cranelift probe. The full
loop_resource_account_v1 suite has not been run on the self-hosted CLI.
