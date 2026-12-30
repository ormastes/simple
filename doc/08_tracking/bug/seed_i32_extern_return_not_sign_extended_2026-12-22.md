# Compiled lanes: a negative `i32` returned by a libc extern reads as positive

Status: closed

Found 2026-12-22. P1 (silent wrong branch), fixed in 275b06ea2b7, waiting for a
landed-seed run.

```simple
extern fn close(fd: i32) -> i32
fn wrap(fd: i32) -> i32:
    unsafe:
        close(fd)
fn main():
    unsafe:
        print "{close(-1 as i32) < 0}"     # interpreter true, compiled false
        val r = close(-1 as i32)
        print "{r < 0}"                    # LLVM native false, others true
    print "{wrap(-1 as i32) < 0}"          # interpreter true, compiled false
```

| use of the result | interpreter | strict JIT | Cranelift native | LLVM native |
|---|---|---|---|---|
| directly: `close(..) < 0`, `"{close(..)}"` | ok | wrong | wrong | wrong |
| through a `val` | ok | ok | ok | wrong |
| returned by a Simple `-> i32` wrapper | ok | wrong | wrong | wrong |

The wrong value is 4294967295. A Simple function returning `i32` is right.
The table is the state before the fix, the same on the seeds built from `e5b03157716`, so it predates this lane's work.
Effect: an error check on an `i32` extern may never fire.

The MIR call now narrows the result to the declared width. On LLVM this also
needs `seed_llvm_int_narrowing_cast_is_noop_2026-12-22.md`. All four lanes agree.

Spec: `test/01_unit/compiler/jit/seed_i32_extern_return_sign_spec.spl`, 0/2
before, 2/2 after.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 14, `source_sha=14a0779ff03637ff2035c2c3212c0b8dfc312107`, `--features llvm` seed SHA-256 `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d`, fix commit `275b06ea2b7`):

- Four-lane probe (`interpreter`, strict `jit`, `cranelift` native, `llvm` native): all print `direct=-1 true local=-1 true wide=-1 wrap=-1 true` (`rc=0`).
- `test/01_unit/compiler/jit/seed_i32_extern_return_sign_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit/seed_i32_extern_return_sign_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane14_2026-12-22.md`.
