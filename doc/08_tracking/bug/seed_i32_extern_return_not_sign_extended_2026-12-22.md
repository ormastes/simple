# Compiled lanes: a negative `i32` returned by a libc extern reads as positive

**Status:** OPEN (P1)

Found 2026-12-22. P1 (silent wrong branch), open, Rust seed compiler.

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
Same on the seeds built from `e5b03157716`, so it predates this lane's work.
Effect: an error check on an `i32` extern may never fire.

Lead, not confirmed: `codegen/instr/calls.rs` zero-extends a narrow extern
result when the destination register has no known signedness.
