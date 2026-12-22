# Stage 2 backend interpreter: a push onto a mut parameter grows an alias of the caller's argument

**Filed:** 2026-12-13 (lane sub4-s2-alias, Fable review ruling)
**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)
**Area:** self-hosted backend interpreter, `src/compiler/70.backend/backend/interpreter_control.spl`

Pre-existing (the in-place growth predates ownership tracking; kept by
`Environment.push_inplace` so `fn add(mut xs: [T], v): xs.push(v)` in a loop
copies nothing). An alias the caller took before the call grows with it.

```
fn add(mut xs: [i64], v: i64):
    xs.push(v)

fn main() -> i64:
    var a = [1, 2]
    val alias = a
    add(a, 5)
    print "hole1: alias={alias} a={a}"
    0
```

```
seed bin/local/simple:      hole1: alias=[1, 2] a=[1, 2, 5]
Stage 2 0ae99ff3:           hole1: alias=[1, 2, 5] a=[1, 2, 5]
```

Expected (arrays are values): `alias=[1, 2] a=[1, 2, 5]`. A fix must keep the
mut-parameter push loop copy-free (probe `e1_perf.spl`: n=30000 at
8.0 s / 1.83 GB), e.g. by passing the caller binding's ownership to the
parameter when the argument is a plain owned variable.

Probe: `~/.claude/handover/sub4-20261213/mut_holes_probe.spl`.

## 2026-12-22 verification (linux_x86_64)

Closed. interpreter_push_value_semantics_spec.spl 13/13 PASS run directly by Stage 2; interpreter_mut_param_push_transfer_direct_spec.spl 9/9 PASS run directly by Stage 2. Live probe on Stage 2: alias=[1, 2] a=[1, 2, 5].

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
