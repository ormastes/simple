# Plain `fn` struct methods that mutate `self` behave differently in each lane

- **Severity:** P2
- **Found:** 2026-12-14, lane sub4-s2-me-topup (Fable ruling on fn-method self stores)
- **Component:** seed interpreter (`run`), self-hosted frontend diagnostics, native codegen
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)

## Contract (Fable ruling 2026-12-14; docs `syntax_quick_reference.md:1837`)

A plain `fn` struct method receives a *copy* of the receiver.
- A mutator call on a self field (`self.xs.push(x)`, `.clear()`) updates the frame-local
  copy and is never published to the caller. The self-hosted backend interpreter now does
  this (`write_back` marks a receiver write-back).
- A direct assign (`self.f = v`, `self.f[i] = v`) is an error. Seed strict lowering
  rejects it with E1052. The self-hosted backend interpreter refuses it at run time.

## Divergences (open)

Probe:

```simple
struct P:
    x: i64
    xs: [i64]
impl P:
    fn scratch() -> i64:
        self.xs.clear()
        self.xs.push(1)
        self.xs.push(2)
        self.xs.len()
    fn set(v: i64):
        self.x = v
fn main():
    var p = P(x: 1, xs: [7])
    val n = p.scratch()
    p.set(5)
    print("RESULT n={n} caller_len={p.xs.len()} x={p.x}")
```

1. **Seed `run`:** prints `RESULT n=2 caller_len=2 x=1`. The push **leaks to the caller**
   (expected `caller_len=1`), and the direct assign `self.x = 5` is **silently dropped**,
   with no E1052 at run time.
2. **Self-hosted frontend:** has no E1052 equivalent. A direct `self.f = v` in a plain `fn`
   is reported only when the backend interpreter executes it, and never on native lanes.
3. **Native codegen:** unverified for both shapes.

## Closing gate

All lanes agree on the contract above: seed `run` prints `caller_len=1` and rejects the
direct assign; the self-hosted frontend emits a compile-time E1052 equivalent; a native
probe is recorded.
