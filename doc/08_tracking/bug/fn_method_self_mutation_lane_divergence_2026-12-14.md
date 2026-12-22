# Plain `fn` struct methods that mutate `self` behave differently in each lane

- **Severity:** P2
- **Found:** 2026-12-14, lane sub4-s2-me-topup (Fable ruling on fn-method self stores)
- **Component:** seed interpreter (`run`), self-hosted frontend diagnostics, native codegen
Status: OPEN (P2) — 2026-12-22 carbon-l2-fn-self-e1052: self-hosted frontend compile-time E1052 implemented; seed `run` and native Stage 2 rebuild divergences remain open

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

1. **Seed `run` (OPEN):** prints `RESULT n=2 caller_len=2 x=1`. The push **leaks to the caller**
   (expected `caller_len=1`), and the direct assign `self.x = 5` is **silently dropped**,
   with no E1052 at run time (`memory_check.rs:327` lenient exemption still active pending
   legacy std migration todo 1452).
2. **Self-hosted frontend (RESOLVED 2026-12-22):** `SafetyChecker`
   (`src/compiler/35.semantics/safety_checker.spl` `safetychecker_flag_self_assign`) now
   emits compile-time `E1052` for direct stores rooted at `self` (`self.f = v`,
   `self.f[i] = v`, nested field/index chains, compound assignments) inside plain `fn`
   `struct` methods (both inline and `impl` blocks), while allowing `me` methods, `class`
   reference receivers, local `var` copies, and mutator calls, and respecting lenient
   mode (`SafetyChecker.with_lenient_mode()` / driver `SafetyPassSeverity` Advisory & Warn)
   so unmigrated corpus tests stay green. Covered by
   `test/01_unit/compiler/semantics/fn_method_self_mutation_e1052_spec.spl` (5/5).
   Merged in PR `#19456` (`9d843521c9f`, head `defb9f052c6`, Neon `APPROVE_FOR_LAND`).
3. **Native codegen (OPEN):** Stage 1/2 native probe recorded 2026-12-16 matches seed
   `run` (`RESULT n=2 caller_len=2 x=1`); native Stage 2 rebuild carrying the new
   self-hosted `E1052` check and owner semantic ruling on container push copy vs
   shared-handle behavior remain open.

## Closing gate

All lanes agree on the contract above: seed `run` prints `caller_len=1` and rejects the
direct assign; the self-hosted frontend emits a compile-time E1052 equivalent; a native
probe is recorded.
