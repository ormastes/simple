# Stage 2 interpreter: equal `Result` values never compare equal

- **Severity:** P2 (every Result-valued assertion is red on Stage 2)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/70.backend/backend/interpreter_compare.spl`
- **Status:** open

## Reproduction

```simple
use std.spec.{describe, it, expect}

fn mk(n: i64) -> Result<i64, text>:
    Ok(n)

describe "r":
    it "Result Ok equals Ok":
        expect(mk(7)).to_equal(Ok(7))          # Expected <result>, got <result>
    it "Result == Result":
        expect(mk(7) == Ok(7)).to_equal(true)  # Expected true, got false
```

Both fail on `stage2_relctl_3c5bfd1` (release, sha256 `1a85c221…`) and on
`stage2_freeme_1b42f6d` (sha256 `d68143be…`).

## Impact

`test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_hir_spec.spl`
fails on Stage 2 only at `expect(finished).to_equal(Ok(Value.Int(7)))`. With that
line replaced by a `match`, the same binary prints `Ok Int 7`, the owner lookup is
`Counter {n: 7}`, the plain-`fn` case returns the expected error, and the spec passes.

The Option counterpart was fixed in `interpreter_compare.spl` by `b2e211abe4e`.
