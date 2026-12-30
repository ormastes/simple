# Stage 2 interpreter: equal `Result` values never compare equal

- **Severity:** P2 (every Result-valued assertion is red on Stage 2)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/70.backend/backend/interpreter_compare.spl`
- **Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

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

## Fix (2026-12-16)

`values_equal` in `interpreter_compare.spl` had no `Value.Result` arm, so every
Result fell to `case _: false`. It now compares `Ok` payloads, then `Err`
payloads, and `Ok` never equals `Err`. `Value.Unit` and `Value.Char` arms were
missing too (`Ok(()) == Ok(())` was false); they were added. All new arms sit
after the existing ones, so no existing comparison takes a different path.

| Run | Binary | Spec | Result |
|---|---|---|---|
| red | seed `54d7f96f`, fix reverse-applied | `test/01_unit/compiler/backend/interpreter_result_equality_spec.spl` | 1 passed, 4 failed |
| green | seed `54d7f96f`, fix applied | same | 5 passed |
| red | `stage2_6ff098a` (sha `e0db2cc5…`) | `test/01_unit/compiler/backend/interpreter_result_equality_direct_spec.spl` | 1 passed, 2 failed |
| reference | seed `54d7f96f` | same direct spec | 3 passed |

Timing: an `eval_binop` Eq loop (20000 Int plus 20000 String comparisons) on
the seed, in 6 alternating pairs, took 1.857 s minimum and 1.88 s median before
the fix, and 1.858 s minimum and 1.87 s median after. RSS was 340 MB both ways.

**Still open:** the direct spec has to go green on a Stage 2 rebuilt from a tree
that carries this fix. No bootstrap was run for this change.

## 2026-12-22 verification (linux_x86_64)

Closed. interpreter_result_equality_direct_spec.spl 3/3 PASS run directly by Stage 2 (was 1/3 before the fix); interpreter_result_equality_spec.spl 5/5 PASS. The direct spec was 1 passed 2 failed on the pre-fix Stage 2 e0db2cc5.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
