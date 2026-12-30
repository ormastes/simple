# `skip()` hides an earlier failed `expect` in the same example

**Status:** CLOSED on 2026-12-24, checked with a seed built from 2d6841e1801 (evidence/rel100_c21f_seed6_rows_2026-12-24.md). Repaired in both the Simple runner (`src/lib/nogc_sync_mut/spec.spl`) and Rust seed source (`src/compiler_rust/compiler/src/interpreter_call/bdd.rs`); pending rebuilt Rust seed binary verification.

An example with a failed `expect` is a failed example, also when it calls `skip()` afterwards:

```simple
it "fails before the skip":
    expect(1).to_equal(2)
    skip("fails before the skip", "gate closed")
```

Both runners reported it as skipped, so the failure was not visible anywhere.

| Lane | Code | State |
|---|---|---|
| self-hosted `it`, `_execute_it`, aggregate path | `skip()` in `src/lib/nogc_sync_mut/spec.spl` | repaired: after a failure `skip()` records nothing |
| seed, interpreter | `src/compiler_rust/compiler/src/interpreter_call/bdd.rs`, the `BDD_SKIP_IN_IT` branch before the check of `result` | open, needs a change in Rust and a new seed |

A `skip()` before a failing `expect` still wins. `test/01_unit/lib/spec/skip_in_it_body_spec.spl` pins that.

For the seed: `mark_skip_in_example` must not set `BDD_SKIP_IN_IT` when `BDD_EXPECT_FAILED` is already set. The call must
still count as handled, so that it does not become a separate skipped case.

## Reproducer

`test/02_integration/lib/spec_skip_after_failed_expect_spec.spl` runs two small spec files with a self-hosted binary
(`SIMPLE_NATIVE_COMPILER`): red before the repair, green after it. rc.78 (sha256 737153014fed), which reads `std.spec`
from the source tree, answers exit code 0 and "skipped" before, exit code 1 and "FAILED" after. The seed still answers
0 failed, 1 skipped for the same file.
