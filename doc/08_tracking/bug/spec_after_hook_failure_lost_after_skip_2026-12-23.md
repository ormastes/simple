# A failing `after_each` hook is lost when the case was skipped

**Status:** VERIFICATION PENDING (P2). Fixed in `src/lib/nogc_sync_mut/spec.spl`; pending rebuilt self-hosted Stage 2 binary verification.
**Date:** 2026-12-23

```
describe "a failing after hook":
    after_each:
        expect(1).to_equal(2)
    it "is reported after a skipped body":
        skip("is reported after a skipped body", "no device")
        return
```

With rc.78 (linux aarch64, interpreter) this prints `skipped` and exits 0. The same program with
`expect(1).to_equal(1)` in place of the skip is red (`Expected 2, got 1`, exit 1), so the hook runs and is checked.
Found by review 51 of the skip branch; the rule is older than that branch.

## Cause

`skip()` marks the case, and `_execute_it` in `src/lib/nogc_sync_mut/spec.spl` returns "skip" when no error was recorded
before the call. An error that the hook records later does not change this. The hook that removes test directories is such
a hook, so a failed cleanup after a skipped case is not seen.

## Next

A failure in a hook has to win over the skip. A failing check in the body after `skip()` is a different case:
`skipped_then_failed` pins that it stays skipped. The Rust seed was not tested; there a skip also hides an earlier failed
check, see `spec_skip_reported_as_pass_2026-11-19.md`. A prevention spec belongs to the repair.
