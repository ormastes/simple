# Interpreter: if val over a read that yields a present None IS entered (the id says the opposite; decision 38 addendum: not entered)

**Status:** OPEN (P2)

CORRECTED 2026-12-24: the first text of this row said the interpreter does not enter; that was read off a compound value and is wrong. Decided (coordinator, with decision 38): if val x = d.get(k) with a key that is present and holds None is NOT entered, on every lane. Measured directly on release 1f67dfd6112 (~/.cache/c21f/values4-keep/d38/n.spl, eight cases: {text: u64?} get of a present None, a missing key, a present Some; the same three for {text: i64?}; [Some(1), None].last(); [None, Some(1)].last()): decided 0 0 1 0 0 1, interpreter 1 0 1 1 0 1 1 1, native 0 0 1 0 0 1 0 1. So the self-hosted interpreter enters for a present None dictionary value (both value types) and for an array whose last element is None; native code does not enter and is as decided. The defect is on the interpreter.

## Evidence

2026-12-24: probe rerun on 1e3f20adb24 with the same result. Native needs no row for this. The wrong binder values natively are row native_if_val_over_read_of_optional_elements_gives_zero_2026-12-24.
