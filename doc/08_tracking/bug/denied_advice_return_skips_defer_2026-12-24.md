# A function left by a denying advice does not run its defer blocks

**Status:** FIXED (P1)

When a `before` advice returns Err, the woven function returns that Err at once (inject_denying_advice). A `defer` block the function has already passed does not run: cleanup the program promised (a lock released, a secret wiped) is silently left out. Same for a denied field read or write (get/set rules) and for a denial before a call instruction. A denial at function entry comes before any `defer` statement of the body, so nothing is skipped there. Native code, pure-Simple compiler; found in review 167.

## Program

```
class Safe:
    key: i64
var CALLS = 0
var DEFERS = 0
fn deny() -> Result<i64, text>:
    CALLS = CALLS + 1
    if CALLS % 3 == 0: return Err("no {CALLS}")
    Ok(1)
fn helper(i: i64) -> i64: i + 1
fn f(s: Safe, i: i64) -> Result<i64, text>:
    defer:
        DEFERS = DEFERS + 1
    val k = helper(i)          # or: val k = s.key
    Ok(k + DEFERS)
# rule: deny before the call of helper (or: get(Safe.key)), advice deny
```

## Evidence

Programs defer_field_denied and defer_call_denied of ~/.cache/c21f/values4-keep/rev167 (b5.src), woven by weave_mir_field_markers_v1 and apply_weaving_result_checked_v1, linked with the C runtime. The function returns k + r.a + (defers run so far). Field rule: plain 7,9,11,13,15,17,19; woven 7,9,no 3,12,14,no 6,17: after each denial the count is one short. Call rule: plain 1,4,7,10,13,16,19; woven 1,4,no 3,9,12,no 6,17. Same text on 1ccff72b0ff and on 80b139a83c5 (the release block of work/rel100-lanec-denyleak-c21f frees records, it does not run defers).

The Rust seed cannot show it: with `on pc{ call(* helper(..)) } use deny before priority 50` (and with execution) it never denies (8,9,10,11, defers=4 for four calls with an advice that returns Err on every second call), and it refuses `pc{get(Safe.key)}` as an unknown selector.

Related: question_mark_err_return_skips_defer_pure_simple_2026-12-24 (the `?` return skips defer too). A repair should run the pending defers on every early leave, in one place.
