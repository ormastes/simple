# Native: a closure does not open an option that it captured

**Status:** CLOSED 2026-12-25 (native build with the rc.83 compiler right, S2C without the repair wrong; `doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`)
**Date:** 2026-12-24

```
val p = a.last()          # a = [4]
val f = \x: x + (p ?? 9)
print "{f(1)}"            # 5; release 00494a06746 printed 210436638712482 and the like
```

The number is the address of the option plus `x`. A captured `text?` gave an empty text, a captured `f64?` gave 0. The default for an absent option was
right, and so were `if val v = p` and `p.is_some()`. It does not depend on `last()`: an option from a function did the same.

Cause: the MIR lowering marks a local that holds an Option handle (`option_value_locals`), and `??` opens the handle only with that mark. Two places copy a
captured variable without the mark: `snapshot_lambda_capture` (a lambda bound to a name and called there) and the load of the captures in a lifted
closure (passed as an argument or returned). Both keep it now.

Spec: `test/01_unit/compiler/mir/closure_captured_option_native_spec.spl`.

Not repaired: a closure that calls another captured closure is refused, not wrong: "indirect callable lacks a proven function signature".
