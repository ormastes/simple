# A Stage 2 built by an old seed leaks old variables through recycled scopes

**Status:** CLOSED (2026-12-23): fixed and verified. Evidence: `doc/08_tracking/evidence/vpclean_l4_s2c_2026-12-23.md`

Under `run`, `test/fixtures/repro/vpclean_l6/scope_reuse_sum.spl` prints `sum 0` instead of `sum 6`, with exit 0.

Cause, found by the peer session: a seed without `b5432743bec` compiles `popped.vars.clear()` in
`Environment._recycle_popped_scope` (`src/compiler/70.backend/backend/env.spl`) as an array clear on a dict, which does
nothing. A later call then sees the variables of a finished one. That the current source has no fault is an inference from
the machine code of 20251b0064eb, not a test.

| Stage 2 (sha256) | Result | Run by |
| --- | --- | --- |
| S2A, 12300caf1aed | `sum 6` | coordinator |
| 23f79659977c, 6b3de1e931eb | `sum 6` | peer session |
| S2B, c977f89e6f12 | `sum 0` | coordinator and peer session |
| 20251b0064eb | `sum 0` | peer session |

S2A does not settle this: its source lacks `6d6fa645021`, which moved the variables into a class field and so introduced the
call `popped.vars.clear()`. Before it the clear was on a dict local.

To close: a Stage 2 whose source contains `6d6fa645021`, built by a seed that contains `b5432743bec`, prints `sum 6`.
