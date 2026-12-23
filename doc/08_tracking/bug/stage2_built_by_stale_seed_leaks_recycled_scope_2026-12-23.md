# A Stage 2 built by an old seed leaks old variables through recycled scopes

**Status:** verification_pending (P2)

Under `run`, `test/fixtures/repro/vpclean_l6/scope_reuse_sum.spl` prints `sum 0` instead of `sum 6`, with exit 0.

Cause, found by the peer session: a seed without `b5432743bec` compiles `popped.vars.clear()` in
`Environment._recycle_popped_scope` (`src/compiler/70.backend/backend/env.spl`) as an array clear on a dict, which does
nothing. A later call then sees the variables of a finished one. No fault is known in the current source.

| Stage 2 (sha256) | Result | Run by |
| --- | --- | --- |
| S2A, 12300caf1aed | `sum 6` | coordinator |
| 23f79659977c, 6b3de1e931eb | `sum 6` | peer session |
| S2B, c977f89e6f12 | `sum 0` | coordinator and peer session |
| 20251b0064eb | `sum 0` | peer session |

To close: a Stage 2 built from a seed that contains `b5432743bec` prints `sum 6`. This is not proven yet.
