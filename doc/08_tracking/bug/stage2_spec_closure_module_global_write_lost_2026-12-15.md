# Stage 2 interpreter loses module-global writes made inside a spec `it` block

- **Severity:** P2 (silent lost write in specs run on Stage 2)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/70.backend/backend/interpreter.spl` (Let arm, `arm_script_main_v1`), `env.spl`
- **Status:** fixed, verification_pending (needs a rebuilt Stage 2)

## Reproduction

```simple
use std.spec.{describe, it, expect}

var picks: i64 = 0

fn pick() -> i64:
    picks = picks + 1
    1

describe "g":
    it "global write from fn":
        picks = 0
        val one = pick()
        expect(picks).to_equal(1)    # Stage 2: Expected 1, got 0
```

| Binary | `it` block | `fn main` variant |
|---|---|---|
| `stage2_relctl_3c5bfd1` (release, sha256 `1a85c221…`) | `Expected 1, got 0` | `MAIN picks=2` (correct) |
| `stage2_freeme_1b42f6d` (sha256 `d68143be…`) | `Expected 1, got 0` | — |

## Impact

`test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_direct_spec.spl`
case 2 ("writes a direct self field store through a computed argument place once")
fails on Stage 2 only on its `free_me_picks` counter; the receiver store
(`loaders[1].n == 7`) lands. The failure predates the free `me` fix.

## Root cause (2026-12-16)

It is not specific to closures or to spec `it` blocks. A script file (no
`fn main`, which includes every spec) gets a synthetic `main` from
`src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`. That `main`
replays each top-level `var`/`val` as a local, and the same binding is also a
module constant, which the interpreter binds as a global. So there were two
cells:

- functions read and wrote the global;
- `main` read and wrote its local, and so did every closure, because
  `snapshot_locals` copies main's locals into the closure frame by value (this
  is why `it` blocks hit it).

A user-written `fn main` has no replay, which is why the `fn main` variant
above was correct. The Rust seed keeps a top-level `var` as a single global
(see `interp_toplevel_loop_fast_path_global_writeback_2026-10-19.md`).

## Fix

The fix is in the interpreter backend; the frontend replay is unchanged, so
native lanes are not affected.

- `arm_script_main_v1` (`interpreter.spl`) runs before the entry `main`, and
  only for the synthetic main (zero span, `make_span`). It records each
  entry-module constant's declaration span start and the frame base of `main`.
- In the `Let` arm, a binding in that frame whose name and span start match a
  constant is the replay, so it writes the module global. A genuine local of the
  same name has another span, and an explicit `fn main` is never armed. The
  check costs one integer compare on every other `Let`.
- Owned in-place array stores and discarded pushes (`env.spl` `owned_arrays`,
  `eval_discarded_expr`) now also accept the module-global slot (scope index
  -1). A script's top-level array loops therefore stay in place instead of
  copying on every store. `define_global` forgets ownership on rebind.

## Evidence

| Run | Binary | Spec | Result |
|---|---|---|---|
| red | seed `54d7f96f`, fix reverse-applied | `test/01_unit/compiler/backend/interpreter_script_module_global_spec.spl` | 2 passed, 3 failed (`int:0` vs `2`, `int:0` vs `5`, `int:1` vs `66`) |
| green | seed `54d7f96f`, fix applied | same | 5 passed (both shadowing negatives included) |
| red | `stage2_6ff098a` (sha `e0db2cc5…`) | `test/01_unit/compiler/backend/interpreter_script_module_global_direct_spec.spl` | 0 passed, 2 failed (`Expected 1, got 0`; `Expected 3, got 1`) |
| reference | seed `54d7f96f` | same direct spec | 2 passed |

Timing used an in-process script loop on the seed, alternating before and after
under load 21-40. The ranges overlap. The function-call row has slow outliers
after the fix, but alternating pairs taken at lower load match, so no
regression could be told apart from load noise:

| Loop | Before | After |
|---|---|---|
| related interpreter specs (index-store value, lexical frame, owned index store, cross-module, mut copy-out, catch-panic, option, free-me hir) | - | all green on the seed with the fix (28/28 cross-module, 61/61 copy-out) |
| top-level 3000 pushes plus 3000 index stores | 8.0-14.8 s | 8.0-10.3 s |
| 20000-iteration scalar loop | 0.96-1.34 s | 0.96-1.09 s |
| 5000 calls of a two-`Let` function | 13.2-15.9 s (6 runs) | 13.3-21.9 s (7 runs); the last two alternating pairs were 14.1 and 14.3 s after vs 15.9 and 13.3 s before |

RSS was the same, about 687 MB.

**Still open:** the direct spec has to go green on a Stage 2 rebuilt from a tree
that carries this fix. No bootstrap was run for this change.
