# Stage 2 interpreter loses module-global writes made inside a spec `it` block

- **Severity:** P2 (silent lost write in specs run on Stage 2)
- **Found:** 2026-12-15 while gating `work/free-me-copyback-20261215`
- **Component:** `src/compiler/70.backend/backend/interpreter.spl` (Let arm, `arm_script_main_v1`), `env.spl`
- **Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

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

The fix is in the interpreter backend. The frontend replay is unchanged, so the
native lanes are not affected.

- **Arming.** `arm_script_main_v1` (`interpreter.spl`) runs before the entry
  `main` on both entry paths, `process_verified_module_with_providers` (which is
  what `simple run` reaches through `driver.spl:144`) and
  `interpret_hir_entry_fn_v1`. It arms only the synthetic main (zero span,
  `make_span`). It records each entry-module constant's declaration span start
  and the frame base of `main`.
- **Replay check.** In the `Let` arm, a binding that meets all three conditions
  is the replay, and it writes the module global:
  - it runs in that frame;
  - it is directly in main's body scope (`scopes.len() == frame_base + 1`);
  - its name and span start match a constant.

  A nested block's `Let` can carry a zero span, so the scope check is needed. A
  genuine local has another span or scope, and an explicit `fn main` is never
  armed. Every other `Let` pays one integer compare.
- **Owned arrays.** In-place index stores and discarded pushes now also cover
  module-global arrays (scope index -1), so a script's top-level array loops stay
  in place instead of copying on every store. Global ownership lives in its own
  `owned_global_arrays` dict, so scope pops never scan it. Every global read
  (`lookup`, `resolve_binding`, `read_at_scope`) and `define_global` forgets it.
- **Semantics now match the seed.** Closures over a script's top-level `var`
  see the live global instead of a snapshot: three closures over `k` in a loop
  give 303 on the seed, 2 before this fix, and 303 after.

## Evidence

| Run | Binary | Spec | Result |
|---|---|---|---|
| red | seed `54d7f96f`, fix reverse-applied | `test/01_unit/compiler/backend/interpreter_script_module_global_spec.spl` | 3 passed, 6 failed: `int:0` vs `2`, `int:0` vs `5`, `int:1` vs `66` (same-module block), `int:2` vs `303` (closure capture), `int:1` vs `66` (imported-module block, std.spec shape), `int:22` vs `122` (array alias) |
| green | seed `54d7f96f`, fix applied | same | 9 passed, including 3 shadowing negatives (function local, explicit `fn main` local, nested-block local) |
| red | `stage2_6ff098a` (sha `e0db2cc5…`) | `test/01_unit/compiler/backend/interpreter_script_module_global_direct_spec.spl` | 0 passed, 2 failed (`Expected 1, got 0`; `Expected 3, got 1`) |
| reference | seed `54d7f96f` | same direct spec | 2 passed |

The expected values 303, 1 and 122 were taken from the seed running the same
source as a script.

Related interpreter specs are green on the seed with the fix: index-store value,
lexical frame, owned index store, cross-module (28/28), mut copy-out (61/61),
catch-panic, option, free-me hir, and result.

Timing was taken in-process on the seed, under load 20-40, with 6 alternating
pairs that flip which side runs first:

| Loop | Before min / median | After min / median |
|---|---|---|
| non-script `fn main`: 1 global push, then 5000 calls | 15.00 / 15.5 s | 15.06 / 16.0 s |
| script top level: 3000 pushes plus 3000 index stores | 7.97 / 8.6 s | 8.08 / 8.6 s |
| cross-module spec, whole file | 761 s | 765 s |

An earlier run of 5 pairs on a two-`Let` function loop gave minima of 13.2 s
before and 13.3 s after, but 4 of those 5 pairs were slower after (up to
21.9 s), during load spikes. RSS was unchanged, about 687 MB.

## Still open

- Both direct specs have to go green on a Stage 2 rebuilt from a tree that
  carries this fix. No bootstrap was run for this change.
- The RSS of a top-level array loop on the no-free native runtime is unmeasured.
  Seed RSS says nothing about that runtime.
- A top-level name declared twice still splits into a local and a global. The
  module keeps one constant per name, so `script_binding_starts` holds only one
  span start. Only the matching declaration is replayed to the global; the other
  `var`/`val` of the same name becomes a main local.
- `JitInterpreterBackend.process_module` (`jit_interpreter.spl`) builds its own
  context and is not armed. Filed as
  `jit_interpreter_script_main_global_split_2026-12-16`.

## Strict-mem follow-up (2026-12-16)

The replay used to return before `mark_uninit`, so under `SIMPLE_STRICT_MEM` an
initializer-less replayed binding read before its first write returned nil
instead of trapping. It now marks the global slot (`mark_uninit_global`, key
`-1:{name}`), which `is_uninit` and `clear_uninit` already resolve to.

The new case in `interpreter_strict_mem_spec.spl` drives the armed replay
directly:

- without the mark it fails (`read did not trap`); with it the read traps and
  the assignment clears the mark;
- `mark_uninit makes is_uninit true` fails before and after this change. That
  failure predates this work and is not caused by it.

This cannot currently be reached from source. The frontend zero-initializes
`var x: i64` and rejects an initializer-less `var` of a type with no safe zero,
so the HIR uninit marker never reaches a top-level replay. Seed probes of
`var x: i64` read before write returned `int:0` both before and after the
bug-2 fix.

## 2026-12-22 verification (linux_x86_64)

Closed. interpreter_script_module_global_direct_spec.spl 2/2 PASS run directly by Stage 2 (was 0/2 before the fix); interpreter_script_module_global_spec.spl 9/9 PASS. The direct spec was 0 passed 2 failed on the pre-fix Stage 2 e0db2cc5.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
