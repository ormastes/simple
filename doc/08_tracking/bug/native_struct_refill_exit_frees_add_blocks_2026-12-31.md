# The exit free of struct refill slots adds seven blocks for each live local at each return

Status: verification_pending

- Severity: P2 (compile time, and values that are no longer freed in large functions)
- Since af57e64e62 (`emit_struct_refill_exit_frees_v2`).
- Repair landed in `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (Wave L Lane 1, `2027-01-01`): plain struct exit frees and refill overwrite frees now lower straight-line inside one `struct_refill_exit_free` block per `Ret` (`big(20, 5)` drops from `1,157` to `243` blocks `< 256`; `blocks(6,4) - blocks(6,0) == blocks(2,4) - blocks(2,0) == 17`; 4 MIR instructions per plain exit release). Evidence: `doc/08_tracking/evidence/wL_lane1_struct_refill_flat_exit_2027-01-01.md`. Awaits post-fix Stage-2 LLVM rebuild for final closure.

## What happens

Each planned slot is freed at each `Ret` block through its own check, scope and free blocks. Counted in the lowered MIR of a
function with N locals `var f = S(..); f = xs[k]; t = t + f.a` and R early returns, linux x86_64, release 2bbe5ed37d;
beside it a release as one straight line, `rt_free(address * rt_object_release_ok(token))` (work/common-resource-20261231, c2d2925ac1):

| N | R | blocks | `rt_free` calls | blocks, straight line | calls |
|---|---|---|---|---|---|
| 2 | 0 | 45 | 4 | 21 | 2 |
| 2 | 4 | 114 | 12 | 34 | 10 |
| 6 | 0 | 133 | 12 | 61 | 6 |
| 6 | 4 | 314 | 36 | 74 | 30 |
| 20 | 0 | 441 | 40 | 201 | 20 |
| 20 | 5 | 1,157 | 140 | 217 | 120 |

So 7 blocks for each live local at each return. Two effects:

- compile time follows the number of blocks, moderately: 140 s of user CPU for the function with 20 locals and 5 returns against 126 s
  with the straight line (compiler sources run by the seed, both with the repaired coverage probe scan);
- `mir_m6_drop_insertion_v1` returns at once for a function with more than 256 blocks, so none of its other values is
  dropped. The six locals above with four returns are over the limit, and so are twelve locals without a return.

## Expected

`early returns add no block for each live local`: for the program above the blocks that four returns add with six locals equal
those that they add with two (here 181 and 69), at most four instructions for each release, and one release for each live
local on each way out. That was the first example of `struct_local_release_per_return_size_spec`; it moves back there with the repair.

## Possible repair

`rt_object_release_ok` answers only 0 or 1, 0 for an empty slot, and `rt_free` ignores null, so the flat form needs no branch.
A slot that may be returned needs one more factor (`own` differs from the returned word). Not tried on this code.
