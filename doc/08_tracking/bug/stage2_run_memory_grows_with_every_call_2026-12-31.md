# Self-hosted `simple run`: every function call keeps 100 KB and more until the process ends

Status: open

- Severity: P1
- Found 2026-12-31, linux x86_64, after a host ran out of memory.
- Compiler: Stage 2 from source be92862981, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`.

## What happens

`simple run file.spl` of a self-hosted compiler interprets the HIR. Its memory grows with the number of calls the
program makes, not with its live data. Peak resident memory of one process (`/usr/bin/time`):

| Program (a loop in `main`) | 100 rounds | 3,000 | 6,000 | for each round |
|---|---|---|---|---|
| call `add(a: i64, i: i64) -> i64` | 516 MB | 606 MB | 983 MB | 80 to 125 KB |
| call `mk(a, i) -> P`, a struct of two integers | 310 MB | 973 MB | 1,754 MB | 250 KB |
| two method calls on a struct with a list of 1,000 integers | 407 MB | 1,794 MB | 3,360 MB | 510 KB |

- `at(xs, i)` with a list argument: 2,000 calls 585 MB with 10 elements and 619 MB with 1,000. The size of the
  list does not matter. 20,000 calls were killed at a cap of 4 GB.
- A loop of 300,000 rounds without a call: 286 MB, no growth.

The peak of the compile phase (0.3 to 0.5 GB) hides the growth of the first few hundred calls.

### A newer Stage 2 still has it

Source bf4a6ea820, sha256 `970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`, the same programs and host:

| Program | 100 rounds | 3,000 | 6,000 | for each round | before (be92862981) |
|---|---|---|---|---|---|
| `add` | 248 MB | 524 MB | 821 MB | 97 KB | 983 MB at 6,000 |
| `mk` | 245 MB | 804 MB | 1,398 MB | 195 KB | 1,754 MB at 6,000 |
| two method calls | 348 MB | 1,468 MB | 2,888 MB | 430 KB | 3,360 MB at 6,000 |

A fifth less, and still a fixed amount for each call.

## Effect

Any test or tool that makes some tens of thousands of calls needs more memory than a developer machine has:

- `examples/09_embedded/simpleos_nvme_fw/fw/admin_transport_check.spl`: 20.9 GB, killed at a cap of 20 GB after 308 s.
- three processes that ran specs of a list in parallel without a cap: 10.4, 10.3 and 9.7 GB when the kernel ran out of memory.
  From the order of the list they were `std_bcrypt_verify_prefix_spec`, `gxhash128_large_spec` and `gxhash128_medium_spec`; the
  kernel log has no spec names. Finished ones of the same list: `gxhash128_short` 4.3 GB, `gxhash_aes_round` 2.8 GB.
- `question_dot_result_repro_spec.spl`: 9.3 GB when its time limit ended it.

## Where the blocks come from

The struct-returning program was stopped at 150 of its struct allocations (every 212th call of `rt_struct_alloc_typed` after the
400th interpreted call, gdb). All are inside `src/compiler/70.backend/backend/interpreter*.spl`; a stack can count in more than one row:

| Frame on the stack | of 150 |
|---|---|
| `call_hir_function` | 118 |
| `resolve_expr_hir_type_depth` (the type of an assigned expression, worked out again in each round) | 34 |
| `resolve_field_declared_type` | 28 |
| `resolve_function_by_name` | 18 |
| `try_construct_struct_typed` | 14 |
| `dispatch_hir_call_by_names` | 10 |

Many of the stacks end in `spl_copy_container_*`: deep copies of HIR nodes for a parameter or a `match` payload, which native
code never frees. There is no single place that makes most of them. The counts are of blocks, not of bytes.

Two ways to repair it, not tried: keep the answer of `resolve_expr_hir_type_depth` and `resolve_function_by_name` for each
expression; and the general repair, that native code does not copy a struct parameter that is only read
(`struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`). That repair is in
the release line since 09e5c3c921, after both compilers measured here: measure again with a Stage 2 that has it.

## Reproduce

```
fn mk(a: i64, i: i64) -> P: P(a: (a + i) % 1000003, b: i)    # struct P: a: i64, b: i64
fn main():
    var i: i64 = 0
    var t: i64 = 0
    while i < 6000:
        t = mk(t, i).a
        i = i + 1
    print "t={t}"
```

`/usr/bin/time -v <stage2>/simple run probe.spl` with 100 and with 6,000 rounds, under a memory cap of 4 GB.

## Not the same as

`stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` and `release_stage2_parse_rss_jump_7gb_2026-12-14` are about
the memory of loading, parsing and lowering. Here the program is loaded and memory grows while it runs.

## Done when

A native self-hosted compiler runs the three programs above with 6,000 and with 60,000 rounds, and the peak differs by less than 64 MB.
