# Seed stored-array copy planner: `holder_names` blow-up times out Stage 2

- **Status:** fix-implemented-verification-pending
- **Found:** 2026-12-13, release/1.0.0 Stage 2 at `14a5b6431e0`
- **Area:** Rust seed, MIR lowering (`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`)
- **Culprit:** seed PR #16816 (merge `ea10b3274bb`, commit `22039dabe99`), the
  write-detecting stored-array copy planner.

## Symptom

The Stage 2 native-build of `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
(12,604 lines) hit `timeout (300s)`, and the other 268 files were refused as
`NOT_ATTEMPTED: previous native worker timed out`. Stage 2 aborted.

## Evidence

The file's own entry closure (524 files, cold cache, 7 threads), same host:

| seed | result |
|---|---|
| `b62a815577d` (before #16816) | 524/524 compiled, 199 s wall |
| release tip `4b6d4d22fd6` (with #16816) | `switch_operators_calls.spl` timed out at a 900 s per-file timeout |
| tip + this fix | 524/524 compiled, 167 s wall |

A gdb sample of the stuck worker:
`holder_names::add <- holder_names::walk (x3) <- StoredArrayCopyPlanner::decide <- walk_list <- plan`.
A temporary per-function timer showed no other function's planning reaching 200 ms.

## Root cause

`holder_names` collects every `(local, slot path)` that comes to hold a stored
slot, as a fixpoint over the rest of the function. For a call result it adds both
`p` and `[Any] ++ p` for every slot an argument holds. In a long `me` method
(`lower_enum_match_flat`, 1,745 lines) nearly every local derives from `self` or
an earlier local, so the set grows to thousands of entries. `add` deduplicated
it with a linear scan of a `Vec`, inside a fixpoint that re-walks the function
each round, and this ran once per store site.

## Fix

- Deduplicate through a `HashSet` alongside the ordered set.
- Cap the set at `MAX_HOLDER_NAMES` (256). Past it `holder_names` returns
  `None`, and `decide` copies the store, which was the behaviour before the
  planner. A copy is always a correct value-semantics choice; only the
  no-copy optimisation is given up for such functions.
- Unit test `holder_name_blowup_falls_back_to_copy` in
  `src/compiler_rust/compiler/src/mir/lower/tests/stored_array_copy_tests.rs`:
  an 80-link derived chain plans in bounded time and copies.

## Remaining verification

A full Stage 2 build at the fix commit.
