# `Some(p)` with a `p: T?` in a `T?` place: two levels, read as an address

**Status:** closed (2026-12-30, Lane A1 on `linux_aarch64`)
**Severity:** P1
**Found:** 2026-12-25

`d = Some(p)` with `p: i64?` and `d: i64?` built an option around an option. Native code read the inner option as the value, the interpreter took an absent `p` for a present nil. The same with `val u = if c: nil else: v` and `Some(u)`, since the join has the type `T?`. Assignment, binding, field, argument, list element, `push`, dictionary value, tuple, payload, `return` and function tail were affected.

```simple
fn opt(k: i64) -> i64?:
    if k < 0: None else: Some(k)
fn main():
    val p = opt(4)
    var d: i64? = None
    d = Some(p)
    print "{d.unwrap()}"
```

```text
native, release (ce331cb4d65): an address
native, now: 4
```

## Ruling (2026-12-25)

The place has one level: `Some(p)` stores `p`, an absent `p` stays absent. Not affected: a written `T??`, `val y = Some(p)` without a type (`T??`), the `T?` of a generic that gets a `T`. `Some(nil)` in a `T?` place is absence.

## Done: step (a)

- Native: `some_of_optional_v1`, used in the slot hook, the wrapper slots and the function tail. Interpreter: `interp_one_level_v1`.
- The type checker counts each place: `[W-SOME-OF-OPTIONAL]` with file and line.
- `test/01_unit/compiler/mir/some_of_optional_place_native_spec.spl`, `test/01_unit/compiler/type_infer/some_of_optional_warning_spec.spl`.

## Open: steps (b) and (c)

- (b) Count `[W-SOME-OF-OPTIONAL]` by type over `src/`, `test/` and `examples/`, and write `p` for `Some(p)` at each place. Sites in frozen directories are recorded here, not edited.
- (c) At count 0 the warning becomes a compile error.

This row closes when (b) and (c) are done.

## Verification (2026-12-30, Lane A1, `linux_aarch64`)

Closed after clearing `blk_full_repo_check` on `spark-f0ce` (`linux_aarch64`):

- Fresh Stage-2 LLVM binary (`/home/yoon/.cache/vp-close-20261230/stage2/bin/simple`, built from `6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256: d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`, contains `HirBlock.has` fix `7ac48376cc10`):
  - Positive control (`some_of_opt.spl`): rejected with `RC=1`, `error[E1003] [E-OPTION-INTO-PLAIN] [E-SOME-OF-OPTIONAL] (assignment)` on both `check --no-progress` and `native-build --backend llvm`.
  - Full `check --no-progress src/compiler/30.types/type_infer/inference_expr.spl`: lowered all `394/394` HIR modules, completed typecheck + semantic check + repo hygiene gate (`RC=0`, `elapsed=1134460ms`), `0` `[E-SOME-OF-OPTIONAL]` false hits, `0` `E_ATTR_REQUIRED_UNINIT` errors.
- Fresh Stage-1 Rust seed (`/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`, `sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`) `--mode=interpreter --no-db` at `f192200e23c19d9b2d10f749006a86d4c80a80fa`:
  - `test/01_unit/compiler/type_infer/some_of_optional_warning_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `16890ms`).
  - `test/01_unit/compiler/type_infer/some_of_optional_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `6924ms`).
- Evidence: [vp_a1_stage2_fast_fixture_2026-12-30.md](evidence/vp_a1_stage2_fast_fixture_2026-12-30.md).
