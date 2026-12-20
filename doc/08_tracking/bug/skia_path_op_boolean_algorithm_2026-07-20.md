# Skia path_op boolean polygon ops: 2 of 6 examples fail

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

## Closed 2026-11-25 — all 6 spec oracles pass with the current algorithm

- **measured** Worktree `wt-p2w5-al` at release/1.0.0 HEAD (`ae1572aeb67`),
  pinned tracked `bin/simple.exe` (Rust seed v1.0.0-rc.1, 38,403,072 bytes),
  Windows host. Because the full spec runner is blocked at this HEAD (see
  limits below), the current `src/lib/skia/feature/path_op/boolean.spl`
  (512 lines) was copied byte-identically into an isolated probe module and
  driven through all 6 `it`-block oracles of
  `test/01_unit/lib/skia/path_op_spec.spl` via `bin/simple.exe run`:
  union-overlap bbox + 4 containment points, union-disjoint 3 points,
  intersect-overlap 3 points + bbox, intersect-disjoint 2 points + 0 verbs,
  difference-ring 2 points + bbox, xor-overlap 4 points.
- **measured** Every printed value matched the spec's pinned expectation
  (e.g. `case1 bbox: 0.0 0.0 15.0 15.0`, `case4 verbs: 0`,
  `case6 contains: false true true false`). The "2 of 6 fail" state from
  2026-07-20 no longer exists in the algorithm.
- **limits** (stated, not worked around): `bin/simple.exe test` cannot run
  at this HEAD repo-wide — the pinned seed rejects the
  `@representation_boundary` decorator added by cfd89933699 (known
  source/binary inconsistency), and the seed additionally rejects the
  spec's `use std.skia.feature.path_op.{...}` import because `path_op` is a
  private fn (module-level privacy). Both are environment/binary limits,
  not algorithm failures; the byte-identical-copy probe above is the
  strongest verification available on this host.

## Open 2026-09-16 — needs owner triage (superseded by 2026-11-25 closure above)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-07-20
**Category:** GENUINE-BUG (pure computational geometry, not a rendering/pixel test)
**Spec:** `test/unit/lib/skia/path_op_spec.spl` (4/6 passing)
**Command:** `SIMPLE_RUST_SEED_WARNING=0 timeout 90 bin/release/x86_64-unknown-linux-gnu/simple test test/unit/lib/skia/path_op_spec.spl --no-session-daemon`

## Symptom

`path_op(a, b, op)` (`src/lib/skia/feature/path_op/boolean.spl`, exercised
via `use std.skia.feature.path_op.{PathOp, path_op}`) implements Union /
Intersect / Difference / Xor over `SkPath` rectangles, and the spec checks
results purely via `SkPath.contains(x, y)` point-membership and
`SkPath.bounds()` — deliberately avoiding pixel/rendering assertions
(see the spec's own docstring: "robust against minor algorithm differences
... choice of EvenOdd vs Winding fill rule"). This is genuine computational
geometry logic, not a contested rendering test.

2 of the 6 `it` blocks fail (`Passed: 4, Failed: 2` per the runner's Test
Summary); I was not able to isolate exactly which 2 of the 6 without
per-example diagnostic output (the `simple test` runner does not print
individual assertion failures for this spec — see the general "test runner
detail" caveat in `doc/07_guide/infra/testing.md` § "Runner Operational
Caveats", `Results:` line is the only authoritative summary here). The 6
candidates, by `it` name:

1. `Union of two overlapping rects produces a path whose bbox equals the outer union bbox`
2. `Union of two disjoint rects produces a path containing both centers`
3. `Intersect of two overlapping rects contains only the overlap`
4. `Intersect of two disjoint rects is empty`
5. `Difference: rect minus centered smaller rect does NOT contain smaller rect center`
6. `Xor of two overlapping rects does NOT contain the overlap center`

## Root-cause hypothesis

Not diagnosed in depth (out of time budget for this pass — `boolean.spl`'s
polygon-clipping algorithm needs a dedicated read). Prime suspects given the
test names: disjoint-shape handling (case 2/4 — does the algorithm correctly
produce two disconnected sub-paths, or does it degenerate to a single
bounding path / empty result when inputs don't overlap?) and/or
Difference/Xor carve-out correctness (case 5/6) given Union/Intersect on
*overlapping* rects (cases 1/3) are the most heavily-trodden code paths and
thus more likely to already be correct.

## Suggested next step

Re-run with a small standalone `bin/simple run` repro per candidate (mirror
the pattern used for `math3d_cos_taylor_precision_2026-07-20.md`) printing
`u.contains(...)`/`u.bounds()` values directly to bisect which 2 of the 6
actually fail and get concrete expected-vs-actual numbers before touching
`boolean.spl`.

