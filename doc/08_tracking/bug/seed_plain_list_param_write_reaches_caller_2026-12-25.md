# Seed: a write to a plain list parameter reaches the caller

**Filed:** 2026-12-25
**Status:** OPEN
**Area:** Rust seed, interpreter and JIT; library and compiler code that relies on it

A plain list parameter is a value (`doc/07_guide/language/value_semantics_by_engine.md`;
decision Fable, 2026-12-25). A write in the callee must not reach the caller.

Repro, where the caller holds `[5, 6]` (not kept as a fixture, because the
plain-parameter ratchet counts its writes as new ones):

```simple
fn store(xs: [i64]):
    xs[0] = 1

fn add(xs: [i64]):
    xs.push(9)

fn fill_all(xs: [i64]):
    xs.fill(7)

fn sort_down(xs: [i64]):
    xs.sort_by(\x, y: y - x)

fn main() -> i64:
    var a = [5, 6]
    store(a)
    var b = [5, 6]
    add(b)
    print "store={a} push={b}"
    var c = [5, 6]
    fill_all(c)
    var d = [5, 6]
    sort_down(d)
    print "fill={c} sort_by={d}"
    0
```

| in the callee | seed interpreter | seed JIT | self-hosted interpreter |
|---|---|---|---|
| `xs[0] = 1` | `[1, 6]` | `[1, 6]` | `[5, 6]` |
| `xs.push(9)` | `[5, 6, 9]` | `[5, 6, 9]` | `[5, 6]` |
| `xs.fill(7)` | `[7, 7]` | stops, `Array.fill` not found | `[5, 6]` |
| `xs.sort_by(..)` (descending) | `[6, 5]` | stops, `Array.sort_by` not found | `[5, 6]` |

Measured 2026-12-25 on linux_aarch64: seed sha256 `8fa24ec3f70f7103`,
self-hosted v1.0.0-rc.78 sha256 `737153014fed8853`. Native code has its own open row,
`native_returned_array_param_aliases_caller_2026-12-23`.

## End state and order

Writing to a plain parameter is a compile error. This is the owner decision of
2026-12-12, tracked as todo 1217.

1. The lint. It exists in part: W1006 `plain_param_mutation` in `simple check`
   (`src/compiler/35.semantics/lint/hir_frontend_diagnostics.spl`) and the
   whole-tree ratchet `scripts/check/check-plain-param-mutation-ratchet.shs`,
   which is advisory at push. Neither list knows `sort_by`.
2. Migrate the plain list parameters written in place to `mut`, or return the
   list: about 300 parameters in 141 files (216 in `src/lib`, 84 in
   `src/compiler`, 4 in `src/app`; 143 index stores, 164 push-like calls,
   8 `fill`/`sort`; the kinds overlap; text scan of 2026-12-25).
3. Make the write a compile error.
4. Only then remove the write-back of the seed. Removed earlier, it would break
   the remaining places silently.

## Places that rely on it

Two were already wrong on the self-hosted interpreter (run on rc.78) and take
their list as `mut` now (`test/01_unit/compiler/90.tools/list_param_writers_spec.spl`,
0 of 2 before, 2 of 2 after; the seed passes both ways):

- `src/compiler/90.tools/verify/mcdc_exclusion_evidence.spl`, `_ev_write_u64`
  and `_ev_write_u32`: every number of the encoded row stayed 0.
- `src/compiler/90.tools/duplicate_check/semantic.spl`,
  `quicksort_matches_by_sim`: the matches kept the candidate order.
