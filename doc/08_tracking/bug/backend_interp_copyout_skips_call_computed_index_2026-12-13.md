# Self-hosted interpreter skips copy-out when the `mut` argument's index is computed by a call

- **Severity:** P2 (silent wrong value: no error, no warning)
- **Found:** 2026-12-13, lane sub4-1214-close (guard 99 snippet of
  `interpreter_mut_param_copyout_spec`, run directly)
- **Component:** pure-Simple backend interpreter copy-out
  (`src/compiler/70.backend/backend/interpreter_control.spl`, `copyout_place_kind` / `copyout_stable_index`)
- **Status:** closed (2026-12-13, lane sub4-s2-me-receiver; see Verification)

## Reproduction

`g99.spl`:

```simple
var hits: i64 = 0

fn pick() -> i64:
    hits = hits + 1
    0

fn set0(mut xs: [i64]):
    xs[0] = 9

fn main() -> i64:
    var rows = [[1, 2], [3, 4]]
    set0(rows[pick()])
    print("r={hits} rows00={rows[0][0]}")
    0
```

| Binary | rc | Output |
|---|---|---|
| seed `bin/local/simple run g99.spl` | 0 | `r=1 rows00=9` |
| Stage 2 `stage2_d96a160` (sha256 `23f794da428d19c2...`) `run g99.spl` | 0 | `r=1 rows00=1` |

Each run was wrapped in `systemd-run --user --scope -p MemoryMax=10G`. Logs:
`~/.claude/handover/sub4-20261213/g99_{seed,s2}.log`.

## Mechanism

`copyout_place_kind` (`interpreter_control.spl:1989`) returns 0 ("not a place
copy-out may store into") for an `Index` whose index fails `copyout_stable_index`.
A call such as `pick()` fails that check, because re-evaluating it in `write_back`
would re-run the side effect. A place of kind 0 is never written, so the
write-back is skipped completely. `pick()` runs
once on both binaries (`r=1`), but only the seed stores `9` into `rows[0]`.
The 2026-12-12 notes recorded this as "g99 rows not written back by design". It
is still a silent divergence from the seed, which is the parity target (decision D1).

## Fix direction

Evaluate the index once, keep the resulting integer as the pinned place, and
write back to that element. Do not re-evaluate the index expression and do not
skip the write-back.

## Closing gate

`g99.spl` prints `r=1 rows00=9` on a Stage 2 binary. Guard 99 in
`interpreter_mut_param_copyout_spec` is updated to expect the write-back.

## Verification (2026-12-13, lane sub4-s2-me-receiver)

Fix: branch `work/sub4-s2-me-receiver-20261213` (`interpreter_control.spl`
`copyout_prepin_place` / `copyout_prepin_arg_at`, wired in `interpreter_expr.spl`,
`interpreter_optional.spl`, `eval_builtin_method`). The call-computed index is evaluated
once and pinned as a literal before the place is read, so write-back targets that element.

| Binary | `run g99.spl` |
|---|---|
| seed | `r=1 rows00=9` |
| Stage 2 `stage2_2594297` (sha256 `a445e0af488ac1f0...`) | `r=1 rows00=9` |

`test/01_unit/compiler/backend/interpreter_me_receiver_copyback_direct_spec.spl` 3/3 on
that Stage 2. Guard 99 of `interpreter_mut_param_copyout_spec` now expects the write-back
(`int:193`), 55/55 on seed. Known divergence: an index call that reassigns the indexed
variable itself (`rows = ...` inside `pick()`): seed 57 (writes into the stale array),
Stage 2 97.
