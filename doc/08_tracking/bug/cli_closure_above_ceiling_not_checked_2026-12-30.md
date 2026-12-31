# The CLI source closure is above its ceiling, and no automatic check says so

- **Id:** cli_closure_above_ceiling_not_checked_2026-12-30
- **Severity:** P2
- **Status:** open
- **Kind:** build cost

## Measured

Official walk (`scripts/check/cli-closure-list.spl`) of `src/app/cli/main.spl`:

| State | Files |
|---|---|
| Ceiling in `slim_core_closure_ratchet_spec.spl` ("may only shrink") | 1669 |
| 2026-12-25, c9bcf1b9702 (run 51852720253) | 1748 |
| 2026-12-30, 382d328d7af plus the import cut of #22514 | 1813 (78 files added, 13 removed) |

A walk needs a complete checkout. Without `src/compositions` it counts 1999, because the full set of backends replaces the slim one.

## What added files since 12-25

Found with a static import count over every merge. It counts slightly differently (1866 to 1942), so read it as the order of size.

| PR | Files | Subject |
|---|---|---|
| #21924 | +12 | generated HIR codec split into parts |
| #21518 | +11 | `nogc_async_mut` as the default library |
| #21929 | +10 | MIR `expr_dispatch` split |
| #21928 | +9 | MIR `switch_operators` split |
| #21075 | +6 | AOP match report in the build driver |
| #21894 | +6 | MIR statements split |
| #21895 | +5 | MIR `method_calls` split |
| #21816 | +3 | MIR returned-struct split |

About 45 of the 76 files come from the five splits and the generated codec parts. They move code to lower the memory of one compile unit, and add little new code.

## Why nothing stopped it

- No workflow runs `slim_core_closure_ratchet_spec.spl`. It was already exceeded on 12-25.
- `cli-closure-daily.yml` reached `main` only on 2026-12-30 (#22486). A schedule runs from the default branch, so it had no daily run before that.
- That workflow compares with the previous list only. It does not know the ceiling. Its first run has no earlier list and ends red.

## Next step

The owner decides the number: a file count punishes the splits that lower memory. Then the daily workflow checks it.
