# Stage3 "source 11" interpreter files exceed their streaming-surface size caps

**Found:** 2026-11-29, triage of `test/01_unit/compiler/bootstrap/stage4_streaming_surfaces_contract_spec.spl`
(example "bounds source 11 and projects callables through compact function headers").
**Status:** open. **Needs an owner decision:** either split the files or loosen the ratchet.

## Facts

509a9b5617f bounded the Stage3 surface frontier by capping the size of the
"source 11" interpreter backend files. Two of the three files are now over their caps:

| file | current bytes | cap | over by |
|---|---|---|---|
| `src/compiler/70.backend/backend/interpreter.spl` | 48,762 | < 35,000 | 13,762 |
| `src/compiler/70.backend/backend/interpreter_expr.spl` | 31,866 | < 30,000 | 1,866 |
| `src/compiler/70.backend/backend/interpreter_binop.spl` | 15,249 | < 20,000 | (within cap) |

The growth came from deliberate interpreter work, not from a regression or a rewind:
- `interpreter.spl`: 19e7f9772eb, 34b69679e09, 6eda0ef76ce
- `interpreter_expr.spl`: 73a44e456d9, a48ff21b508

The cap is a ratchet, so nobody has loosened it. The spec stays red until this is decided.

## Why a split was not done in the triage lane

There is a precedent for splitting: `impl InterpreterBackendImpl` already spans
`interpreter_{calls,control,convert,expr,binop,optional,aop_weave}.spl`. A split is
still not a clean move here, for three reasons:
- The natural home for the comparison and equality helpers is `interpreter_binop.spl`.
  Those helpers are `eval_gt`, `eval_gteq`, `eval_unaryop`, `values_equal` and
  `enum_payloads_equal` in `interpreter.spl`, lines 765-907, about 6 KB. Adding them
  would push `interpreter_binop.spl` past its own 20,000 cap.
- To get under 35,000, about 14 KB has to leave `interpreter.spl`. That means two or
  more new sibling modules: the place/store helpers at lines 401-570, plus the
  comparison helpers above. Each new module needs wiring (`use` lines, plus the
  FILE.md and fan-out guards).
- The interpreter backend only runs inside a built pure-Simple compiler. The triage
  lane could not build or verify one, because cargo and bootstrap were out of scope.

## Options

1. Split `interpreter.spl` into two new siblings (place/store helpers and
   comparison/equality helpers), and move about 2 KB of `interpreter_expr.spl`. The
   same `InterpreterBackendImpl` surface is kept. Verify with a Stage3 build plus the
   interpreter specs.
2. Raise the caps. The spec's own comment, added at 509a9b5617f, names the Stage3
   frontier as the reason for the bound, so the owner has to accept losing it.
