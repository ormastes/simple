# val x = if c: with arm blocks of several lines: x is an unresolved name afterwards

**Status:** CLOSED (P2; fixed 2026-12-25 in `src/compiler/10.frontend/core/parser.spl` and `src/compiler/10.frontend/core/parser_expr.spl` by tracking `par_after_dedent()` so dedented multi-line `if`/`match` blocks do not glue following `(`, `[`, or `-` statements as postfix/binary continuations; verified in interpreter and native LLVM by `test/01_unit/compiler/20.hir/val_multiline_if_block_repro_spec.spl` (2/2 PASS) and `test/01_unit/compiler/20.hir/val_multiline_if_block_prevention_spec.spl` (2/2 PASS))

fn blockarm(c: bool, n: i64, d: f64) -> i64 with the body: val x = if c: (new line) val t = n + 1 (new line) t (new line) else: (new line) d, then ((x / 2) * 4.0) as i64. HIR lowering answers 'unresolved name: x' at the use of x, on the interpreter and in native code alike: the binding is lost when the if that initialises it has an arm block with a statement before its value. The one-line form val x = if c: n + 1 else: d works. Plain code; nothing warns at the declaration.

## Evidence

2026-12-24: probe ~/.cache/c21f/values4-keep/armfloat/e2.spl on release 1f67dfd6112 and on 90fb49bb3a2 plus the arm join branch: 'hir: unresolved name: x' at line 7 col 7 on both lanes in all three trees, so not from the arm join. Not located: whether the parser ends the val statement at the first arm line or HIR drops the binding.
