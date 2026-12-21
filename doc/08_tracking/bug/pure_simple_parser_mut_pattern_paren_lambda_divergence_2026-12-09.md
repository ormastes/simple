# Seed / pure-Simple grammar divergence: `Ctor(mut x)` patterns and paren lambdas (2026-12-09)

- **ID:** `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09`
- **Severity:** P1 (each occurrence stops every full-CLI / Stage 2 native build in the parse phase)
- **Status:** CLOSED (2026-12-21 — Option 1 resolved + capture semantics decision 2026-12-11; Stage-4 `p4/simple native-build` verified `Some(mut x)` and `\(a, b):` / `\():` / `\(v):` printing `MPPL_PROBE res=23` / `MPPL_OK`, `rc=0`; `mut_pattern_and_paren_lambda_spec.spl` 12/12 PASS and `match_lambda_capture_scope_spec.spl` 12/12 PASS; see `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_batch2_2026-12-21.md`).
- **Layer:** `src/compiler/10.frontend` (pure-Simple parser) vs `src/compiler_rust/parser` (Rust seed)
- **Found by:** release-tip triage 2026-12-09; PRs #15639 and #15640 fixed the sites that broke the tip

## Symptom

The Rust seed parser accepts four forms that the pure-Simple parser rejects:

| form | example | seed | pure-Simple |
|---|---|---|---|
| `mut` binding inside a constructor pattern | `Some(mut x)`, `Ok(mut stream)` | accepted | `expected ), got Ident` |
| paren-list backslash lambda | `\(a, b): a + b` | accepted (same AST as `\a, b:`) | `expected :, got (` |
| empty paren backslash lambda | `\(): 7` | accepted (NOT the same AST as `\:`, see below) | `expected :, got (` |
| paren single param | `\(frame): ...` | accepted | `expected :, got (` |

`bin/simple run` / `bin/simple test` parse with the seed, so specs stay green.
Only the self-hosted parse path (`simple check`, `simple lint`, Stage 2 /
full-CLI native-build) rejects the file, and a single rejected file stops a
whole native build. That is how #15480 (`if val Some(mut spare) = ...` in
`gui_content_renderer.spl`) and the persistent-shm lambdas
(`\(task, cache):`, `\():`, `\(frame):`) broke the release tip.

None of these forms is documented. `doc/07_guide/quick_reference/syntax_quick_reference.md`
lists only `\x:`, `\a, b:` and the block form.

## Where the seed accepts them

- Paren lambdas: `src/compiler_rust/parser/src/expressions/postfix.rs:1126-1150`
  (`parse_lambda_params`): `\(` consumes `ident (, ident)*` `)` and pushes each
  name as an ordinary `LambdaParam`, so `\(a, b):` is AST-identical to `\a, b:`.
- `mut` in constructor patterns: `src/compiler_rust/parser/src/parser_patterns.rs:260` takes `mut ident`
  as a binding mode; the pure-Simple pattern/if-val head parser reads the head
  as an expression and has no binding mode.

## Capture-scope difference between `\:` and `\():` (seed only)

`postfix.rs:1151-1171`: an empty `\:` sets `capture_all = true`; `\():` goes
through the paren branch and leaves `capture_all = false`.

- Seed HIR lowering (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs:961-1004`):
  `capture_all` captures **every** outer local; otherwise only the identifiers
  the body uses (`collect_used_identifiers`).
- Seed interpreter (`src/compiler_rust/compiler/src/interpreter/expr/control.rs:27-57`):
  same split.
- Pure-Simple HIR (`src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl:2339`)
  builds `HirExprKind.Lambda(params, body, [])` with no capture-all flag, so the
  self-hosted compiler does not distinguish the two.

Consequence: #15640 rewrote `\():` to `\:` in
`src/compiler/80.driver/driver_build/win_mapped_worker_pool_v1.spl`
(`read_line_fn` in `win_shm_worker_stdio_loop_v1`). Values observed by the
body are unchanged, but **under the seed** (which builds Stage 2) that lambda
now captures every outer local of the function instead of only
`stdin_pipe`. That is a capture-width (memory/lifetime) change, not a value
change. It is recorded here rather than silently accepted.

## Live sites fixed in this change

- `src/app/ssod/main.spl:76` `Ok(mut stream):` -> `Ok(accepted):` + `var stream = accepted`.
  `TcpStream` is a **class** (`src/lib/nogc_sync_mut/io/tcp.spl:167`), so the
  `var` aliases the accepted object (no copy); the `var` is needed because
  `close()` is `me fn` (`tcp.spl:470`).
- `src/app/interpreter/utils/slicing.spl:79` `\(k, v):` -> `\k, v:` (AST-identical in the seed).

## Ratchet

`scripts/check/check-pure-simple-parse-tree.shs` parses every `src/**/*.spl`
(excluding `src/compiler_rust/**` and `*/vendor/*`; the four symlinked dirs
`src/app/{t32_lsp_mcp,cmm_lsp,t32_cli,mcp_t32}` into `examples/` are not
followed) with the pure-Simple parser. The oracle is the parse-only worker
`src/app/check/parse_tree_main.spl`, which calls `parse_module_silent_checked`
(the entry `simple lint` uses) once per listed file and prints
`PARSE-OK` / `PARSE-FAIL` / `PARSE-UNREADABLE` per file plus a `PARSE-DONE <n>`
trailer. It is not `simple check --syntax-only`: that command skips parsing
SSpec files and mixes non-parse lint errors into its verdict. The gate compares
the failing set with `scripts/check/pure_simple_parse_tree_baseline.txt`. New
failures FAIL, stale baseline entries FAIL. An unreadable source (read error,
or non-zero size that reads back empty, e.g. mode 000 or invalid UTF-8) is
ERROR and cannot be baselined; a truly empty file parses. Registered as the
bootstrap-tier row `pure-simple-parse-tree` in
`config/check/must_check_gates.sdn` in **`todo` mode, not `automated`** (too
slow and binary-dependent for the push or `local` tier; see the row text).
Until then it is run by hand: `SIMPLE_BIN=<seed> sh scripts/check/check-pure-simple-parse-tree.shs`.

**Why `todo`, not `automated`.** An automated bootstrap row that exits
non-zero is fatal: `check-bootstrap-must-pass.shs` (~lines 633-650) fails it,
and `scripts/bootstrap/bootstrap-from-scratch.sh` (~line 8181) then exits
FAILED after the deploy commit, so the binary is published but ADMITTED is
lost. That run uses the Stage 4 binary as `SIMPLE_BIN`, and the worker is
unproven there. The gate and baseline have only been measured under the seed
interpreter. A Stage 2 bootstrap CLI cannot stand in: given the worker `.spl`
it compiles it (~90 s), then `get_args()` is empty
(`stage2_interpreted_script_get_args_empty_2026-12-09.md`, worked around with
`PURE_PARSE_LIST`) and the read stops with `unbound extern function:
rt_io_file_seek` (`selfhosted_interpreter_rt_io_file_seek_unbound_2026-12-09.md`;
every std file read goes through that extern, so Stage 4 almost certainly
fails the same way). No Stage 4 binary was on the host to measure
(2026-12-09). Promote the row to `automated` only after one PASS is recorded
with a real Stage 4 `SIMPLE_BIN`. If that run reports a different failing set,
the difference is itself a parser-divergence finding, not a reason to
regenerate the baseline.

First run (2026-12-09, seed-interpreted pure-Simple parser, aarch64, 4 jobs x 400 files):
`PASS — 20478 file(s) parsed, 76 baselined failure(s), 0 new, 0 stale`, 167 s scan /
176 s wall, 3.5 GB peak RSS. None of the 76 baselined failures is a `Ctor(mut x)` or
paren-lambda site; after the two fixes above, the tree carries no occurrence of either form.
The 76 are other pre-existing grammar gaps (class-body tokens, struct-literal field names,
generic `<` heads, `nil` initializers, ...) and are tracked only by the baseline.

## Owner decision requested

Pick one, so the two parsers stop disagreeing:

1. **Grow the pure-Simple parser**: add `mut` binding mode to constructor
   patterns / if-val heads, and accept `\(a, b):` / `\():` as lambda params.
   Then decide whether `\():` keeps the seed's "capture only what is used"
   meaning (and `\:` keeps capture-all), and document both forms in
   `syntax_quick_reference.md`.
2. **Make the seed reject them**: remove the paren branch of
   `parse_lambda_params` and the `mut` pattern binding from the seed parser,
   so a spec run fails exactly where the self-hosted build would. The
   capture-all split then has no spelling for "no params, narrow capture";
   decide whether `\:` should keep capture-all in the seed at all.

Until decided, the ratchet (run by hand until its bootstrap row is promoted from `todo`) keeps new occurrences out of `src/`.

## Resolution (2026-12-11, Option 1)

Selected Option 1 (grow the pure-Simple parser to match the seed grammar):

1. **Parenthesized backslash lambdas (`\():`, `\(x):`, `\(a, b):`)**:
   - `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl` parses an
     optional `(` param-list `)` after `\` before entering the shared
     `lex_enable_forced_indentation()` / `:` / body path, rejecting malformed
     forms such as `\(a, ): x` and `\(123): x` with a parse error.
2. **`mut` binding inside constructor/tuple patterns (`Some(mut x)`, `Ok(mut stream)`, `Pair(mut a, b)` in `match`, `if val`, `while val`)**:
   - Added scoped `par_pattern_depth` on `ExprNestState` (`parser_expr.spl`,
     reset in `parser_init_with_path` and swapped by `ParseContext`), entered
     around pattern heads in `parse_if_stmt`, `parse_while_stmt`,
     `parse_match_arms_common` (`case` and caseless arms), `parse_receive_stmt`,
     and `parse_if_expr` (`parser_stmts.spl`), and restored before guards/bodies.
   - `parse_call_arg_raw()` (`parser_expr.spl`) and `parse_primary_expr()`
     (`primary_expr.spl`) rewrite `mut <ident>` inside pattern heads to the
     marker call `__mut_pattern(name)` (leaving bare `mut` with no following
     binding identifier as a normal identifier).
   - `convert_flat_pattern` (`_FlatAstBridge/convert_nodes.spl`) lowers
     `__mut_pattern(name)` to `PatternKind.Binding(name, true)`, which HIR
     lowering (`expression_components.spl`) defines as a mutable variable
     (`HirPatternKind.Binding(sym, true)` / `sym.is_mutable == true`).
   - The pure-Simple core interpreter (`eval.spl`, `eval_tables.spl`,
     `resolve.spl`) recognizes `__mut_pattern(name)` (and tuple patterns) when
     matching arms and refreshes fast-local slots on match binding.
3. **Documentation & regression coverage**:
   - Documented both forms in `doc/07_guide/quick_reference/syntax_quick_reference.md`.
   - Added unit regression spec `test/01_unit/compiler/frontend/mut_pattern_and_paren_lambda_spec.spl`.

## Related: release tip Stage 2 after #15640 (not this bug)

Stage 2 of `origin/release/1.0.0` 55833c9e520 with open PR #15584 merged
locally (`--full-bootstrap --stop-after-stage2 --backend=llvm`, fresh seed):
`compiled=1749 reused=0 failed=1`. The one failure is a HIR error, not a parse
error: `src/compiler/70.backend/linker/link.spl` reads
`site.has_context_type`, but PR #15613 (`3f9ca1544d8`, IAS M4 #DESUGARED)
turned `UsageSite.context_type` in `obj_taker.spl` into
`InstantiationTypeInfoV1? = None` and removed `has_context_type`
("Cannot infer field type: struct 'UsageSite' field 'has_context_type'").
#15613 landed before #15640, after the triage lane's green Stage 2 at
b0807d9e1ad.

### Capture semantics decision (2026-12-11, handover item 13e)

The grammar decision above covers both empty parameter spellings. The later
capture decision gives both spellings inferred captures. An explicit star in
the Rust seed requests all outer locals.
