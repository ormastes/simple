# Flat-bridge: decl body carries heap-tagged values as statement ids (2026-12-16)

Status: OPEN (fail-closed guard added 2026-12-17; producer not yet pinned)

## Symptom
`bin/simple run test/01_unit/compiler/driver/ir_shm_parity_spec.spl` (deployed
binary, ~1,308-module interpreted compile) prints, in two compilation units:

```
[stmt_get_tag] OOB idx=49980419329 arena_len=8247 arena_gen=1778 -> -1   (x5 ids, step 192)
[flat-bridge] missing stmt tag idx=49980419329 tag=-1                     (one per id)
[stmt_get_tag] OOB idx=50000961985 arena_len=2640 arena_gen=2096 -> -1   (7 ids)
```

Each affected function body is silently converted to `NilLit` statements
(`convert_flat_stmt`, `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:2279-2288`),
i.e. code is dropped, not just noise. Not a benign probe.

## What the index is
All 22 ids satisfy `idx % 8 == 1`, sit near 0xBA3...(~5e10) and are spaced by
192 bytes. Runtime tags (`src/compiler_rust/runtime/src/value/tags.rs:3-7`):
`TAG_MASK=0b111`, `TAG_HEAP=0b001`. These are **TAG_HEAP pointers to 192-byte heap
objects allocated back to back**, reinterpreted as i64 — not a stale index from
another arena/generation (those are small ints), not a module<<32 packing, not
uninitialised (0).

## Data path
- `convert_decl_fn` reads `val body = decl_get_body(idx)` (`convert_nodes.spl:2538`)
  and calls `stmt_get_tag(body[si])` (`:2562`), `convert_flat_stmt_in_list` (`:2595`
  -> `:2083`), `convert_flat_stmt` (`:2284`) — matches the 3-calls-per-element log.
- `decl_get_body` (`src/compiler/10.frontend/core/_Ast/decl_nodes.spl:1186`) decodes the
  `decl_body_stmts_flat[idx]` TEXT mirror via `ast_i64_list_split`.
- The writer is `decl_body_stmts_flat[idx] = ast_i64_list_join(body)`
  (`decl_nodes.spl:640`); `ast_i64_list_join` (`:246`) does `int_to_str(value)` per
  element, which prints the raw 64-bit word. So the `[i64]` handed to the decl
  constructor at `:640` already held heap values (boxed objects) instead of stmt
  arena indices; the text round-trip then freezes them as huge "ids".
- Guard: `stmt_get_tag` (`src/compiler/10.frontend/core/ast_stmt.spl:610-626`) only
  bounds-checks and returns -1.

## Open question (next step)
Which parser producer builds the decl body list with non-int elements (a
`[i64]`-typed list whose elements are boxed values — e.g. an Option/struct/list
pushed into it, or a typed-erasure path). Needs a runtime probe: assert
`value % 8 == 0 and value < stmt_count()` in `ast_i64_list_join`'s caller at
`decl_nodes.spl:640` and print the decl name / module, then trace back to the
parser call site. The two hit modules are in the `compiler.driver.*` HIR batch
(gen 1778 and 2096).

## Suggested hardening (once producer is fixed)
Fail closed at the writer (`decl_nodes.spl:640`) on an element that is not a
live stmt index, instead of silently converting the body to `NilLit`s.

## Update 2026-12-17 (fail-closed guard landed; producer still unpinned)

- `decl_fn` now calls `ast_decl_body_ids_check` (`decl_nodes.spl`), which
  panics with `decl_fn <name>: body element <v> is not a stmt id (stmt arena
  len <n>); refusing to drop the body` for any element `< 0` or
  `>= stmt_count()` (the counter `stmt_alloc` uses; the former `stmt_arena_len()` accessor was removed). Spec:
  `test/01_unit/compiler/frontend/decl_body_stmt_id_guard_spec.spl`.
- **Scope of the guard:** the failing path is the frontend COMPILED INTO
  `bin/simple` (release 35d9b1fd125) loading the spec's import closure, not
  `src/compiler/**` read as source — an unconditional `eprint` at the top of
  `decl_fn` in a worktree never fires for `bin/simple run <script>`. So the
  guard is verified under interpretation only; it reaches the observed path
  only after the next compiler redeploy.
- **Repro no longer completes on this host:** two reruns of
  `bin/simple run test/01_unit/compiler/driver/ir_shm_parity_spec.spl` were
  SIGKILLed (rc=137) at parse 344/1309 on
  `src/compiler/20.hir/generated/hir_codec.spl` (memory), before reaching the
  HIR batch where the bad ids appear, so the two `compiler.driver.*` modules
  could not be named. The OOB lines go to stdout via `print` (not `eprint`)
  and cannot be tied to a module from the original split logs.
- Leads not yet followed: (1) runs also log `[simple-runtime][error] rejected
  invalid array handle before dereference ... value_bits=0x...1` (same heap
  tag, same address range); (2) interpreting the core parser on
  `src/compiler/80.driver/build_mode.spl` (55 lines, a body-local
  `extern fn` inside a `match` arm) did not finish in minutes at ~7.5 GB RSS —
  separate defect, worth its own record.
- Next step: after a redeploy carrying the guard, rerun the spec; the panic
  names the decl, which pins the producer.

## Update 2026-12-17 (later: no longer reproduces on rebuilt release/1.0.0 binary)

- After rebuilding `bin/simple` from `release/1.0.0` (`3af4792b087`, carrying
  `ast_decl_body_ids_check`), `decl_body_stmt_id_guard_spec` passed 4/4 and
  `ir_shm_parity_spec` completed full frontend parse + HIR lowering across its
  ~1,300-module closure with zero `ast_decl_body_ids_check` panics, zero
  `[stmt_get_tag] OOB` diagnostics, and zero invalid-array-handle messages.
- That clean run exposed only stale `rt_env_get`/`rt_env_set` imports and
  uninitialized `HirStruct` fields in
  `test/01_unit/compiler/driver/ir_shm_parity_spec.spl`, repaired here.
