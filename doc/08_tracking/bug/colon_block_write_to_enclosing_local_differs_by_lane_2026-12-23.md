# A write from a colon block to an enclosing local differs by lane

Status: OPEN. A plain assignment warns; push, index and field writes do not, and their result still differs by lane (24 Dec 2026). Decided on 2026-12-23: such a write is refused
like any closure write, first as a warning. The state goes into a class object.
Pure-Simple warns since `4f5664b395b` (`W-CAPTURED-WRITE`), and the Rust seed
warns since `18b1850bb79` (`src/compiler_rust/parser/src/capture_write_check.rs`).

A colon block becomes a lambda argument, and a lambda captures by value.
`capture_write_check.spl` and its seed twin treated the block as a scope and
reported nothing, so the write was lost without a message, or kept.

```simple
fn block(name: text, body: fn()):
    body()

fn main():
    var n = 1
    var xs = [1]
    var d: Dict<text, i64> = {"a": 1}
    var p = P(x: 1)          # struct
    val c = C(x: 1)          # class
    block "b":
        n = n + 1
        xs.push(2)
        xs[0] = 7
        d["k"] = 2
        p.x = 9
        c.x = 9
    print "n={n} xs={xs.len()},{xs[0]} d={d.len()} p={p.x} c={c.x}"
```

Outer values after the block, measured on 2026-12-23 (linux_aarch64, seed
`471f3e4839dc`, rc.78):

| Lane | n | xs length, xs[0] | d length | p.x | c.x |
|---|---|---|---|---|---|
| run in place would give | 2 | 2, 7 | 2 | 9 | 9 |
| seed, `SIMPLE_EXECUTION_MODE=interpreter` | 1 | 1, 1 | 1 | 1 | 9 |
| seed, `SIMPLE_EXECUTION_MODE=jit` | 1 | 1, 1 | 2 | 1 | 9 |
| rc.78 `run` | 1 | 1, 1 | 1 | 1 | 9 |
| rc.78 native-build (LLVM) | 1 | 2, 7 | 2 | 9 | 9 |

In a spec, with the locals declared in `describe`:

| Write in | seed, both modes | rc.78 `run` |
|---|---|---|
| `it` or `context`, read afterwards in `describe` or the next `it` | lost | lost |
| `before_each`, read in the example | visible, fresh for each example | lost |
| `after_each`, read in a later example | visible (`after_each_capture_writeback_spec`) | not measured |

The self-hosted HIR interpreter was not measured. rc.78 native cannot build the
spec: `to_equal` is an unresolved method call, and "cannot materialize lambda for
its declared function slot". With hooks of the same shape in a file with
`fn main`, a `before_each` write to a local on rc.78 native reaches the example
for `xs.push` and is lost for `n = n + 1`.

## The two replacements

Written from `block`, `it`, `before_each` and `after_each`, read in the block, in
a later example and in a function:

| Lane | class object field | module variable |
|---|---|---|
| seed interpreter | kept | kept in a spec; lost between two closures in a file with `fn main` (`seed_interp_module_var_write_lost_between_closures_2026-12-23.md`) |
| seed JIT | kept | kept |
| rc.78 `run` | kept | kept |
| rc.78 native, file with `fn main` | kept | kept |
| rc.78 native, script file | kept (`block` only) | two copies (`native_script_module_var_two_copies_2026-12-23.md`) |

Only the class object holds in every cell that could be measured. Related:
`native_closure_index_write_reaches_captured_array_2026-12-22.md`.

## Status update (2026-12-23)

- **Plain assignment warning (`W-CAPTURED-WRITE`) landed on `release/1.0.0`:**
  - Pure-Simple frontend (`4f5664b395b`): `src/compiler/10.frontend/core/capture_write_check.spl:120-123` (`kind == 3`).
  - Pure-Simple HIR lowering (`4f5664b395b`): `src/compiler/20.hir/hir_lowering/statements.spl:1086-1097`.
  - Rust seed (`18b1850bb79`): `src/compiler_rust/parser/src/capture_write_check.rs:92-97` (unit test `colon_block_write_to_enclosing_local_only_warns` at line 539).
- **Verified (`linux_aarch64`, `source_sha=5aeb45ab66e`):**
  - `test/01_unit/compiler/20.hir/closure_captured_write_spec.spl`: 14/14 PASS (includes colon-block `W-CAPTURED-WRITE` assertions).
  - Pre-`18b1850bb79` cached tip seed binary (`e834f73b619`) still printed `n=1 xs=1,1 d=2 p=1 c=9` with no warning on the reproducer above.
- **Follow-up (deferred past Carbon pack serialization):**
  - Parse-level `W-CAPTURE-MUTATION` for mutating method calls (e.g. `xs.push(2)`) inside a colon block is not yet emitted: `cw_note_method_call` (`capture_write_check.spl:142-146`) checks `cw_lookup(r.s_val) == 2` rather than `3`, and `capture_write_check.rs:440` checks `is_captured_local(name) == Some(true)` rather than `is_outside_colon_block`. Pure-Simple HIR lowering already covers these in colon blocks.
- **Status update (2026-12-27, Wave 2C-8):**
  - Rust seed parse-level twin (`src/compiler_rust/parser/src/capture_write_check.rs`, `source_sha=2fcf927a2e7766c14eada42126cab653be38adfe`) now emits `W-CAPTURE-MUTATION` for mutating method calls (`xs.push(...)`, etc.) and `W-CAPTURED-WRITE` for peeled indexed writes (`xs[0] = 7`, `d["k"] = 2`) on enclosing locals inside colon blocks, matching `capture_write_check.spl` while keeping class fields (`c.x`, `c.xs[0]`), own colon-block locals, and module globals silent.
  - Verified on rebuilt release seed (`d58be0c5c02cb036fd88553e7cf468568353ee309e307e83a5fb6d1967296b78`): `simple-parser capture_write_check` 26/26 PASS, `test/01_unit/bugs/seed_colon_block_capture_warnings_spec.spl` 1/1 PASS (interpreter + JIT), `colon_block_capture_mutation_spec.spl` 3/3 PASS (interpreter + JIT), `closure_captured_write_spec.spl` 14/14 PASS (interpreter + JIT).
- **Blockers before closing:** rebuilt Stage-2 binary and repo-wide colon-block site migration to class object fields before promoting the warning to a hard error.
