# A method defined twice on one type is accepted, and the later one runs

**Status:** VERIFICATION PENDING (2026-12-23): the fix is on release (`534aad67288`, `3caf1846790`); the check on a self-hosted compiler is missing. The earlier closure is withdrawn, because its only evidence came from a compiler built by a stale seed.
**Date:** 2026-12-22

Two methods of one type with the same name and the same parameter types were both accepted. The program is `test/fixtures/repro/rel100_value_gaps/duplicate_method.spl`.

| lane | result |
|---|---|
| Rust seed, the duplicate in the entry file | error: duplicate method `pick` in `impl` blocks of the same type |
| Rust seed, the duplicate in an imported module | accepted, the later definition runs |
| rc.78 `run` | accepted, prints `pick=2` |
| rc.78 `compile --format=native --backend=cranelift` | accepted, prints `pick=2` |
| rc.78 `native-build --backend llvm` | not run |

## Cause

The flat-AST bridge (`src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`) stores the methods of an impl block in a table keyed by name, so the later definition replaces the earlier one with no message. Two impl blocks of one type meet again in HIR with the same result.

## Fix

The bridge keeps, per file, the line of every method under a definition key: the type, the trait of the impl block, static or not, the name and the written parameter types (`parser_callable_definition_key_v1`, `parser_type_signature_text_v1`). A second definition under one key is a parser error:

```
line 12:5: duplicate method `pick` of `Q`: defined at line 10 and again at line 12 with the same parameter types
```

The key function takes an empty owner for a top-level function, so the same code can cover `duplicate_top_level_function_lane_divergence` once that rule is decided.

Accepted, and pinned in the spec: overloads with other parameter types, `@when` / `@else` alternatives (removed before parsing), a static and an instance method of one name, one method name in two trait impls and an inherent impl, and the same method on two types.

## Existing duplicates

- One: `src/lib/nogc_sync_mut/editor/scene_authoring.spl`, `EditorSceneDocument.to_scene_desc`, lines 215 and 514 with identical bodies. This change removes the first copy, the one that lost.
- The new check parsed 154 files: the 6 files of `src/compiler`, `src/lib` and `src/app` in which a text scan finds one type with two methods of one name, and 148 of the 160 `src/compiler` files in a part directory (`_Name/`). It reported that one duplicate and nothing else. The 12 largest part files (2,829 to 13,207 lines) did not finish parsing on the seed in the time given; in none of them does a text scan find a method name twice in one file.
- Not checked by the compiler: one type with impl blocks in different files. A text scan by type name finds 3551 same-signature methods in more than one file of `src/compiler`, `src/lib`, `src/app` and `src/os`; for 83 of them all the files are in one directory. Most are different types that share a name, so both numbers are upper bounds.

## Follow-up (2026-12-23)

- The owner in the key is the written target type and the written trait with its arguments. `impl Into<A> for Q` and `impl Into<B> for Q` are different owners, and so are two tuple types.
- The parser drops the arguments of a target such as `Box<i64>`, so two such blocks cannot be told apart. The parser marks such an impl block (`decl_mark_impl_target_concrete_v1`) and the check skips it. A duplicate inside one such block is therefore not reported.
- A `@cfg(x86)` / `@cfg(not(x86))` pair is accepted (`src/os/kernel/arch/x86_32/context.spl` has one).
- A text scan with the same key over all 21,001 `.spl` files of `src` finds that pair and nothing else. The spec has 15 cases; 15 of 15 pass.
- Limit of the parse scan above: a file with another parser error can stop early, and its `dup=0` proves nothing. The scan did not record parser errors for the 154 files.

## Not fixed

- The Rust seed still accepts a duplicate in an imported module: `find_duplicate_impl_method` runs for the entry file only (`interpreter_eval.rs`, `module_lowering/validation.rs`). The seed's message does not name the lines. A seed change needs a seed build and a scan of `test/` and `examples/`, which this change did not do.
- Overloads that differ only in parameter types are accepted, but the name-keyed table still keeps only the last of them.

## Verification

- `test/01_unit/compiler/10.frontend/duplicate_method_definition_spec.spl` on the Rust seed running `src/compiler` as source: 5 of 9 pass without the fix (the accepted cases), 9 of 9 with it.
- Pending: a self-hosted compiler built from this source refuses the reproducer with `run`, with `compile --format=native --backend=cranelift` and with `native-build --backend llvm`.
