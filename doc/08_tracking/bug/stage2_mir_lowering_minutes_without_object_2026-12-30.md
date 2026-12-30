# Stage 2: minutes in MIR lowering without an object

Status: cause found, repaired by #22462 (8ac64f75ae159). Still to be shown:
`electron_entry.spl` built by a compiler that contains the repair.

In: 5a0b92b5808 (2026-12-30, the warning W-UNIT-VALUE-USED) up to #22462, so
rc.90 and Stage 2 builds of that day. Not in rc.87. The same fault crashed
rc.90: `native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30`.

## Cause

`_mir_value_call_keys_v1` and `_mir_value_call_places_v1` in
`src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl` are a small stack
in module variables. It was shortened with a slice. The slice is a new list,
made in the temporary memory scope of the module, and is freed when that scope
ends. The variable then points to freed memory, and `unit_value_settle_v1`
searches as many entries as the word there says: 1,076,417,104 in a live worker.
So it is slow, not endless.

`pop()` shortens the list in place, and the variable keeps the list it got at
program start. `push` changes the same list; a larger buffer comes from the
plain allocator and does not belong to the scope.

## Measured

Builder: Stage 2 of 2026-12-30, 16:45 (sha256 `2b9086028a33...`), aarch64
Linux, 20 cores, load 50 to 67. Each build ran alone in its own cache folder;
the last one ran twice in the same folder, one after the other.

| Program | Modules | CPU of the worker | Result |
|---|---|---|---|
| one file with four functions | 1 | not read | built in 55 s |
| a program that imports only `lib.common.path_pure` | not read | not read | built in 48 s |
| `src/app/cli/electron_entry.spl` | 151 | over 6 min | no object, stopped |
| a program with the whole MIR lowering | 783 | over 5 min | no object, stopped |

- At least 19 stack samples of the third, 20 s apart, contain
  `unit_value_settle_v1`.
- rc.87 lowered 128 of the 151 modules in its first 5 minutes; the build was not
  run to its end.
- A program that pushes 3, 40, 5, 900 and 2 entries in five scopes is right with
  `pop()`, also with freed memory overwritten (`MALLOC_PERTURB_=165`). With the
  slice it stops after the first scope with "rejected invalid array handle".

An earlier version of this record gave 884 s for `path_pure`. Two builds shared
one cache folder there by mistake, so that is no measurement of one build.
