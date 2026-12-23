# The in-process LLVM route of `compile` defines `main` twice

Status: open, P2. Found 2026-12-23 (linux_aarch64). Every program fails, but only with `--layout-optimize`.

## Reproducer

`SIMPLE_LIB=src <Stage 2> compile test/fixtures/repro/vpclean_l3/stage2_struct_push.spl --format=native --backend=llvm --layout-optimize -o out`

Expected: rc 0, and the program prints `a`. `native-build --backend llvm` with the same Stage 2 does that.
Observed with Stage 2 `12300caf1aed` (source `eefba6a212f`): rc 1.

```
llc failed (exit 1):
module.ll:592:12: error: invalid redefinition of function '__simple_main'
  592 | define i64 @__simple_main() nounwind align 4096 {
```

The start of both definitions, from the module that llc refused:

```
line 555:
define i64 @__simple_main() nounwind align 4096 {
bb0:
  %l0 = call ptr @rt_array_new(i64 0)
  %l1 = getelementptr i8, ptr %l0, i64 0  ; copy
  %t0 = getelementptr inbounds [2 x i8], ptr @.str.0, i64 0, i64 0  ; text literal bytes
  %t1 = call i64 @rt_string_new_literal(ptr %t0, i64 1)

line 592:
define i64 @__simple_main() nounwind align 4096 {
bb0:
  %l0 = call ptr @rt_array_new(i64 0)
  %l1 = getelementptr i8, ptr %l0, i64 0  ; copy
  %t17 = getelementptr inbounds [2 x i8], ptr @.str.1, i64 0, i64 0  ; text literal bytes
  %t18 = call i64 @rt_string_new_literal(ptr %t17, i64 1)
```

Only the numbers of temporaries and string constants differ in these lines. The source has one `main`.

## Cause (2026-12-23)

`layout_optimize_module` (`src/compiler/70.backend/backend/native/layout_solver.spl`) copied `module.functions` and wrote
each function back under `f.symbol`. A compiler built by the Rust seed keys a `SymbolId` by address
(`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`), so each function got a second entry. Not only `main` is
doubled. A program with only `main` fails with `--layout-optimize` and passes with `--coverage`, on the same in-process route.

The pass now starts from an empty map. Native check of the shape: `test/fixtures/repro/bugclose_c1/layout_rebuild_key.spl`,
built by the seed, prints `into empty 1` and `into copy 2`. An interpreted spec compares by value and cannot show the fault.
Open until a Stage 2 built from the change passes the reproducer.
