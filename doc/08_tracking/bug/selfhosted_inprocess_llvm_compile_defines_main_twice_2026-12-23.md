# The in-process LLVM route of `compile` defines `main` twice

Status: VERIFICATION PENDING, P2. Found 2026-12-23 (linux_aarch64). Fixed in `src/compiler/70.backend/backend/native/layout_solver.spl` (`layout_optimize_module`); pending rebuilt Stage 2 verification. The severity rests on one program; if every program with a `main` fails, it is P1.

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

## Not known

Which step adds the second definition, whether a program without a struct fails too, and whether the route fails without
`--layout-optimize`. Plain `--backend=llvm` does not reach this route (`stage2_compile_llvm_fails_with_empty_error_2026-12-23`).
