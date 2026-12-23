# Hosted native builds run without the LLVM IR passes

**Bug ID:** `native_build_leaves_llvm_ir_passes_off_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/compiler/70.backend/backend/llvm_backend_tools.spl`
**Reproducible by:** measurement only, see below
**Shard:** `doc/08_tracking/bug/db/native_build_leaves_llvm_ir_passes_off_2026-12-23.sdn`

## Description

`llvm_clang_object_args` passes `-Xclang -disable-llvm-passes` unless `optimize_ir` is set. A renderer
built with the defaults is therefore generated from unoptimized IR.

## Evidence

Windows, rc.71, IR of 670 of 673 modules compiled again with the passes on (`-O2`), 1440 x 920, before the
gradient cache, 3 runs, middle value, second frame: 4.57 -> 4.12 s, 2.56 -> 2.43 s, 4.88 -> 4.53 s;
pictures equal on three pages.

## Open

`bootstrap_debug_spy_and_release_perf_2026-12-02.md` describes the same switch for debug and release builds of
the compiler. The passes touch all code: more pages and the full specs must be compared first. The compiler's own option
for it has not been tried; SimpleOS builds were not examined.
