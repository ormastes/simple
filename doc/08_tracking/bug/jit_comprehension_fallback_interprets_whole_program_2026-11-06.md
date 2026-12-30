# JIT `run`: any program importing a comprehension runs fully interpreted (perf)

- **Date:** 2026-11-06
- **Status:** FIXED (P2) — 2026-12-22 (`lane-vp-3`, `linux_aarch64`, `205bda09dc5ef79bfad6f29845e0e35584c1748b`): verified on rebuilt `bin/local/simple` (`380c1296513a66266a61d2ea6f57e28aea4a4a12`) across `dict_comprehension_repro_spec.spl` (2/2), `dict_comprehension_prevention_spec.spl` (2/2), `jit_list_comprehension_spec.spl` (3/3), `comprehension_eval_order_and_shadow_spec.spl` (5/5), live strict-JIT `DictComprehension` (`SIMPLE_JIT_STRICT=1`, `jit=true`), and `jit_dict_comprehension_import_spec.spl` (2/2) (`doc/08_tracking/evidence/lane_vp3_jit_interp_runtime_closures_2026-12-22.md`).
- **Severity:** P2 (perf)
- **Area:** `src/compiler_rust/driver/src/exec_core.rs` `run_file_jit`; HIR lowering of comprehensions

## Defect

The JIT `run` lane used to lower comprehensions to nil, which was wrong. d0996c76b7a added
`FallbackReason::Comprehension`, which makes the program fall back to the interpreter.
`run_file_jit` checks the program after `load_module_with_imports` has merged every imported
file (`exec_core.rs:~1173`). So any program that imports a comprehension, even transitively,
runs fully interpreted.

## Reach

27 files in `src/` contain comprehensions. In `src/lib` only three are hot: the skia modules
`skia/backend/cpu/backend.spl:31`, `skia/entity/image.spl:59` and
`skia/bridge/engine2d_bridge.spl:103,114`.

## Fix direction

Desugar comprehensions to a for-loop with push before HIR lowering (about 60 lines). This
restores JIT for all importers. As a stopgap, rewrite the 4 skia sites as plain fill loops.

## Resolution (2026-11-06)

- **Status:** fixed for list comprehensions. `Expr::ListComprehension` is desugared in HIR
  lowering (`hir/lower/expr/control.rs` `lower_list_comprehension`, dispatched from
  `hir/lower/expr/mod.rs`) into
  `do: var __comp_N = []; for pat in iter: [if cond:] __comp_N.push(expr); __comp_N`.
  The loop pattern lives in the `for` scope (no leak); nested comprehensions get unique
  temporaries from a global counter. The AST node has a single `for` clause, so multiple
  `for` clauses do not exist; nesting is covered through nested comprehension exprs.
- `compilability.rs` no longer emits `FallbackReason::Comprehension` for list comprehensions.
  It is kept for `DictComprehension` only (no desugar; still interpreter-only).
- Evidence: probe with filter, nested, imported-module fn, tuple pattern, string iterable and a
  1M-element comprehension runs under `SIMPLE_JIT_STRICT=1` (previously hard error) with
  output identical to the interpreter. 1M comprehension: 0.97 s / 2.6 GB RSS (interpreter)
  -> 0.05 s / 57 MB (JIT).
- Note: the interpreter evaluates all filter conditions before any element expression; the
  desugar interleaves cond/expr per element (identical for pure code).

## Resolution (2026-12-08 ARM64 — DictComprehension)

- **Fix:** Desugared `Expr::DictComprehension` in HIR lowering (`lower_dict_comprehension` in `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`, dispatched from `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`) into `do: var __dict_comp_N = {}; for pat in iter: [if cond:] __dict_comp_N[k] = v; __dict_comp_N`, matching `lower_list_comprehension`.
- Removed `FallbackReason::Comprehension` from `Expr::DictComprehension` in `src/compiler_rust/compiler/src/compilability.rs` and updated `src/compiler_rust/compiler/src/hir/lower/tests/lenient_global_diag_tests.rs`.
- **Verification:**
  - `cargo test -p simple-compiler --test jit_dict_comprehension_and_leaf_match_elision`: 4/4 PASS (confirms `analyze_module(..., CompilabilityMode::HybridJit)` emits no `FallbackReason::Comprehension` and filtered int/text dict comprehensions + eval order + loop-var shadowing run in JIT).
  - `test/01_unit/language/jit_list_comprehension_spec.spl`: 2/2 PASS (`--mode=interpreter`).
  - `test/01_unit/language/comprehension_eval_order_and_shadow_spec.spl`: 5/5 PASS (`--mode=interpreter`).
  - `test/01_unit/language/dict_comprehension_repro_spec.spl`: 2/2 PASS (`--mode=interpreter`).
  - `test/01_unit/language/dict_comprehension_prevention_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- **Pending:** Rebuild `bin/local/simple` from `src/compiler_rust` to verify `DictComprehension` end-to-end under `SIMPLE_JIT_STRICT=1` (note: stage2 pure-Simple `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl:1735` still rejects non-List comprehensions).

## 2026-12-22 verification (linux_x86_64)

Independent x86_64 confirmation of the closure above. Behaviour under SIMPLE_JIT_STRICT=1: dict_comprehension_repro_spec.spl 2/2, and a three-file probe whose main imports a module with a dict comprehension that imports a module with a list comprehension prints jit=true total=18 (--mode=interpreter prints jit=false total=18). jit_list_comprehension_spec.spl 3/3 and jit_dict_comprehension_import_spec.spl 2/2 PASS; their child programs must report backend=jit. dict_comprehension_prevention_spec.spl 2/2 PASS only searches Rust source text, so it is not evidence that a comprehension ran on the JIT.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
