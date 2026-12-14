# `simple run` cannot interpret a program that imports the compiler frontend (native CLI, Windows)

Status: FIXED on `release/1.0.0` (root causes fixed by `c301d0a80f3`; diagnostics + regression specs completed 2026-12-11 by `kimi-win-rel100-sub1-lane4`). Pure-Simple native CLI rebuild not run on this Windows host.
Found: 2026-11-23, unit_range_cast_native_execution_blocked Lane 9 follow-up (worktree dz1)
Binary: `C:/dev/wt/dz1/build/dz1/cli_main.exe`, the pure-Simple native CLI built from release/1.0.0 plus #11012 (sha256 `9b6c75f516cc648b923dfb88f6a65ccf83e6bf018e9f31323e47d50f6c2dd231`). The older nv2 CLI (`ea78bedd…`) shows the same `binary operator not implemented`.
Env: llvm-mingw UCRT `bin` first on PATH. Each run compiles about 645 modules before interpreting, which takes about 13 minutes.

## Repro (each file under `src/app/<dir>/`, run with `cli_main.exe run <file>`)

m6, which fails with `Interpret error in app.<dir>.m6: binary operator not implemented` (rc 1, prints nothing, not even `parsed`):

    use compiler.common.config.{Logger}
    use compiler.frontend.frontend.{parse_full_frontend}
    use compiler.hir.hir_lowering.types.{HirLowering}
    use compiler.hir.hir_lowering.items.*

    fn main():
        val src = "unit Dist: i64 as dd\n\nfn ratio(a: Dist, b: Dist) -> i64:\n    a / b\n"
        val module = parse_full_frontend(src, "p.spl", "p.spl", Logger(level: 0))
        print "parsed"
        var hir_lowering = HirLowering.with_filename("p.spl")
        val hir = hir_lowering.lower_module(module)
        print "hir"

m5 is the same without the two `hir_lowering` imports and the HIR lines. It fails earlier, with `unresolved method call: len (receiver kind nil) at src/lib/nogc_sync_mut/sffi/runtime.spl:168:15`. That is `xxh3_128_text`, where `hex.len()` is called on the result of the extern `rt_xxh3_128_text(data)`, which came back nil in the interpreter. This looks like the unbacked-extern-returns-nil class (`unregistered_extern_silent_nil_2026-08-01.md`).

The full MIR-dump probe (the m6 imports plus `compiler.mir.*` and `MirLowering`) gives the same `binary operator not implemented`.

## Controls (same binary)
- Plain structs, loops and text `+` work. `m1` prints `HIR_ERROR:x` with rc 0, and `m3` (an extern declaration plus text concatenation) returns rc 0.
- `for v in d.values()` on a dict literal fails with `unresolved method call: values (receiver kind dict)`. This is a separate interpreter gap, recorded here and not investigated.

## Notes
- The error text comes from `src/compiler/70.backend/backend/interpreter_binop.spl:290` (the fall-through arm). The operator and operand kinds are not reported, so the message cannot be localised. A first fix is to include the op and the operand value kinds in the error.
- Workaround: run such probes as specs with the Rust seed. `C:/dev/wt/sd1-target/release/simple.exe test test/01_unit/compiler/mir/unit_div_remainder_native_spec.spl` passes 8/8.
- Infra note: with C: at 2.2 GB free, `run` failed earlier with `SCV-E-ADMISSION: snapshot-materialize-failed` / `-digest` (on a different file each time). After freeing about 3 GB it went away. That is disk exhaustion, not this bug.

## Root cause, fix and verification (2026-12-11, `kimi-win-rel100-sub1-lane4`)

### Root causes
1. **`binary operator not implemented` (m6 / MIR probe, before `parsed`):** the pure-Simple compiler backend interpreter (`src/compiler/70.backend/backend/interpreter_binop.spl`) had no arms for bitwise (`& | ^`), shift (`<< >>`), or membership (`in` / `not in`), and its fall-through printed a bare `binary operator not implemented` with no operator or operand kinds. Frontend/HIR initialization and hashing hit those missing arms immediately.
2. **`unresolved method call: len (receiver kind nil)` at `runtime.spl:168` (m5):** the extern `rt_xxh3_128_text(data)` had no interpreter binding and silently returned `nil`, so `xxh3_128_text` called `.len()` on `nil` (`unregistered_extern_silent_nil` class).
3. **`unresolved method call: values (receiver kind dict)`:** `Value.Dict` method dispatch in `src/compiler/70.backend/backend/interpreter_control.spl` handled `keys` but not `values`.

### What changed
- Commit `c301d0a80f3` (already on `release/1.0.0`) added `eval_int_bitwise` (`& | ^ << >>`, mod-64 shifts, signed vs unsigned `>>`), `eval_membership` (`in` / `not in` over text, arrays, dicts), the `rt_xxh3_128_text` interpreter ABI binding backed by the pure-Simple `xxh3_128_hex(text_to_utf8_bytes(s))` oracle (`interpreter_run_abi.spl`), `Value.Dict` `.values()` (`interpreter_control.spl`), and op-disc/operand-kind reporting in the binop fall-through.
- This lane completes the diagnostics and regression coverage:
  - `src/compiler/70.backend/backend/interpreter_binop.spl`: private `interp_binop_name(op)` names the operator symbol/variant (e.g. `@ (MatMul)`), so the fall-through now reports `op=<disc> (<symbol>) left=<kind> right=<kind> at <file>:<line>:<col>`.
  - `test/01_unit/compiler/backend/interpreter_binop_bitwise_spec.spl`: strengthened the unsupported-binop diagnostic test to assert the operator name/symbol and `left=i64` / `right=text` kinds.
  - `test/01_unit/compiler/backend/native_interpreter_gaps_spec.spl`: added 4 end-to-end (`parse_full_frontend` -> `HirLowering` -> `InterpreterBackendImpl.interpret_hir_module`) regression tests:
    1. Exact `Dist / Dist` (`ratio(10 as Dist, 2 as Dist) == 5`) and `Dist / i64` (`half(20 as Dist, 4) == 5 as Dist`).
    2. Zero unit divisor (`ratio(10 as Dist, 0 as Dist)`) reports `division by zero`.
    3. `d.values()` and `for v in d.values()` on a dict literal (`sum * 10 + d.values().len() == 63`).
    4. `rt_xxh3_128_text("abc")` returns `"06b05ab6733a618578af5f94892f3950"` (the exact oracle pinned in `supplied_source_cache_key_spec.spl`), not `nil`.

### Verification receipts (seed `15adcb8142f`, `--mode=interpreter --clean`)
- `interpreter_binop_bitwise_spec.spl`: **11 total, 11 passed, 0 failed** (bitwise/shift, `in`/`not in`, operator + operand-kind diagnostic, `rt_xxh3_128_text` ABI, `rt_bytes_to_text`).
- `native_interpreter_gaps_spec.spl`: **64 total, 61 passed, 3 failed** — all 4 new Bug 3 tests pass. The 3 failures are pre-existing Windows/host issues in untouched tests:
  - `binds the rt_secure_temp_dir slot pair and make`: returns `C:/tmp\gap-std-...` instead of `/tmp/gap-std-...` (Windows temp path spelling).
  - `binds rt_process_is_running and rt_process_kill`: `int:11` vs `int:111` (`rt_process_is_running(999999999)` on Windows).
  - `resolves methods on module-level class instances via their class name`: `err: no such field: value` on `GLOBAL_BOX.bump(5)` (module-level class init on the seed).

### Known separate limitation (not changed in this lane)
- `InterpreterBackendImpl` erases `unit` wrappers to `Value.Int` and `NamedVar` HIR operands carry `has_type_ = false`, so an **inexact** `Dist / Dist` (e.g. `11 as Dist / 2 as Dist`) truncates to `5` instead of raising `SPL-UNIT-002` (`unit_value_binop` is only wired into the retired AST interpreter, and `EvalContext` keeps no variable-type map). Exact unit division and zero-divisor errors behave as specified above; adding unit-type tracking to the compiler backend interpreter is a separate design task.
