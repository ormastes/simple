# Seed JIT: `s{...}` / `Set.from` without an explicit `Set` import fails GlobalLoad, demotes to interpreter

- **Id:** jit_set_literal_global_load_unresolved_2026-12-06
- **Severity:** P3 (perf/parity, fail-safe) — behavior is correct because the
  engine demotes to the interpreter; the JIT lane just cannot compile it.
- **Status:** CLOSED (P3)
- **Found:** 2026-12-06, lane p3-k1, while closing
  `set_literal_s_brace_unparsed_2026-09-06`.
- **Component:** Rust seed Cranelift JIT (global/import resolution for the
  parse-time `Set.from` lowering)

## Repro

```
fn main():
    val s = s{1, 2, 3}
    print("len = {s.len()}")
```

No `use ...Set` import. On seed `simple-local-20261202-carbon.exe` (Windows):

- Parse: OK (the 2026-11-09 `SetLitStart` production).
- JIT: `[CODEGEN BODY] Function 'main' body compilation failed: GlobalLoad:
  unresolved identifier 'Set' (not a global, function, const-data name, or
  import)` → `engine-demotion reason=jit-compile-error` → interpreter
  fallback runs the file correctly, rc=0.
- The interpreter resolves the lowered `Set.from([...])` without the import
  (prelude); the JIT's GlobalLoad resolution does not.

With an explicit `use std.nogc_sync_mut.src.set.{Set}` both lanes work
(`test/03_system/feature/usage/set_literal_spec.spl` 13/13, `outcome=OK`).

## Why it matters

Any `s{...}` user who relies on the same import-free resolution the
interpreter allows silently loses the JIT lane (compile cost + demotion
noise on every run). Either the JIT should resolve the prelude `Set` the
way the interpreter does, or the parse-time lowering should emit a
fully-qualified `Set.from` reference that both lanes resolve identically.

## Next action

Rust seed lane: align JIT GlobalLoad resolution for prelude names with the
interpreter (or qualify the lowering). Needs cargo seed rebuild — out of
scope for pure-Simple lanes.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8`):
  - `test/03_system/feature/usage/set_literal_spec.spl --mode=interpreter` (with explicit `Set` import) -> `13 total, 13 passed, 0 failed`.
  - Minimal `s{1, 2, 3}` without explicit `Set` import fails Cranelift JIT `GlobalLoad: unresolved identifier 'Set'`, demotes to interpreter, and errors `variable 'Set' not found` (`rc=1`).
- Blocked on Rust seed rebuild; status stays `open`.

## Update 2026-12-08 (Rust seed fix, wait-verify)

- Fixed in `src/compiler_rust/compiler/src/pipeline/module_loader.rs`, `src/compiler_rust/compiler/src/pipeline/execution.rs`, and `src/compiler_rust/driver/src/exec_core.rs`: automatically inject/flatten `std.nogc_sync_mut.src.set.{Set}` when a module references `s{...}` / `Set` without declaring or importing `Set`.
- Verified `cargo test -p simple-compiler --test jit_set_literal_auto_import` (`4 passed; 0 failed`), `--lib pipeline::module_loader::tests` (`58 passed; 0 failed; 1 ignored`), and `--lib pipeline::execution` (`21 passed; 0 failed`), plus `cargo check -p simple-driver`.
- Status set to `wait-verify` awaiting Rust seed rebuild.

## Update 2026-12-21 (Wave H2, `linux_aarch64`)

- Verified on `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`) at `0c85b401ff89d60236981a5f0caab5b2d4fdec65`:
  - Strict Cranelift JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): `s{1, 2, 3}` (`len=3`, `has2=true`, `has9=false`, `RC=0`) and `Set.from([10, 20, 30])` (`len=3`, `has20=true`, `RC=0`) run without explicit `Set` import, `GlobalLoad` error, or interpreter demotion.
  - `test/03_system/feature/usage/set_literal_spec.spl --mode=interpreter` -> `13 total, 13 passed, 0 failed` (`RC=0`).
  - Added CU-015 probe spec `test/01_unit/compiler/jit/jit_set_literal_auto_import_spec.spl` -> `2 total, 2 passed, 0 failed` (`RC=0`).
- Status: CLOSED (P3). Evidence: `doc/08_tracking/evidence/wave_h2_p3_seed_jit_vp_2026-12-21.md`.
