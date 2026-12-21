# Test runner exports interpreter mode to child processes; a child `simple run --mode=jit` runs as the interpreter

- **Filed-on:** 2026-12-01
- **Area:** test runner / seed driver, seed `f43f68c218e`
- **Priority:** P1 (specs that claim to guard a JIT defect do not exercise the JIT)
- **Status:** CLOSED (P1) — verified on `linux_aarch64` tip Rust seed in Wave F Lane F1 (2026-12-21); see `doc/08_tracking/evidence/wave_f1_seed_rt_vp_2026-12-21.md`.

## Symptom

A spec that starts a child `simple run <probe> --mode=jit` with
`process_run_timeout` gets a child that behaves as the interpreter. The child
inherits `SIMPLE_EXECUTION_MODE=interpret` and `SIMPLE_RUNTIME_MODE=interpreter`
from the runner, and `SIMPLE_EXECUTION_MODE=interpret` wins over the
`--mode=jit` argument.

## Evidence

Probe (the engine discriminator is the aliasing defect of
`jit_if_expression_array_aliases_source_2026-12-01.md`, filed with PR #13385:
`xs_len=3` on the JIT, `xs_len=2` on the interpreter):

```simple
use std.io_runtime.{env_get}

fn main():
    var xs: [i64] = [1, 2]
    var zs: [i64] = [5]
    var m: [i64] = if xs.len() > 0: xs else: zs
    m.push(9)
    val em = env_get("SIMPLE_EXECUTION_MODE") ?? "<unset>"
    val rm = env_get("SIMPLE_RUNTIME_MODE") ?? "<unset>"
    print "CHILD xs_len={xs.len()} SIMPLE_EXECUTION_MODE={em} SIMPLE_RUNTIME_MODE={rm}"
```

From a spec under `simple test`, seed `f43f68c218e` (56,124,544 bytes,
2026-11-27), `SIMPLE_BINARY` set to that seed:

| Child started as | Child output |
|---|---|
| `process_run_timeout(bin, ["run", probe, "--mode=jit"], ...)` | `xs_len=2 SIMPLE_EXECUTION_MODE=interpret SIMPLE_RUNTIME_MODE=interpreter` |
| `process_run_timeout("/usr/bin/env", ["-u", "SIMPLE_EXECUTION_MODE", "-u", "SIMPLE_RUNTIME_MODE", bin, "run", probe, "--mode=jit"], ...)` | `xs_len=3`, both variables empty |

From a shell, same seed, `simple run probe --mode=jit`:

| Environment | Child output |
|---|---|
| neither variable | `xs_len=3` |
| `SIMPLE_EXECUTION_MODE=interpret` | `xs_len=2` |
| `SIMPLE_RUNTIME_MODE=interpreter` | `xs_len=3` |

So `SIMPLE_EXECUTION_MODE` alone is enough to override `--mode=jit`;
`SIMPLE_RUNTIME_MODE` alone is not.

The engine is inferred from `xs_len`, not read from an engine receipt.

## Affected specs

`test/01_unit/compiler/interpreter/same_name_class_block_scoped_import_jit_spec.spl`
starts its child with exactly the first call shape above (lines 83-84:
`process_run_timeout(bin, ["run", probe, "--mode=jit"], 300000)`) and does not
clear either variable. Confirmed for that call shape: a child started that way
from the runner on this seed behaves as the interpreter. The spec guards a JIT
SEGV, so on this seed it passes without reaching the JIT. Its own probe was
not instrumented; the confirmation is by identical call shape.

Other specs that pass `"--mode=jit"` to a child and do not mention
`SIMPLE_EXECUTION_MODE` (not checked individually):

- `test/01_unit/compiler/70.backend/build_signature_nil_fields_fail_closed_spec.spl`
- `test/01_unit/compiler/mir/returned_array_len_zero_native_spec.spl`
- `test/01_unit/app/cli/worker_hir_profile_v1_spec.spl`
- `test/01_unit/lib/test_runner/args_parsing_spec.spl`

`test/01_unit/lib/js/js_string_concat_jit_alias_spec.spl` (PR #13385) clears
both variables through `/usr/bin/env -u`, which makes it POSIX only.

## Where the variables are set (candidates, not traced)

- `src/compiler_rust/driver/src/main.rs:1619` and
  `src/compiler_rust/common/src/engine_receipt.rs:303` set
  `SIMPLE_EXECUTION_MODE=interpret` in the process environment.
- `src/app/test_runner_new/test_runner_single.spl:1645` sets
  `SIMPLE_RUNTIME_MODE=interpreter`; `src/app/cli/_CliMain/main_and_help.spl:123`
  sets `SIMPLE_EXECUTION_MODE=interpret`.

Which of these runs on the seed's `simple test` path was not traced.

## Not known

- Whether the self-hosted binary behaves the same.
- Whether `simple test <spec> --mode=jit` is meant to be the JIT lane; on this
  seed it fails with `JIT mode is not wired for target: host` (reported in the
  review of PR #13385, not re-run here).

## Options

- An explicit `--mode` argument wins over an inherited `SIMPLE_EXECUTION_MODE`.
- The runner does not export its own mode to children, or exports it under a
  name the child's `run` does not read.
- A `process_run` variant that takes an environment, so specs need no
  `/usr/bin/env`.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/lib/test_runner/test_runner_child_jit_mode_spec.spl`: `FAIL` (`rc=1`, `136.93s`, `Interpret error: invalid operands for <=`).
- `test/01_unit/lib/test_runner/args_parsing_spec.spl`: `FAIL` (`rc=1`, `152.62s`, `Interpret error: unresolved method call: char_code_at (receiver kind text) at src/app/test_runner/nogc_sync_mut/test_runner_args.spl:989:41`).
- `test/01_unit/app/cli/worker_hir_profile_v1_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.80s`).
- `test/01_unit/lib/js/js_string_concat_jit_alias_spec.spl`: `FAIL` (`rc=1`, `136.76s`, `Interpret error: invalid operands for <=`).
- `test/01_unit/compiler/70.backend/build_signature_nil_fields_fail_closed_spec.spl`: `FAIL` (`rc=1`, `145.80s`, `Interpret error: unresolved method call: is_none (receiver kind nil) at src/lib/nogc_sync_mut/sffi/path_absolute.spl:22:8`).
- `test/01_unit/compiler/interpreter/same_name_class_block_scoped_import_jit_spec.spl`: `FAIL` (`rc=1`, `148.08s`, `Interpret error: unresolved method call: is_none (receiver kind nil) at src/lib/nogc_sync_mut/sffi/path_absolute.spl:22:8`).
- `test/01_unit/compiler/mir/returned_array_len_zero_native_spec.spl`: `FAIL` (`rc=1`, `138.74s`, `Interpret error: indexing requires an array`).
- **Reason kept `verification_pending`:** 6 specs fail and 1 times out on Stage-4 Windows `simple.exe run`, and `--mode=jit` override verification on rebuilt seed/binary remains pending.

## 2026-12-21 Verification & Closure (`wave-f1-seed-rt-vp`, `linux_aarch64`)

- **Verdict:** `CLOSED (P1)` (`fixed`, `common` / `reviewed` under §9 `allowed_common_global`) on `release/1.0.0` @ `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`.
- **Seed binary:** `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`).
- **Phase 0 Cargo:** `cargo test -p simple-driver --lib run_mode_tests` -> `5/5 PASS` (`0.00s`).
- **Specs:**
  - `test/01_unit/lib/test_runner/test_runner_child_jit_mode_spec.spl`: `2/2 PASS` (`RC=0`, runner scrubs `SIMPLE_EXECUTION_MODE` and `SIMPLE_RUNTIME_MODE`, `rm=[]`).
  - `test/01_unit/lib/test_runner/args_parsing_spec.spl`: `27/27 PASS` (`RC=0`).
- **Live CLI `--mode=jit` override probe (`SIMPLE_ENGINE_RECEIPT=1`):**
  - Clean env `--mode=interpret`: `CHILD SIMPLE_EXECUTION_MODE=interpret SIMPLE_RUNTIME_MODE=` / `[engine-receipt] engine=interpreter requested=interpret demoted=no reason=-` (`RC=0`).
  - Inherited `SIMPLE_EXECUTION_MODE=interpret SIMPLE_RUNTIME_MODE=interpreter` + explicit `--mode=jit`: `CHILD SIMPLE_EXECUTION_MODE=jit SIMPLE_RUNTIME_MODE=interpreter` / `[engine-receipt] engine=cranelift-jit requested=jit demoted=no reason=-` (`RC=0`).
- **CU-015 close evidence:** `reproducer=test/01_unit/lib/test_runner/test_runner_child_jit_mode_spec.spl`, `prevention=test/01_unit/lib/test_runner/args_parsing_spec.spl`.
- **Evidence doc:** `doc/08_tracking/evidence/wave_f1_seed_rt_vp_2026-12-21.md`.
- Note: the prior 2026-12-18 Windows Stage-4 interpreter hold remains recorded above as an independent Stage-4 interpreter release qualification item.
