# Seed interpreter skips `defer` when an Err propagates by `?` (2026-11-30)

Status: FIXED (2026-12-18) — Seed interpreter `block_exec.rs` unwind/defer fix verified in Rust cargo tests (22/22) and rebuilt Windows x86_64 Rust seed SSpecs (`defer_question_mark_repro_spec.spl` 1/1, `defer_question_mark_prevention_spec.spl` 1/1). (Found while adding a nesting counter to the web JS engine.)

## Symptom

On seed `f43f68c218e`, under `simple test`:

```
class Ctr:
    depth: i64

    me inner(n: i64) -> Result<i64, text>:
        self.depth = self.depth + 1
        defer self.depth = self.depth - 1
        if n == 99:
            return Err("boom")
        if n <= 0:
            return Ok(0)
        val r = self.inner(n - 1)?
        Ok(r + 1)
```

- `inner(5)`: `depth` is back to 0 afterwards. The defer ran on every `return` and on the tail
  expression.
- `inner(102)`: `depth` is left at 3. The frame that returns `Err("boom")` ran its defer, but the
  three frames that propagated the Err with `?` did not.

## Second symptom: wrong scope

The JS engine first used `defer self.js_nesting = self.js_nesting - 2` in
`eval_expression`. Under `simple test`, `test/01_unit/lib/js/js_native_confinement_spec.spl`
then went from 6/6 to 4/6. Both failing examples reported
`semantic: test/01_unit/lib/js/js_native_confinement_spec.spl:39:31: variable `self` not found`.
That spec has no `self` at all; replacing the defers with explicit decrements made both
examples pass again. The defer body appears to run in the caller's scope on an unwind path.

## Impact

`defer` cannot be trusted for cleanup on an error path. The JS engine
(`src/lib/nogc_sync_mut/js/engine/`) no longer uses `defer` for its `js_nesting`
counter. Every return passes through `_nest_out`, which decrements explicitly.
An Err that propagates by `?` still skips the decrement, so `execute()` resets the
counter and `call_stack` at the start of every script. A script that ends in Err is
aborted anyway, so the next script starts clean.

## Expected

A `?` early return runs the frame's `defer` blocks, the same as an explicit
`return`.

## 2026-12-08 ARM64 Linux verification (A2-V8)

- **Status:** `wait-verify`
- Executed against deployed Rust seed `bin/local/simple` (`f900ca27a82`, built 2026-12-05 prior to 2026-12-07 `block_exec.rs` fix):
  - `test/01_unit/compiler/interpreter/defer_question_mark_repro_spec.spl` (`--mode=interpreter`): 0/1 FAIL (`expected 3 to equal 0`)
  - `test/01_unit/compiler/interpreter/defer_question_mark_prevention_spec.spl` (`--mode=interpreter`): 0/1 FAIL
- Still awaiting deployed Rust seed rebuild and spec re-verification.

## 2026-12-18 Windows x86_64 Rust seed verification & close (lane-5)

- **Status:** `FIXED`
- **Source SHA:** `16f1570a2343be32a3560430098a8300d15b1d64`
- **Rust tests:** `cargo test -p simple-compiler --test interpreter_coverage_line` — 22 passed, 0 failed (`CC=clang-cl`, `CXX=clang-cl`).
- **Rebuilt Rust seed SSpecs (`--mode=interpreter`):**
  - `test/01_unit/compiler/interpreter/defer_question_mark_repro_spec.spl`: 1 passed, 0 failed
  - `test/01_unit/compiler/interpreter/defer_question_mark_prevention_spec.spl`: 1 passed, 0 failed
