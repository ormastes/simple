# Seed: a kernel launch does nothing in compiled code

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P2
- **Component:** Rust seed, HIR lowering of `<<<...>>>`

    use std.gc_async_mut.gpu_ops.*
    fn mark(out: [i64], tag: i64):
        print "work tag={tag}"
    fn main() -> i64:
        val out: [i64] = [0]
        mark<<<grid: 1, block: 2>>>(out, 7)
        print "after launch"
        0

| Lane (seed sha256 21c05364c248) | Output | Exit code |
|---|---|---|
| `run --mode=interpreter` | `work tag=7` twice, then `after launch` | 0 |
| `run --mode=jit` | only `after launch` | 0 |
| `run` (default) | only `after launch` | 0 |

The kernel does not run and there is no error. The interpreter had the same defect and was repaired on 2026-08-25
(`eval_kernel_launch`, record kernel_launch_nil_and_cuda_stream_externs_undefined_on_deployed_seed_2026-08-25).

## Cause

Not proven. In `src/compiler_rust/compiler/src/hir/lower` the expression `KernelLaunch` occurs only in the passes that
collect names (`control.rs`, `stmt_lowering.rs`, `function.rs`, `lambda_local_inference.rs`). No place there lowers the
launch itself.

## Repair

Lower it as the interpreter does, to `gpu_launch_emulated(grid, block, \ -> kernel(args))`, or refuse it with an
error. First step: run `test/01_unit/lib/gpu/kernel_launch_syntax_interpreter_spec.spl` with `--mode=jit`.
