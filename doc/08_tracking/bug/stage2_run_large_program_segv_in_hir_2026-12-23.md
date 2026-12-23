# Stage 2 `run` of a large program ends with SIGSEGV during HIR lowering

- Status: open
- Severity: P2
- Found by: lane l3, 2026-12-23, linux_aarch64

## Reproduce

    <stage2> run src/app/check/main.spl hi.spl

`hi.spl` is `fn main():` with one `print("hi")`. Stage 2: sha256
`12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`, built from `eefba6a212f`.

## Observed

| run | input | exit | last module in the log |
|---|---|---|---|
| 1 | two-module program | 139 after 1079 s | `lib.env.types`, 375 of 440 done |
| 2 | `hi.spl` | 139 after 1121 s | `lib.nogc_async_mut.env.utilities`, 270 of 441 done |

The checked program is not reached: the crash comes while Stage 2 lowers the
`check` program itself. The seed runs the same program to its end.

## Not known

The cause. No stack was taken and no core was kept. The host was loaded, so the
times say nothing about speed. Lane l6 saw exit 139 in the same phase once, with
`interpreter_run_abi_owner_and_coverage_prevention_spec`; it may be another fault.
