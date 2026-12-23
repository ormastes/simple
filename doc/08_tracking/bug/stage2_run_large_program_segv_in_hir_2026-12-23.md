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

## Trees, memory and related rows

Run 1 started at 12:57:44 at `0bff2b40c59`, run 2 at 22:08:59 at `ca27f916dca`. The runs did not record their commit; both
were reconstructed from the run times and the branch log of lane l3. No peak RSS was recorded. The logs are kept on the
host of lane l3 in `~/.cache/vpclean-20261223/l1/`: `s2_check.log` (run 1) and `s2_check2.log` (run 2).

| row | how it ended | same fault? |
|---|---|---|
| `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` | over 10 GB; rc 1, or killed by a monitor (rc 143) | not shown |
| `stage2_interp_copyout_spec_segv_over_8g_2026-12-13` (closed) | rc 139 after all modules were lowered; a nil dereference in the critical-alloc pass, fixed | another place: this row crashes while modules are lowered |

Candidates: memory exhaustion, the Dict struct-key weakness of seed-built compilers (keys compared by address, so a
lookup can miss), or something else. A stack and the peak RSS of one run would decide the first one.

## 2026-12-24: one run on a later Stage 2, no crash

Stage 2 `e5941fe64de1`, built from `52511d7e419`, lowered all 441 modules and ended with exit 2. Peak RSS 5.4 GB, main stack
136 kB. The run was under gdb. One run does not show that the fault is gone, and the cause of the two crashes is still unknown.
Details: `doc/08_tracking/evidence/vpclean_l1_s2c_2026-12-24.md`.

A second run on the same Stage 2, without gdb and with `test/fixtures/app/check/check_transient_valid.spl` as input, also
lowered all 441 modules without a signal (peak RSS 5.3 GB). Details: `doc/08_tracking/evidence/vpclean_l1_checkclose_2026-12-24.md`.
