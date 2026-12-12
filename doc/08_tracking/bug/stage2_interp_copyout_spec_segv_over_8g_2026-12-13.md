# Stage 2 binary segfaults compiling interpreter_mut_param_copyout_spec and exceeds 8 GiB

**Filed:** 2026-12-13 (todo 1214 Stage 2 verification attempt)
**Status:** open
**Area:** self-hosted compiler (Stage 2), HIR/enum-contract passes

A Stage 2 binary was built from release `a9cc701fc80` with
`--stop-after-stage2 --defer-stage2-compiler-tests`: sha256 `a37438b3f953e2a4...`,
wall time 2973 s, Stage 2 compile peak 1.22 GB.

It runs specs through `run` (it has no `test` command), under an 8 GiB cap:
- `interpreter_mut_param_copyout_spec` crashes with SIGSEGV (rc 139) right after all
  801 modules lower and the enum-contract pass, before any of the 50 examples runs.
  It crashed again with a 1 GiB stack, which rules out only a main-thread stack overflow. No core
  dump was captured.
- Every Stage 2 spec run hit the 8 GiB cap (8.36–8.41 GB peak). That breaks the
  6 GB owner rule.
- `mut_param_sift_sweep_spec` passes 11/11. The same copy-out spec passes 50/50 on the
  seed (`bin/local/simple`, `54d7f96f...`).

Impact: the bug `backend_interp_mut_array_param_index_store_lost_2026-12-12` cannot
be verified on Stage 2, so todo 1214 stays blocked.

Next: capture a core dump (set `ulimit -c` and `core_pattern`; apport does not save one
for this binary), get a backtrace, and measure the real RSS without the cap. Logs from
the attempt are in the session scratchpad, `s2run2_*.log` and `s2run3_copyout.log`;
the scratchpad may be wiped.
