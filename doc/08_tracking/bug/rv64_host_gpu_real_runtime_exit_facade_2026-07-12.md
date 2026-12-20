# RV64 host-GPU runtime needs a real QEMU exit facade

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — Resolved for RV64 via sbi_shutdown(); remaining TODO is x86/ARM64 follow-up

Verification note 2026-11-25 (worktree wt-p3-bas, Windows x86_64, inspection
only — no QEMU on this host): the SRST-based facade exists as
`sbi_shutdown()` in `src/os/kernel/arch/riscv64/sbi.spl:109` (SBI extension
0x53525354, reset_type=0 shutdown), and the freestanding runtime
`src/os/kernel/arch/riscv64/boot/freestanding_runtime.c` carries no
exit-success stub. `rt_qemu_exit_success` has no references left under
`src/os/kernel/arch/riscv64/`. Limit: a grep for direct in-tree callers of
`sbi_shutdown` finds none outside its definition, so the exact probe-leaf
call site could not be re-confirmed statically, and the QEMU dynamic re-run
is host-blocked; the closed status is retained on the strength of the
facade's presence and the absence of the legacy stub path.

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

The RV64 host-GPU link now selects `freestanding_runtime.c` instead of linking
generated success stubs. Its reachable closure can still require
`rt_qemu_exit_success`, but the real runtime has no architecture-owned exit
facade. Do not restore the generated linker stub or duplicate the SiFive test
MMIO address in the probe.

Resolved for RV64: the architecture leaf now calls `sbi_shutdown()`, using
OpenSBI SRST supplied by the target's existing `-bios default` configuration.

TODO: replace the x86_64 and ARM64 probe leaves' direct runtime exits with
architecture-owned OS exit facades, then remove host-GPU reachability of the
legacy generated stub source entirely.

