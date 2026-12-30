# Backend tool failures drop the exit code

Status: CLOSED, P3. Found 2026-12-23 by reading; fixed 2026-12-24 (lane-b62) across 28 sites in 8 files under `src/compiler/70.backend`. Verified and closed 2026-12-26 (sq-V5-compiler-linker-ci, `linux_aarch64_thor`): updated stale prevention-spec count for `simpleos_native_linkers.spl` from 6 to 8 (matching 2 added `x86_32` compliant sites from `e9609bbd4b4`); `backend_tool_failure_exit_code_spec.spl` 3/3 PASS, `backend_tool_failure_exit_code_prevention_spec.spl` 2/2 PASS, `baremetal_native_link_prevention_spec.spl` 5/5 PASS.

About 30 places in `src/compiler/70.backend` report a failed clang, lld, nm or objcopy with its stderr only. A tool that
cannot start, or is killed, leaves no stderr, and the error then ends without a reason. Examples: `baremetal_native_link.spl`
(crt0 assembly and link), `simpleos_native_linkers.spl:717` and `:777`, `llvm_backend_tools.spl:447` and `:484`,
`linker/object_emitter.spl:61` and `:87`.

The same fault in `80.driver` was fixed with `child_failure_text` in `driver_api_types.spl`. The backend may not import the
driver, so the helper has to move below both. See `doc/08_tracking/evidence/bugclose_c1b_2026-12-23.md`.
