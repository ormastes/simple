# Backend tool failures drop the exit code

Status: VERIFICATION PENDING, P3. Found 2026-12-23 by reading; fixed 2026-12-24 (lane-b62) across 28 sites in 8 files under `src/compiler/70.backend`.

About 30 places in `src/compiler/70.backend` report a failed clang, lld, nm or objcopy with its stderr only. A tool that
cannot start, or is killed, leaves no stderr, and the error then ends without a reason. Examples: `baremetal_native_link.spl`
(crt0 assembly and link), `simpleos_native_linkers.spl:717` and `:777`, `llvm_backend_tools.spl:447` and `:484`,
`linker/object_emitter.spl:61` and `:87`.

The same fault in `80.driver` was fixed with `child_failure_text` in `driver_api_types.spl`. The backend may not import the
driver, so the helper has to move below both. See `doc/08_tracking/evidence/bugclose_c1b_2026-12-23.md`.
