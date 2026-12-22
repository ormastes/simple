# Native C runtime rt_io_file_* return a sentinel for contract violations; owner decision says raise (2026-12-09)

- **ID:** `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09`
- **Severity:** P3
- **Status:** closed (fixed; verified 2026-12-22 in Wave 3 Lane 13 via C selfcheck 12/12, real `rc.78` Cranelift AOT Simple-level panic probe, and two unit specs).
- **Layer:** `src/runtime/runtime_native.c` (`rt_io_file_open`, `rt_io_file_seek`, `rt_io_file_read`, `rt_io_file_read_all*`, `rt_io_file_close`)
- **Split from:** `selfhosted_interpreter_io_arms_sentinel_vs_seed_raise_2026-12-09` (interpreter lane fixed)

## Owner decision (2026-12-09)

Invalid arguments to a file operation (bad whence, negative SEEK_SET offset,
negative fd, bad open mode, negative read size) raise an error; they do not
return `-1`. The seed interpreter (`interpreter_extern/io_file.rs`) and, since
`work/interp-io-contract-raise-20261209`, the self-hosted interpreter
(`interpreter_run_abi.spl`) both raise.

## What compiled code gets today

| call | C runtime result |
|---|---|
| `rt_io_file_open` mode outside 0..3 | `-1` (`default: return -1`) |
| `rt_io_file_seek` fd < 0, whence not 0/1/2, SEEK_SET offset < 0 | `-1` |
| `rt_io_file_read` fd < 0 or size < 0 | NIL (`rt_core_nil()`) |
| `rt_io_file_close` fd < 0 | `false` |

These are indistinguishable from OS failures, so a compiled program cannot
tell a caller bug from a missing file.

## What raising would require

The C runtime has no catchable raise. Its only failure path is
`rt_panic` -> `spl_panic`, which aborts the process. `runtime.h:91` declares
`rt_exception_throw(payload, type_tag)` and the native (`isel_*.spl`) and LLVM
(`core_codegen.spl`) backends emit calls to it for `throw`, but no definition
exists under `src/runtime/**.c` (checked 2026-12-09), so a C extern cannot
raise a catchable error today. Options:

1. Call `rt_panic` with the seed texts on a contract violation. Small in C,
   but it turns a recoverable `-1` into a process abort, which is stricter
   than the interpreter's catchable error, and every compiled caller that
   relies on `-1` today (std `sffi/fs.spl`, `io/file_bytes.spl`) must be
   audited first.
2. Check the contract in the Simple wrappers (`std.nogc_sync_mut.sffi.fs`
   `io_file_seek` / `io_file_open`, `io/file_bytes.spl`
   `file_read_borrowed_bytes`) and fail there, so compiled and interpreted
   code share one check and the C runtime stays a thin OS boundary. Whether a
   compiled Simple function can raise catchably depends on the same
   `rt_exception_throw` path, so this must be verified first; returning a
   typed `Result` error is the fallback.
3. Define `rt_exception_throw` in the C runtime (or add a thread-local
   pending error checked after the extern call) and raise from the C arms.
   Largest change.

The Rust runtime crate's `value/sffi/file_io/io_file.rs` (used by
seed-compiled code) needs the same review.

Needs an owner choice between 1-3 before implementation.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `clang -c -std=gnu11 -DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -DSIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE=1 -Isrc/runtime -Isrc/runtime/platform src/runtime/runtime_native.c`: `rc=0`.
- **Reason kept `verification_pending`:** `src/runtime/test/rt_io_file_contract_raise_selfcheck.c` uses POSIX `fork()`/`<sys/wait.h>`/`<unistd.h>` (skipped on Windows), and Simple-level compiled probe requires `native-runtime-archive-rebuild` + 2 `_spec.spl` close-evidence files.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 13, `source_sha=00279b0fb9386a68931319686e5c8c3165749879`):

- `src/runtime/test/rt_io_file_contract_raise_selfcheck.c` (`clang` + `lld`): 12/12 PASS (9/9 raise + 3/3 OS sentinel, `rc=0`).
- Real `rc-1.0.0-rc.78` `linux-aarch64` Cranelift AOT Simple-level probe (`rt_io_file_open` with invalid mode `99`): compiled `rc=0`, exited `rc=1` with `PANIC: rt_io_file_open: invalid mode 99`.
- `test/01_unit/runtime/rt_io_file_contract_raise_repro_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- `test/01_unit/runtime/rt_io_file_contract_raise_prevention_spec.spl`: 2/2 PASS (`--mode=interpreter`).
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane13_2026-12-22.md`.
