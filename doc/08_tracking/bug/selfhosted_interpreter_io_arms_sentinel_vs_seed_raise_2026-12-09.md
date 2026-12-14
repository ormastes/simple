# Self-hosted interpreter io arms return a sentinel where the seed raises (contract violation) (2026-12-09)

- **ID:** `selfhosted_interpreter_io_arms_sentinel_vs_seed_raise_2026-12-09`
- **Severity:** P2
- **Status:** fixed (interpreter lane) — owner decided 2026-12-09: **raise** (option 1); native C runtime split out as `native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09`
- **Layer:** `src/compiler/70.backend/backend/interpreter_run_abi.spl` (`interpreter_io_abi`, landed in `e9065b77679`)
- **Found by:** review of `work/selfhosted-interp-seek-argv-20261209`, which first bound the same externs with seed semantics

## The two behaviours

Malformed arguments to the descriptor externs that every std text read uses:

| input | Rust seed (`src/compiler_rust/compiler/src/interpreter_extern/io_file.rs`) | self-hosted interpreter (`interpreter_run_abi.spl`) | native C runtime (`runtime_native.c`) |
|---|---|---|---|
| `rt_io_file_seek` negative fd | raises `rt_io_file_seek: argument 0 must be a valid file descriptor` (`extract_fd`) | `Ok(-1)` | `-1` |
| `rt_io_file_seek` whence not 0/1/2 | raises `rt_io_file_seek: invalid whence N` | `Ok(-1)` | `-1` |
| `rt_io_file_seek` negative SEEK_SET offset | raises `rt_io_file_seek: negative SEEK_SET offset` | `Ok(-1)` | `-1` |
| `rt_io_file_read` negative size | raises `rt_io_file_read: size must be non-negative, got N` | passed through to `file_read_borrowed_bytes` -> `None` | NIL |
| `rt_io_file_open` mode outside 0..3 | raises `rt_io_file_open: invalid mode N` | passed through to `io_file_open` | `-1` |
| `rt_io_file_close` / `read_all*` negative fd | raises (`extract_fd`) | passed through (false / None) | false / NIL |

The self-hosted behaviour is pinned by
`test/01_unit/compiler/backend/interpreter_io_file_seek_abi_spec.spl:49-54`
("Invalid whence, negative SEEK_SET, or closed/invalid fd returns -1").

So one `.spl` program raises under the seed and silently gets `-1` under a
self-hosted binary. The self-hosted behaviour matches the compiled (native)
lane instead.

## Decision needed

1. **Interpreter = seed (raise).** Matches the seed's interpreter and the
   rule that a contract breach is loud. It diverges from compiled code, which
   gets `-1` from the C runtime.
2. **Interpreter = native runtime (sentinel).** Matches compiled code. The
   seed's `io_file.rs` then has to be brought in line, or documented as a
   stricter debug lane.

Whichever is chosen, the spec above and the other lane's binding have to be
updated together. Not changed in `work/selfhosted-interp-seek-argv-20261209`,
which defers to the landed spec.

## Owner decision (2026-12-09): raise

When an interpreted script passes invalid arguments to a file operation, the
call raises; it never returns `-1`. This is option 1 above and matches the
seed's `io_file.rs`.

## Fix (branch `work/interp-io-contract-raise-20261209`)

`interpreter_io_abi` (`interpreter_run_abi.spl`) now raises
`BackendError.runtime_error` with the seed's exact texts:

| arm | contract violation | error text |
|---|---|---|
| `rt_io_file_open` | mode outside 0..3 | `rt_io_file_open: invalid mode N` |
| `rt_io_file_seek` | fd < 0 | `rt_io_file_seek: argument 0 must be a valid file descriptor` |
| `rt_io_file_seek` | whence 0 and offset < 0 | `rt_io_file_seek: negative SEEK_SET offset` |
| `rt_io_file_seek` | whence not 0/1/2 | `rt_io_file_seek: invalid whence N` |
| `rt_io_file_read` | fd < 0 / size < 0 | `...: argument 0 must be a valid file descriptor` / `rt_io_file_read: size must be non-negative, got N` |
| `rt_io_file_read_all{,_binary}` | fd < 0 | `rt_io_file_read_all: argument 0 must be a valid file descriptor` (the seed maps `read_all_binary` to `rt_io_file_read_all`, `interpreter_extern/mod.rs:1812`) |
| `rt_io_file_close{,_value}` | fd < 0 | `rt_io_file_close: argument 0 must be a valid file descriptor` (the seed's `close_value` delegates to `close`) |

Check order follows the seed (fd, then SEEK_SET offset, then whence). OS
failures on well-formed calls still return the runtime's `-1` / `false` /
`None` (e.g. a SEEK_CUR to a negative position on an open descriptor). The `rt_io_file_open_{read,write,append}(ptr, len)`
twins keep returning `-1` for a bad path handle, as the seed's `open_twin` does.

**Spec change authorized by this decision.** `test/01_unit/compiler/backend/interpreter_io_file_seek_abi_spec.spl:49-54`
(landed by another session) pinned the `-1` sentinel; it now expects the
seek errors above and pins that a
SEEK_CUR to a negative position (OS failure) still returns `-1`. The read/read_all/open/close/close_value
cases are in the new
`test/01_unit/compiler/backend/interpreter_io_file_contract_raise_prevention_spec.spl`,
which also pins that opening a missing file (OS failure) returns `-1`.

## Close evidence

Seed `bin/local/simple` (sha256 `c51f041049ac5486…`, seed-rev `02c60c366cd9`),
`test test/01_unit/compiler/backend/interpreter_io_file_seek_abi_spec.spl`:

- base impl (`1b22f401760`) + new specs: both `outcome=ERROR ... passed=0 failed=1` (red; the log names the failed example, not the assertion)
- with the fix: both `outcome=OK ... passed=1 failed=0` (green)

Stage 2 (self-hosted binary) run: not done in this lane; no deployed self-hosted binary was found under `bin/release/`. `interpreter_io_file_session_prevention_spec.spl` stays green under the seed.

## Native C runtime (follow-up)

`src/runtime/runtime_native.c` `rt_io_file_open` / `_seek` / `_close` return
`-1` / `false` and `rt_io_file_read` returns NIL for the same contract
violations. The C runtime raises nothing: `rt_panic` -> `spl_panic` aborts the process. `runtime.h:91` declares `rt_exception_throw(payload, type_tag)`, which the native and LLVM backends emit for `throw`, but no definition exists under `src/runtime/**.c`, so a C extern cannot raise a catchable error today. Filed as
`native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09`.

## Gaps left in this lane

- Arity and type errors still use the `interp_abi_ints` texts
  (`takes 3 argument(s)`, `must be integers`), not the seed's
  `argument N must be an integer`; the existing spec pins those.
- `interpreter_io_abi` binds only `open`, `open_{read,write,append}`, `seek`,
  `read`, `read_all{,_binary}`, `close`, `close_value`. The seed also checks
  the fd of `write`, `write_all`, `flush`, `read_line`, `set_permissions` and
  `meta_*`, and raises on an invalid write byte span; those externs have no
  self-hosted interpreter arm, so they are out of this fix.
- `FileTextSession.write_at` (`file_text_session.spl`) has no `offset < 0`
  check of its own, unlike `read_at`, but needs none: `file_session_encode`
  -> `file_session_format_at` returns `Err("file text position is unavailable")`
  for a negative position before any seek, so the new seek raise is
  unreachable from it and the session is not left open on a raise.
