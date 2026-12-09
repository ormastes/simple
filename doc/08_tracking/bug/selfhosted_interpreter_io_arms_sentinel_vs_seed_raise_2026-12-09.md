# Self-hosted interpreter io arms return a sentinel where the seed raises (contract violation) (2026-12-09)

- **ID:** `selfhosted_interpreter_io_arms_sentinel_vs_seed_raise_2026-12-09`
- **Severity:** P2
- **Status:** open — **needs an owner decision** on the canonical contract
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
