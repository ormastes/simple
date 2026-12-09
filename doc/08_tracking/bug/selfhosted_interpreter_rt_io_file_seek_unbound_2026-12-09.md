# Self-hosted interpreter has no `rt_io_file_seek` arm: every std file read fails (2026-12-09)

- **ID:** `selfhosted_interpreter_rt_io_file_seek_unbound_2026-12-09`
- **Severity:** P1 (no std text-file read works in a script run by a self-hosted binary)
- **Status:** open — needs its own compiler PR (not fixed here)
- **Layer:** `src/compiler/70.backend/backend/interpreter_run_abi.spl` (self-hosted interpreter extern ABI)
- **Found by:** `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09` (parse ratchet worker under a Stage 2 binary)

## Symptom

A Stage 2 binary (`build/lexer-fast-stage2/stage2/aarch64-unknown-linux-gnu/simple`,
built 2026-12-09 04:53 by another lane) given a `.spl` that calls
`read_file_text`:

```
Runtime error in src/app/check/parse_tree_main.spl: Interpret error in
app.check.parse_tree_main: unbound extern function: rt_io_file_seek (no runtime binding) at :416:8
```

## Cause

The std text read path is
`read_file_text` -> `file_read_result` (`src/lib/nogc_sync_mut/io_runtime.spl:233`)
-> `FileTextSession.open(...)` / `session.read()` -> `rt_io_file_seek`
(`src/lib/nogc_sync_mut/io/file.spl:321, 413, 418, 423` — size probe and restore).

- The Rust seed binds it (`src/compiler_rust/compiler/src/interpreter_extern/io_file.rs:447`).
- The self-hosted interpreter ABI binds only `rt_io_file_open_read`,
  `rt_io_file_open_write` and `rt_io_file_open_append`
  (`interpreter_run_abi.spl:177, 1227`); there is no `rt_io_file_seek` arm, so
  the call is rejected as an unbound extern (`interpreter_calls.spl`).

So every std file read in a script run by a self-hosted binary fails, while
the same script passes under the seed. Related, older records cover the
native-link side of the `rt_io_file_*` family:
`rt_io_file_family_undefined_stubbed_silent_data_loss_2026-08-05.md`,
`rt_io_file_family_interpreter_fixed_native_still_stubbed_2026-08-05.md`.

## Impact

- `scripts/check/check-pure-simple-parse-tree.shs` cannot run under a Stage 2
  binary, and very likely not under Stage 4 either. That is why its bootstrap
  row `pure-simple-parse-tree` is in `todo` mode, not `automated`: an
  automated bootstrap row that exits non-zero makes
  `bootstrap-from-scratch.sh` exit FAILED after the deploy commit.
- Any other bootstrap-tier automated gate that runs a `.spl` reading files
  with `SIMPLE_BIN=<Stage 4>` has the same exposure.

## Fix direction

Add an `rt_io_file_seek(fd, offset, whence) -> i64` arm to
`interpreter_run_abi.spl` beside the open arms, with a spec that runs
`read_file_text` through the self-hosted interpreter (red before, green
after). Do not route callers around it with a raw `rt_file_read_text`.

## Closure (2026-12-09)

Closed once, in `doc/08_tracking/bug/db/selfhosted_interpreter_rt_io_file_seek_unbound_2026-12-09.sdn`,
by `e9065b77679` (arms in `interpreter_io_abi`). Its specs:
`interpreter_io_file_seek_abi_spec.spl` and
`interpreter_io_file_session_prevention_spec.spl`.

Verified under Stage 2 on `work/selfhosted-interp-seek-argv-20261209`:
`test/04_smoke/selfhosted_interp_seek_argv_probe.spl` prints `READ ok` and
`SEEK-ARGV-SELFCHECK PASS`.

Open follow-up: those arms return `-1` where the seed raises. See
`selfhosted_interpreter_io_arms_sentinel_vs_seed_raise_2026-12-09.md`
(owner decision).
