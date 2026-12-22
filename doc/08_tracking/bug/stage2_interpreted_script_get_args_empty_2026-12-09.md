# Stage 2 bootstrap CLI: an interpreted script sees `get_args()` empty (2026-12-09)

- **ID:** `stage2_interpreted_script_get_args_empty_2026-12-09`
- **Severity:** P2
- **Status:** fix implemented 2026-12-09 (`work/selfhosted-interp-seek-argv-20261209`), workaround removed, Stage 2 smoke green; verification-pending (no separate prevention spec; `simple run` lane not compared with the seed)
- **Layer:** Stage 2 bootstrap CLI script-run path (`simple <file.spl> args...`) / `std.io_runtime.get_args`

## Repro (measured 2026-12-09, aarch64)

```
use std.io_runtime.{get_args}

fn main() -> i64:
    val a = get_args()
    print "ARGC {a.len()}"
    for x in a:
        print "ARG [{x}]"
    0
```

| runner | output |
|---|---|
| Rust seed `bin/simple argv_probe.spl one two` | `ARGC 3`, `[.../argv_probe.spl]`, `[one]`, `[two]` |
| Stage 2 binary (`build/lexer-fast-stage2/stage2/aarch64-unknown-linux-gnu/simple`) `argv_probe.spl one two` | `ARGC 0` |

The Stage 2 run compiles the script's source closure (`[build] phase=...`,
~90 s) and then runs `main` in the self-hosted interpreter (the same run of
the parse worker died on an unbound interpreter extern, see
`selfhosted_interpreter_rt_io_file_seek_unbound_2026-12-09.md`). Neither the
script path nor the trailing arguments reach `get_args()`.

Stage 2 is the BOOTSTRAP cli, whose documented surface is `compile` and
`native-build`; whether a script run should be supported there at all is part
of the question. The Stage 4 full CLI has not been measured.

## Workaround in tree (bound to this record)

`src/app/check/parse_tree_main.spl` reads its list path from
`PURE_PARSE_LIST` when set, before scanning argv; the gate
`scripts/check/check-pure-simple-parse-tree.shs` sets both. Remove the env
fallback when `get_args()` carries script argv under every runner.


## Fix (2026-12-09)

Two direct-file lanes in `src/app/cli/_CliMain/main_and_help.spl` ran
`interpret_file(path)` and dropped every argument. One is the registry
fallback, the other the trailing `elif cli_file_exists(first)`. Both now go
through `_cli_run_script_v1`, which builds argv with the seed's rules in
`app.cli._CliMain.script_argv`:

1. **Driver filter first.** The seed's driver filter
   (`arg_parsing.rs filter_internal_flags`) runs over the whole command line:
   `--gc*`, `--notui`, `--debug`, `--fix*`, `--lang X`, `--time-limit X`, …
2. **Then the file-execution options** (`main.rs parse_file_execution_options`)
   for what follows the script:
   - the first `--` is dropped;
   - `--gc*` is dropped before it;
   - `--link X` / `--target X` are consumed.

It then calls
`cli_run_file_with_links(..., link_libs, script_argv: true)`, which runs
`interpret_script_file(path, [path, args...])` (`driver_api_interpret.spl`).
That run is non-capturing, as `interpret_file` is. It checks the SMF cache
when the script has no arguments, and skips it otherwise: the SMF executor
refuses program arguments. `simple run <file.spl> args` (`handler_commands.spl`)
also passes `script_argv: true`.

The Stage 2 CLI's own `filter_internal_flags` still decides which command
runs. It no longer shapes the script's argv. The `PURE_PARSE_LIST` workaround
is removed from `parse_tree_main.spl` and its gate.

## Evidence

Stage 2 binaries were built from the same base. `base` is release
`6d1cb606891` with no diff (sha256 `e47a527bf20dd816…`); `head` is
`7f4c97e4c85` (sha256 `8ae9d710cdac782b…`).

| check | seed | base | head |
|---|---|---|---|
| `test/04_smoke/selfhosted_interp_seek_argv_probe.spl one two` | PASS | `ARGC 0`, `SEEK-ARGV-SELFCHECK FAIL 2` | `ARGC 3`, `SEEK-ARGV-SELFCHECK PASS` |
| `f.spl -- a b` | `[f, a, b]` | `[]` | `[f, a, b]` |
| `f.spl a --gc-log --timeout 5 b --foo` | `[f, a, --timeout, 5, b, --foo]` | `[]` | `[f, a, --timeout, 5, b, --foo]` |

Spec: `test/01_unit/app/cli/argument_parsing/script_argv_seed_parity_spec.spl`,
4/4 under the seed. On release it fails because the module does not exist.

Performance, warm runs, alternating which binary goes first. Values are
medians, with run counts in the first column.

| run | base wall | head wall | base RSS | head RSS |
|---|---|---|---|---|
| `--version` (3 runs) | 0.00 s | 0.00 s | 48.3 MB | 48.3 MB |
| hello (3 runs) | 0.05 s | 0.04 s | 58.5 MB | 58.7 MB |
| get_args probe, no args (7 runs) | 19.59 s | 20.41 s | 551.8 MB | 551.9 MB |
| get_args probe, `x y` (7 runs) | 19.57 s | 20.15 s | 551.8 MB | 551.8 MB |
| get_args probe, `x y`, 6 strict base/head pairs | 18.43 s (user 17.93) | 18.22 s (user 17.70) | 551.8 MB | 551.9 MB |

- **Spread:** base runs range from 16.4 to 22.3 s. In the strict pairs head
  was faster in 4 of 6.
- **Verdict:** no wall-time or RSS cost is attributable to this diff.
- **Earlier gap:** the 57 MB / 0.02→0.06 s difference measured before came
  from the two release bases, not from this change.

## Remaining gaps

- **`--target`:** consumed like the seed, but this interpreter lane applies
  no per-target runtime family.
- **`simple run`:** `simple run <file.spl> ...` keeps its own parser's
  handling of `--` and flags. It has not been compared with the seed's
  `run` path (`misc_commands.rs`).
- **No prevention spec:** a separate prevention spec is still missing, so
  this record stays `fix-implemented-verification-pending`.
- **Parse-tree gate:** `check-pure-simple-parse-tree.shs --selftest` still
  ERRORs under both Stage 2 binaries, so its bootstrap row stays `todo`.
  The gate header records why.

## 2026-12-22 verification (linux_x86_64)

Still `verification_pending`. A script run by Stage 2 with arguments one two reports ARGC 3 and all three values, the same as the seed, and script_argv_seed_parity_spec.spl is 4/4 PASS on Stage 2. Only the separate prevention spec that the bug document lists as missing blocks closure.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
