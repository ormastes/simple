# Stage 2 bootstrap CLI: an interpreted script sees `get_args()` empty (2026-12-09)

- **ID:** `stage2_interpreted_script_get_args_empty_2026-12-09`
- **Severity:** P2
- **Status:** open — workaround in place (env fallback), not fixed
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
