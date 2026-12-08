# cli_debug: `dispatch_command` matches `Some/nil` on an `i64` `index_of` — `src/app/cli_debug/main.spl` cannot run on the seed

- **id:** cli_debug_dispatch_command_option_match_on_i64_index_of_2026-12-09
- **status:** verification-pending (fix in PR on branch work/fix-debug-dispatch-index-of-20261209; replaced `match space_idx: Some/nil` with `if space_idx >= 0`. Only site in cli_debug; other `index_of` uses already compare `>= 0`. Residual: debug_service_harmony_spec now loads and executes 2 examples but fails on missing `sdb_command_contract_v1`, a separate unimplemented API)
- **severity:** P2 (blocks running/verifying `simple debug` from source; REPL dispatch unreachable)
- **found by:** review of PR #15593 (broker item G)

## Repro

```
bin/simple.exe run src/app/cli_debug/main.spl help bg
error: HIR lowering error: ... error[SPL-PAT-001]: src/app/cli_debug/main.spl:126:9 (fn dispatch_command):
  pattern `Some(_)` expects Option<T>, found i64 (statement form)
```

The reported location names the importer (`main.spl`) — the known location bug
`seed_spl_pat_001_location_names_importer_file_2026-11-13`. The real site is
`src/app/cli_debug/_DebugCommands/command_dispatch.spl:122-130` (re-exported via
`commands.spl`): `text.index_of(" ")` returns `i64` (-1 when absent), but the code
does `match space_idx: Some(idx): ... nil: ...`.

Pre-existing on `release/1.0.0`; not introduced by #15593. Whole module fails to
lower, so none of `simple debug`'s main.spl dispatch (including the item-G wiring)
can be exercised end-to-end from source.

## Fix

Replace the match with `if space_idx >= 0: ... else: ...`, add a repro spec for
`dispatch_command("break main")` / `dispatch_command("quit")`, and grep sibling
`_DebugCommands/*.spl` for the same `index_of` + `Some` pattern.
