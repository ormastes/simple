# check-pure-simple-parse-tree.shs selftest fails on macOS: no usable SIMPLE_BIN (2026-12-17)

Status: OPEN

Gate row: `pure-simple-parse-tree` (bootstrap tier, TODO mode, no args) in
`config/check/must_check_gates.sdn`; runs `sh scripts/check/check-pure-simple-parse-tree.shs`.

## Observed (macOS arm64, origin/main 298b4424bcb)
- In a fresh worktree: `selftest: FAIL - real parser fixtures need SIMPLE_BIN
  (<root>/bin/simple not executable)` -> `ERROR - nothing was checked (selftest:
  1 fixture(s) failed)`, exit 2. `bin/simple` is an untracked symlink, absent in worktrees.
- With `SIMPLE_BIN=<main checkout>/bin/simple` (macho stage4 from Nov 15): 3 fixtures
  fail; the worker dies with `unresolved import 'std.io_runtime' (used in
  src/app/check/parse_tree_main.spl)`, i.e. the deployed binary predates `std.io_runtime`.

## Verdict
Not a portable-shell defect (awk/sed/stat are fine); the gate needs a current
SIMPLE_BIN, which the script documents ("run it by hand with SIMPLE_BIN=<seed>").
Exit 2 (ERROR, fail-closed) is the intended answer when the oracle cannot run.
Follow-up: run with a freshly deployed binary; consider naming the unresolved-import
cause in the selftest verdict when every worker chunk fails the same way.
