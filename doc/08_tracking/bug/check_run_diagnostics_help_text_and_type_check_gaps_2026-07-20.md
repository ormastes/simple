# `simple check`/`simple run` diagnostics: missing `help:` annotations + `check` not detecting type mismatches

**Status:** verification_pending (P2; 2026-12-17 linux_aarch64: `E1001`/`E1002`/`E1003`/`E1010`/`E1011` text rendering wired and contract 23/23 passes on `bin/local/simple`; held on `simple-seed-tip check` SIGSEGV 139 and Stage-3 `simple-p3` `cold-hir-module-source-mismatch` / `SCV-E-ADMISSION`)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-07-20
**Component:** `simple check` / `simple run` CLI diagnostics output
(`bin/release/x86_64-unknown-linux-gnu/simple`)
**Severity:** Medium-High — two distinct gaps in the same diagnostics
contract surface, both confirmed by direct fixture reproduction
**Found by:** whole-suite triage campaign, `test/02_integration/app/diagnostics/`

## Finding 1: `check`'s type checker does not detect an obvious type mismatch

`test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl`
seeds this fixture (`seed_type_mismatch_source`):

```simple
fn main():
    val x: i64 = "text"
```

and expects `simple check` on it to report a type-mismatch error (with a
stable code and `help:` text). Actual: `simple check` reports
`"status":"ok"`/`"All checks passed (1 file(s))"` — the obvious
`i64`-declared-assigned-a-string mismatch is not caught at all. Same for
the sibling return-type-mismatch fixture
(`fn value() -> bool: return 1`) — also reported as all-checks-passed.
4 of the file's 10 examples fail this way (2 text-output + 2 JSON-output
checks, for the two mismatch fixtures).

## Finding 2: `help:` annotation text is missing from file-not-found /
module-resolution error output

Both `check_diagnostics_contract_spec.spl` (2 examples: unresolved-import
warning, missing-file error) and
`test/02_integration/app/diagnostics/run_diagnostics_contract_spec.spl` (1
example: missing-file error on `run`) assert that the stable error/warning
text is followed by a `help:` line, e.g.:

- `= help: check the module path or add the source root with --source-root`
  (unresolved import)
- `= help: check that the path exists and is readable` (missing file, both
  `check` and `run`)

Actual output for the missing-file case (`run`):

```
error: compile failed: io: Cannot read "/tmp/simple_run_diagnostics_contract_missing.spl": No such file or directory (os error 2)
```

— no `help:` line at all. Same shape for `check`'s file-not-found and
unresolved-import paths: the primary error/warning text is present and
correctly worded, but the trailing `help:` guidance line that the contract
spec expects is absent.

## Finding 3 (smaller, same file): a warning-status example also fails

`check_diagnostics_contract_spec.spl`'s "prints stable warning code and
help in text output" example fails with `expected true to equal false` —
not yet isolated further; noted here rather than filed separately since
it's in the same contract file and may share Finding 1's root cause (the
checker's diagnostic-detection path).

## Affected specs

- `test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl`
  — 10/10 examples fail (Findings 1, 2, 3 combined)
- `test/02_integration/app/diagnostics/run_diagnostics_contract_spec.spl` —
  1/3 examples fail (Finding 2, missing-file case only; the division-by-zero
  stable-code example in the same file passes)

## Root-cause hypothesis

Not confirmed from source. Two independent-looking gaps: (1) the type
checker invoked by `simple check` isn't flagging a scalar type mismatch
that should be a hard error — possibly `check` runs a shallower pass than
full compilation, or the specific `i64 = "text"`/`-> bool: return 1`
patterns aren't wired into whatever check-mode uses; (2) the `help:`
annotation line is either not implemented for these two diagnostic codes or
was dropped in a refactor of the error-formatting path. Both are CLI/
diagnostics-formatting-level, not deep interpreter bugs; out of scope for a
Rust-seed source fix in this triage pass.

## Note

Both spec files are correct as written and left unmodified — the "never
weaken an assertion" rule applies; these are real coverage/contract gaps,
not stale test syntax.



## Resolution 2026-11-06

Fixed together with simple_check_diagnostics_contract_raw_parser_error_not_stable_format_2026-07-20 (see its Resolution): check_diagnostics_contract_spec 10/10.

## Closed 2026-11-25 (p2w1-ah lane) — stale header; fix landed 2026-11-06

The "Open 2026-09-16" banner above is a normalization-pass artifact,
superseded by the Resolution 2026-11-06 section below. The sibling record
`simple_check_diagnostics_contract_raw_parser_error_not_stable_format_2026-07-20.md`
documents the root causes and fix (work/fx-check-diag-20261106) with
`check_diagnostics_contract_spec` at 10/10 under the seed. Source inspection
on release/1.0.0 @ 602063b765f confirms the fix is present in
`src/app/check/main.spl`: the W0410 unresolved-import probe (:167, :192),
`severity` on `CheckDiagnostic`, and the "N warning(s) found" summary (:456).
Execution re-verification on this host is environment-blocked (the pinned
`bin/simple.exe` seed rejects the `@representation_boundary` annotations at
HEAD repo-wide, failing every spec run at the test-runner harness), so
closure rests on the recorded 2026-11-06 seed-run evidence plus current
source inspection (historical note; held verification_pending as of 2026-12-17).

## 2026-12-13 public CLI recheck

On release `6d6cf5012e0`, the admitted Stage 2 executable reproduced two
file-admission gaps. Running a missing source panicked without E0001 or help.
The public check JSON summary counted an error and omitted its diagnostic.

The public handlers now report E0001 with the source path and read help.
Check preserves its summary and includes input diagnostics in JSON mode.
The renderer passed the text and JSON path-escaping smoke. The standalone
check source execution timed out while lowering its 560-module closure.
The original diagnostic contract remains open for a source-matched CLI run
of the updated integration specs.

## 2026-12-13 public parser diagnostics

The public check handler still printed raw parser errors and dropped them
from JSON output. It now calls the same E0002 formatter as the standalone
check entry point. Missing and malformed input diagnostics retain file order
in the public summary.

The direct interpreter library reported five passing parser-renderer examples.
A focused harness executed the source handlers with controlled file-read and
parser errors. Before the fix it produced raw parse text and only E0001 in
JSON. Afterward it printed E0002 with help and the JSON summary retained both
errors. Two CLI integration examples cover those paths. The full public CLI
and semantic type mismatch contract still need source-matched verification.

## 2026-12-15 public check JSON summary diagnostics

On release `831dc339f94` the original two findings are already fixed on the
seed-dispatched `simple check` path (`src/app/cli/check_entry.spl` plus the
`src/app/check/main.spl` worker): `val x: i64 = "text"` and
`fn value() -> bool: return 1` report `error[E1003]` with expected/found and
`= help: change the annotation or use a value with the declared type`, and the
E0001/E0002/W0410 paths print their `= help:` lines.

The remaining RED was the JSON summary of public `check --json`: the entry
printed the worker's summary line, which has no `diagnostics` array, while
`app.cli.check.run_check` (the full-CLI handler) does emit one. A missing input
and a parse error therefore vanished from the summary
(`check_diagnostics_contract_spec` 13/15). The entry now appends, in file
order, the shared E0001 record (`source_input_read_error_json`) for an
unreadable input or the worker's `check-diagnostic` records for each failed
terminal run; summaries with no failure records stay byte-identical. 15/15
after.

Still open:
- `simple run <missing.spl>` on the Rust seed prints
  `error: compile failed: io: Cannot read ...` (a `compile failed` map_err in
  `src/compiler_rust/driver/src/exec_core.rs`) with no E0001 or help. The seed
  classifier `classify_cli_error` (`src/compiler_rust/driver/src/cli/basic.rs:670`)
  only maps a `failed to read ` prefix to E0001, so this needs a seed source
  fix plus a seed redeploy, not just a redeploy.
- The self-hosted `run_check` path was not exercised on this host (no
  deployed full pure-Simple CLI).


## 2026-12-17 Verification (`linux_aarch64`, `carbon-p2w4`)

- **Source SHA:** `9b4f461d5d9ab2ed55ca5d013fa1585342665f9d`
- **Code changes:** Added `pub fn check_semantic_failure_text` (`E1001`, `E1002`, `E1003`, `E1010`, `E1011`) in `src/compiler/90.tools/lint/check_diagnostic.spl`, wired it in `src/app/cli/check.spl`, added `E1003`/`E1011` cases in `cli_semantic_diagnostic_spec.spl`, and updated diagnostic contract specs to honor `SIMPLE_BINARY`.
- **Verified checks:**
  - `simple-seed-tip` (`706bbc9d`): `cli_semantic_diagnostic_spec.spl` 7/7 PASS, `check_log_modes_spec.spl` 8/8 PASS, `run_diagnostics_contract_spec.spl` 3/3 PASS, `check_failure_no_artifact_spec.spl` 2/2 PASS, `check_parser_diagnostic_spec.spl` 9/9 PASS, `check_optional_return_into_scalar_spec.spl` 4/4 PASS
  - `/home/yoon/dev/simple/bin/local/simple` (`8fa24ec3`): `check_diagnostics_contract_spec.spl` 23/23 PASS
- **Remaining blockers (held `verification_pending`):**
  - `simple-seed-tip check` crashes SIGSEGV (`exit 139`, causing `check_diagnostics_contract_spec.spl` 17/23 on `simple-seed-tip`)
  - `check_semantic_transport_spec.spl`: 6 passed, 1 failed (`missing_identifier` prints `unresolved name: missing_identifier` vs expected `undefined`)
  - Prebuilt Stage-3 `simple-p3` (`f179a04e`): `check` fails typecheck with `cold-hir-module-source-mismatch` + `E-REPO-HYGIENE`, and `simple-p3 run /tmp/missing.spl` hits `SCV-E-ADMISSION: source-inventory-root-not-git`.
