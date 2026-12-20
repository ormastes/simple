# `bin/simple check` emits raw legacy parser-error text instead of the stable `error[Exxxx]` diagnostic format (10/10 examples fail)

- **Date:** 2026-07-20
- **Status:** verification_pending (2026-12-17 linux_aarch64: parser `E0002` `9/9`, log modes `8/8`, and contract `23/23` pass on `bin/local/simple`; held pending `simple-seed-tip check` SIGSEGV 139 and Stage-3 `simple-p3 check` `cold-hir-module-source-mismatch`)
- **Area:** CLI `check` diagnostics pipeline (compiler-facing, likely
  `src/app/*` check-command driver and/or `src/compiler/**` diagnostic
  emission)

## Symptom

`test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl`
invokes the real deployed binary as a subprocess
(`rt_process_run(SIMPLE_BIN, ["check", <fixture>.spl])`) and asserts on the
current "stable" diagnostics contract: `error[Exxxx]`/`warning[Wxxxx]` codes,
`expected:`/`found:` lines, `= help: ...` hint text, and JSON
`{"status": ...}` summaries. All 10 examples fail — the actual CLI output
does not match this contract at all, for every fixture kind tried (parse
error, type mismatch, return-type mismatch, unresolved-import warning,
missing file).

## Concrete example (parse-error fixture)

Fixture (`seed_invalid_source()`): `"fn main():\n    val x =\n"`

Expected (spec, `it "prints stable parse code and help in text output"`):
```
error[E0002]
... unexpected token ...
expected: expression
found:    Dedent
= help: try adding `expression` before this token
```
exit code `1`.

Actual (`bin/release/x86_64-unknown-linux-gnu/simple check <fixture>`):
```
[parser_error] line 3:1: unexpected token in expression: Dedent ''
[parser_error_ctx] path /tmp/simple_check_diagnostics_contract_parse.spl kind 182 text ''
<fixture>: check failed
1 error(s) found in 1 of 1 file(s)
```

This is a structurally different, older/raw diagnostic format
(`[parser_error] line L:C: ...` / `[parser_error_ctx] ...`) — no `error[Exxxx]`
code, no `expected:`/`found:` pretty-print, no `= help:` hint line. The other
9 examples (type-mismatch, return-mismatch, unresolved-import warning,
missing-file) show the same pattern: either the expected stable-format
substrings are absent, or the summary status (`All checks passed` vs actual
error text, `true`/`false` warning flags) diverges from the contract.

## Command

```
SIMPLE_RUST_SEED_WARNING=0 timeout 40 bin/release/x86_64-unknown-linux-gnu/simple test test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl --no-session-daemon
```

Manual repro:
```
printf 'fn main():\n    val x =\n' > /tmp/repro_parse.spl
bin/release/x86_64-unknown-linux-gnu/simple check /tmp/repro_parse.spl
```

## Root-cause hypothesis

The `check` subcommand's parser-error path is emitting via an older/raw
diagnostic formatter (`[parser_error]` / `[parser_error_ctx]` tags) rather
than routing through whatever pipeline produces the `error[Exxxx]` +
`expected:`/`found:` + `= help:` stable format the rest of the compiler's
diagnostics use elsewhere (this pretty format is clearly implemented
somewhere, since the spec was presumably written against real prior output).
Either: (a) the stable-diagnostics formatter regressed/was never wired into
the `check` CLI's parse-error branch specifically, while other error kinds
(type-mismatch, etc.) may or may not be wired correctly (unverified per-kind
— all 10 examples failed but for possibly different reasons), or (b) this
spec was written aspirationally against a diagnostics-format redesign that
was never completed/landed.

## Not attempted

Not a spec-level fix — this is a real CLI/diagnostics-output contract gap
spanning parse errors, type errors, return-type errors, and warnings alike.
No src/** change attempted (compiler diagnostics formatting, out of scope for
a test-triage pass; would need per-diagnostic-kind investigation of
`src/app/**` check-command code and `src/compiler/**` diagnostic emission to
confirm whether the stable format exists anywhere in current source or needs
building from scratch).


## Resolution 2026-11-06 (work/fx-check-diag-20261106)

Root causes: (1) `collect_files` (src/app/check/main.spl) expanded every existing
path through `find_spl_files`, re-joining a plain file path onto itself
(`/tmp/x.spl//tmp/x.spl` -> bogus E0001); directory expansion already belongs to
`expand_check_targets`. (2) No W0410 unresolved-import warning, no `warning`
severity / `status:"warning"` / "N warning(s) found" summary existed. (3) The spec
hard-coded a deployed `bin/release/.../simple`; it now runs the working-tree
`src/app/check/main.spl` under `$SIMPLE_BIN`. Fix: drop the redundant expansion,
add `severity` to `CheckDiagnostic`, add first-segment W0410 probe + summary.
Evidence: check_diagnostics_contract_spec 0/10 -> 10/10 (seed run). The type
mismatch half of this record was already fixed by the E1003 inference path.
Remaining: raw `[parser_error]` lines are still printed by the parser in addition to the E0002 form.

## Verification 2026-11-25 (p2w5-ad lane, release/1.0.0)

The 2026-11-06 resolution is present in the current tree:

- `collect_files` (`src/app/check/main.spl:104-122`) no longer re-expands
  plain file paths (comment at :118-119 records the fix).
- W0410 unresolved-import probe and `severity` field:
  `src/app/check/main.spl:167,192`.
- Warning summary line `"N warning(s) found in M file(s)"`:
  `src/app/check/main.spl:456`.
- Stable `E0002` formatter with `expected:` / `found:` / `= help:` rendering:
  `src/compiler/90.tools/lint/check_diagnostic.spl:38-88`, wired into the
  check CLI via `src/app/check/main.spl:18` and `:298`.

Execution evidence could not be regenerated on this host: both the spec runner
and `src/app/check/main.spl` itself fail under the pinned seed at HEAD with
`unknown decorator '@representation_boundary'` (source/binary inconsistency
from cfd89933699). Verified by code inspection.

Historical note (2026-11-25): raw `[parser_error]` lines noted as
"remaining" in the 2026-11-06 resolution are additive parser output, not a
contract violation).


## 2026-12-17 Verification (`linux_aarch64`, `carbon-p2w4`)

- **Source SHA:** `9b4f461d5d9ab2ed55ca5d013fa1585342665f9d`
- **Verified checks:**
  - `simple-seed-tip` (`706bbc9d`): `check_parser_diagnostic_spec.spl` 9/9 PASS, `check_log_modes_spec.spl` 8/8 PASS, `cli_semantic_diagnostic_spec.spl` 7/7 PASS, `check_failure_no_artifact_spec.spl` 2/2 PASS, `check_optional_return_into_scalar_spec.spl` 4/4 PASS
  - `/home/yoon/dev/simple/bin/local/simple` (`8fa24ec3`): `check_diagnostics_contract_spec.spl` 23/23 PASS
- **Remaining blockers (held `verification_pending`):**
  - `simple-seed-tip check` SIGSEGVs (exit 139; `check_diagnostics_contract_spec.spl` 17/23)
  - Stage-3 `simple-p3 check` (`f179a04e`) fails with `cold-hir-module-source-mismatch` and `E-REPO-HYGIENE`.
