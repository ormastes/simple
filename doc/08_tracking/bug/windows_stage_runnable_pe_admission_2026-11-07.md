# Windows stage runnability guard misses PE executables

Status: fix-implemented-verification-pending. Windows host regression passed;
independent source review approved. Production-stage verification is pending.
Parent: `windows_stripped_seed_binary_blinds_symbol_guards_2026-09-02`.
The parent remains OPEN: this child does not fix extern census evidence or
the unresolved-runtime-symbol guard's platform oracle.

## Current Windows-specific failure

Base release: `9e7e7a526edb43ab29171d920449367e5fd48127`.
Isolated source: `D:/dev/simple-windows-stripped-symbol-guard-20261107`.
The existing guard's Windows private selftest exited 2, with only 6/11
fixtures correct. Raw output is retained at
`D:/dev/simple-windows-stripped-symbol-evidence-20261107/runnable-before.log`.

The guard enumerates tracked `bootstrap/**/simple` but omits the Windows
`simple.exe` name. It recognizes a DOS MZ prefix as generic `pe`, without
checking the PE signature or COFF architecture, while host format/triple
recognition has no MSYS/Git Bash/Cygwin Windows branch. Its POSIX executable
permission check also precedes foreign-format classification: MSYS cannot
apply POSIX chmod expectations to foreign blobs and shebang files on NTFS.
The legacy selftest consequently reports foreign/native/skip fixtures
incorrectly and cannot admit any scan on this Windows host.

## Focused repair

Extract the existing three format/host/triple helpers into
`scripts/check/lib/stage-binary-platform.shs`, retaining Unix branches.
Add Windows host formats/triples and decode DOS e_lfanew, the PE signature,
and the complete COFF header before choosing x86-64, ARM64, i386, or other.
Malformed PE headers are named offenders, never foreign skips.

The guard now enumerates `simple.exe` too. Foreign-format, malformed-header,
and unscoped-native classification precede the platform-dependent executable
permission check. Actual native probes remain the final runnability evidence.
Windows selftest headers use PE/COFF rather than ELF, and the unexecutable
fixture models an unexecutable file rather than an unsupported NTFS chmod
assumption. The guard remains below 800 lines.

## Tests and evidence boundary

`scripts/check/check-stage-binaries-runnable-windows.ps1` builds private tiny
native C programs with the installed host compiler, stripped of COFF symbols.
These are guard fixtures, never Simple compilers or bootstrap producers.
The checker verifies that `nm` yields no defined symbols, then invokes the
production guard once on a private Git index containing positive/negative
native PE fixtures, a foreign-machine header mutation, a malformed PE, and
an unscoped executable. The expected result includes six actual native
invocations, four named offenders, and one explicit foreign skip.

The foreign architecture control changes only COFF machine bytes: it does
not claim to turn x86-64 code into an executable ARM64 program. PE header
classification is not complete loader validation; only actual host execution
proves runnability. Partial PE export sets are never substituted for complete
defined-symbol evidence.

The private host regression passed: the production guard's legacy selftest
reported 11/11 fixtures correct; the combined stripped-PE scan executed six
native invocations, named four intended offenders, and explicitly skipped
one foreign-machine control. The symbol reader succeeded with an empty
defined-symbol result before the fixture was called stripped. Raw logs and
the receipt remain under
`D:/dev/simple-windows-stripped-symbol-evidence-20261107/native-after/`.
This validates the host guard's controls, not any Simple compiler's behavior.

Independent reviewer `/root/astra_linker_final` approved the four-file child
repair with no blocking/P0/P1 findings and inspected the retained before/after
logs, native invocation counts and successful symbol-reader evidence. The
source/program/tool identities are recorded in `qualification.sdn` beside the
raw logs. i386/ARM64 host execution and actual Simple stage artifacts are not
qualified by these x86-64 Windows fixture results.

No seed, admitted self-hosted producer, live bootstrap source, shared cache,
or another lane's runtime is executed or changed. Source landing must retain
`fix-implemented-verification-pending` until appropriate owner verification;
no compiler/bootstrap admission or complete parent-bug fix is claimed.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh scripts/check/check-stage-binaries-runnable.shs --selftest`: `PASS — selftest only, 14 fixture(s) checked, no scan requested` (`exit 0`).
- Kept `verification_pending` per `blk_w4_stage_pe_binaries` (`todo:919`).

## 2026-12-18 Lane B Selftest Re-verification (`7778627fef16`)

- Re-verified `sh scripts/check/check-stage-binaries-runnable.shs --selftest`: `PASS — selftest only, 14 fixture(s) checked, no scan requested` (`exit 0`).
- Kept `verification_pending` per `blk_w4_stage_pe_binaries` (`bootstrap/**/simple.exe` absent until Stage 4) and distinct `_spec.spl` `close_evidence`.

## 2026-12-23 — Wave 5A Lane 5A-4 Verification

- Source `63867a0a3d88bc791b760e216578efddff020026` (`windows_x86_64`, `SEED` sha256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `P3A` sha256 `66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`):
  - `sh scripts/check/check-stage-binaries-runnable.shs --selftest`: PASS (`14/14`, `rc=0`)
  - `P3A test`: exited `rc=2` (`CORE-E-OPTIONAL-TOOL`: slim-core binary lacks `simple_test_runner.exe`)
  - `SEED test test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl --mode=interpreter`: `4/4` PASS (`rc=0`)
  - `SEED test test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl --mode=interpreter`: `1/1` PASS (`rc=0`) with short `TMP=C:\dev\wt\w5a-tmp` (default `AppData\Local\Temp` path triggered 9/14 fixture error)
- CI artifact lookup: no GNU PE (`windows-x86_64`) artifact in CI `50996921294` (MSVC release only), `50833650081` (manifest only), or ladder `51147682727` (`exit_status: 124`).
- Temporary index-only `check-stage-binaries-runnable.shs --verbose` against local `P3A` MSVC PE (`bootstrap/stage3/x86_64-pc-windows-msvc/simple.exe`, immediately removed via `git rm --cached -f -r -- bootstrap/` and `rm -rf bootstrap/`): `FAIL` (`rc=1`) — `--version rc=0 (ok)`, `compile rc=124 (180s timeout)`, `native-build rc=2 (fail)`.
- Normalized `route_ref` to `win_selftest`/`win_interp` (PR #19470); `primary` retains `host_os=windows, object_format=coff`.
- Kept `verification_pending` for Wave `5C-3d` (`blk_w4_stage_pe_binaries`). Evidence: `doc/08_tracking/evidence/wave5a_lane4_2026-12-23.md`.
